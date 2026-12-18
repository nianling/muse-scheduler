// ==UserScript==
// @name         Muse 定时发信（指定会话）
// @namespace    https://github.com/pingmike2/muse-scheduler
// @version      1.2.3
// @description  在 muse.ai 网页端按计划把文本消息自动发送到主聊天或指定旁聊。纯浏览器脚本，无后端依赖，只需保持一个已登录的标签页开着。
// @author       pingmike2
// @match        https://muse.ai/*
// @match        https://*.muse.ai/*
// @grant        GM_getValue
// @grant        GM_setValue
// @grant        GM_registerMenuCommand
// @grant        GM_setClipboard
// @run-at       document-idle
// @noframes
// ==/UserScript==

(function () {
  'use strict';

  const VERSION = '1.2.3';
  const STATE_KEY = 'm2a_sched_state_v1';
  const TABS_KEY = 'm2a_sched_tabs';
  const NAV_KEY = 'm2a_sched_nav';
  const PENDING_NAV_KEY = 'm2a_sched_pending_nav';
  const LOCK_PREFIX = 'm2a_sched_lock_';
  const TAB_ID = 'tab_' + Math.random().toString(36).slice(2, 10);
  const TICK_MS = 3000;
  const RETRY_MS = 5 * 60 * 1000;
  const LOCK_TTL = 4 * 60 * 1000;
  const SEND_TIMEOUT = 6 * 60 * 1000;
  const MESSAGE_SETTLE_TIMEOUT_MS = 45 * 1000;
  const MESSAGE_SETTLE_GRACE_MS = 3000;
  const MAX_LOGS = 40;
  const DIAG_KEY = '{{SECRET_q8v4diag}}';
  const MAX_DIAG_EVENTS = 300;
  const DIAG_HEARTBEAT_MS = 30000;
  const DIAG_WRITE_MS = 10 * 60 * 1000;
  const DIAG_GAP_MS = 2 * 60 * 1000;
  const MAIN_CHAT = '/';
  const HATCH_COMPOSER = '[data-hatch-composer-root]';
  const HATCH_ACTIONS = '[data-hatch-composer-action-slot]';
  const HATCH_APPROVALS = '[data-hatch-composer-approval-stack]';

  let busy = false;
  let busySince = 0;
  let busyTaskId = null;
  let tickRunning = false;
  let panelEl = null;
  let lastTitleScan = 0;
  let diagHeartbeatAt = 0;
  let diagHeartbeatMono = 0;
  let diagHeartbeatSavedAt = 0;
  let diagVisibilityChangedAt = Date.now();
  let diagFocusChangedAt = 0;
  let diagLastTrustedInputAt = 0;
  const warnCache = new Map();

  /* ---------------- 存储 ---------------- */

  const DEFAULTS = () => ({
    settings: { autoNav: true, paused: false },
    tasks: [],
    logs: [],
  });

  function readState() {
    let st = null;
    try {
      if (typeof GM_getValue === 'function') st = GM_getValue(STATE_KEY, null);
    } catch (_) {}
    if (!st) {
      try { st = JSON.parse(localStorage.getItem(STATE_KEY) || 'null'); } catch (_) {}
    }
    if (!st || typeof st !== 'object') st = DEFAULTS();
    const base = DEFAULTS();
    st.settings = Object.assign(base.settings, st.settings || {});
    st.tasks = Array.isArray(st.tasks) ? st.tasks : [];
    st.logs = Array.isArray(st.logs) ? st.logs : [];
    return st;
  }

  function writeState(st) {
    let ok = false;
    try {
      if (typeof GM_setValue === 'function') { GM_setValue(STATE_KEY, st); ok = true; }
    } catch (_) {}
    if (!ok) {
      try { localStorage.setItem(STATE_KEY, JSON.stringify(st)); } catch (_) {}
    }
  }

  function patchTask(id, patch) {
    const st = readState();
    const t = st.tasks.find(x => x.id === id);
    if (!t) return;
    Object.assign(t, patch);
    writeState(st);
  }

  function saveSettings(patch) {
    const st = readState();
    Object.assign(st.settings, patch);
    writeState(st);
  }

  function addLog(msg, type) {
    const st = readState();
    st.logs.unshift({ ts: Date.now(), msg: String(msg), type: type || 'info' });
    st.logs = st.logs.slice(0, MAX_LOGS);
    writeState(st);
    renderLog();
  }

  function readDiagnosticStore() {
    let value = null;
    try {
      if (typeof GM_getValue === 'function') value = GM_getValue(DIAG_KEY, null);
    } catch (_) {}
    if (!value) {
      try { value = JSON.parse(localStorage.getItem(DIAG_KEY) || 'null'); } catch (_) {}
    }
    if (!value || typeof value !== 'object' || !Array.isArray(value.events)) {
      value = { schema: 1, dropped: 0, events: [] };
    }
    return {
      schema: 1,
      dropped: Math.max(0, Number(value.dropped) || 0),
      events: value.events.filter(event => event && typeof event === 'object').slice(0, MAX_DIAG_EVENTS),
    };
  }

  function writeDiagnosticStore(store) {
    let saved = false;
    try {
      if (typeof GM_setValue === 'function') {
        GM_setValue(DIAG_KEY, store);
        saved = true;
      }
    } catch (_) {}
    if (!saved) {
      try {
        localStorage.setItem(DIAG_KEY, JSON.stringify(store));
        saved = true;
      } catch (_) {}
    }
    return saved;
  }

  /* ---------------- 工具 ---------------- */

  const sleep = ms => new Promise(r => setTimeout(r, ms));
  const now = () => Date.now();

  function esc(s) {
    return String(s == null ? '' : s).replace(/[&<>"']/g, c => (
      { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]
    ));
  }

  function pad(n) { return String(n).padStart(2, '0'); }

  function fmtLogTime(ts) {
    const d = new Date(ts);
    return `${d.getFullYear()}-${pad(d.getMonth() + 1)}-${pad(d.getDate())} ${pad(d.getHours())}:${pad(d.getMinutes())}:${pad(d.getSeconds())}`;
  }

  function fmtDiagTime(date) {
    const offset = -date.getTimezoneOffset();
    const sign = offset >= 0 ? '+' : '-';
    const absolute = Math.abs(offset);
    return `${fmtLogTime(date.getTime())}.${String(date.getMilliseconds()).padStart(3, '0')} GMT${sign}${pad(Math.floor(absolute / 60))}:${pad(absolute % 60)}`;
  }

  function diagBool(fn) {
    try { return !!fn(); } catch (_) { return null; }
  }

  function diagNavigationType() {
    try {
      const entry = performance.getEntriesByType('navigation')[0];
      return entry && entry.type ? entry.type : 'unknown';
    } catch (_) { return 'unknown'; }
  }

  function diagSnapshot(detail) {
    const date = new Date();
    const screenInfo = window.screen || {};
    const pageLoadedAt = Number(performance.timeOrigin);
    const hasInput = diagLastTrustedInputAt > 0;
    return Object.assign({
      at: date.toISOString(),
      localTime: fmtDiagTime(date),
      timezone: (() => {
        try { return Intl.DateTimeFormat().resolvedOptions().timeZone || ''; } catch (_) { return ''; }
      })(),
      monoMs: Math.round(performance.now()),
      pageAgeMs: Number.isFinite(pageLoadedAt) ? Math.max(0, Math.round(date.getTime() - pageLoadedAt)) : null,
      pageLoadedAt: Number.isFinite(pageLoadedAt) ? new Date(pageLoadedAt).toISOString() : null,
      navigationType: diagNavigationType(),
      path: location.pathname,
      readyState: document.readyState,
      visibilityState: document.visibilityState,
      hasFocus: diagBool(() => document.hasFocus()),
      hidden: !!document.hidden,
      wasDiscarded: typeof document.wasDiscarded === 'boolean' ? document.wasDiscarded : null,
      online: diagBool(() => navigator.onLine),
      visibilityAgeMs: Math.max(0, date.getTime() - diagVisibilityChangedAt),
      focusAgeMs: diagFocusChangedAt ? Math.max(0, date.getTime() - diagFocusChangedAt) : null,
      trustedInputAgeMs: hasInput ? Math.max(0, date.getTime() - diagLastTrustedInputAt) : null,
      window: `${window.innerWidth || 0}x${window.innerHeight || 0}`,
      screen: `${screenInfo.width || 0}x${screenInfo.height || 0}`,
      screenAvailable: `${screenInfo.availWidth || 0}x${screenInfo.availHeight || 0}`,
      screenExtended: typeof screenInfo.isExtended === 'boolean' ? screenInfo.isExtended : null,
      screenOrientation: screenInfo.orientation && screenInfo.orientation.type ? screenInfo.orientation.type : null,
      devicePixelRatio: Number(window.devicePixelRatio) || null,
      userAgent: navigator.userAgent || '',
    }, detail || {});
  }

  function addDiagnosticEvent(type, detail) {
    const store = readDiagnosticStore();
    const event = diagSnapshot(Object.assign({}, detail || {}, { type }));
    store.events.unshift(event);
    if (store.events.length > MAX_DIAG_EVENTS) {
      store.dropped += store.events.length - MAX_DIAG_EVENTS;
      store.events = store.events.slice(0, MAX_DIAG_EVENTS);
    }
    writeDiagnosticStore(store);
    renderUnattendedLog();
    return event;
  }

  function diagnosticStorageLabel() {
    return typeof GM_getValue === 'function' && typeof GM_setValue === 'function'
      ? 'Tampermonkey 本机脚本存储（GM_getValue/GM_setValue；不可用时回退到当前站点的 localStorage）'
      : '当前站点的 localStorage';
  }

  function unattendedDiagnostics() {
    const store = readDiagnosticStore();
    return JSON.stringify({
      format: 'muse-scheduler-unattended-diagnostics',
      schema: 1,
      exportedAt: new Date().toISOString(),
      exportedLocalTime: fmtDiagTime(new Date()),
      scriptVersion: VERSION,
      storage: diagnosticStorageLabel(),
      retention: {
        maxEvents: MAX_DIAG_EVENTS,
        droppedOldest: store.dropped,
      },
      limits: [
        '浏览器无法直接识别 HDMI 假负载或虚拟显示驱动，只能记录 window.screen 和可见性/焦点状态',
        'navigator.onLine 不能证明代理到 Muse 的连通性',
        '页面被冻结时脚本无法写日志；恢复后的定时器间隔和 reload 前后事件用于判断是否发生过延迟或重载',
      ],
      currentSnapshot: diagSnapshot({ type: 'export_current_snapshot' }),
      eventsNewestFirst: store.events,
    }, null, 2);
  }

  function copyUnattendedDiagnostics() {
    const text = unattendedDiagnostics();
    console.log('[muse-sched] 无人值守诊断\n' + text);
    copyText(text).then(ok => {
      toast(ok ? '无人值守诊断已复制' : '复制失败，请从控制台复制', ok ? 'ok' : 'warn');
    });
  }

  function fmt(ts) {
    if (!ts) return '—';
    const d = new Date(ts);
    return `${d.getMonth() + 1}/${d.getDate()} ${pad(d.getHours())}:${pad(d.getMinutes())}`;
  }

  function localDateTime(d) {
    return `${String(d.getFullYear()).padStart(4, '0')}-${pad(d.getMonth() + 1)}-${pad(d.getDate())}T${pad(d.getHours())}:${pad(d.getMinutes())}`;
  }

  function threadOfPath(p) {
    const m = String(p || '').match(/^\/thread\/([A-Za-z0-9_-]+)/);
    return m ? m[1] : '';
  }

  function chatPath(path) {
    if (path === MAIN_CHAT) return MAIN_CHAT;
    return String(path || '').match(/^\/thread\/[A-Za-z0-9_-]+(?=\/?$)/)?.[0] || '';
  }

  function chatLabel(path) {
    return path === MAIN_CHAT ? '主聊天' : path;
  }

  function normThread(v) {
    const s = String(v || '').trim();
    if (!s) return '';
    let m = s.match(/thread\/([A-Za-z0-9_-]+)/);
    if (m) return '/thread/' + m[1];
    if (/^[A-Za-z0-9_-]{4,}$/.test(s)) return '/thread/' + s;
    return '';
  }

  function cleanTitle(s) {
    let t = String(s || '').replace(/\s+/g, ' ').trim();
    if (!t) return '';
    t = t.replace(/\s*[|·\-–—]\s*(muse(\.ai)?|muse\s*ai|koda)\s*$/i, '').trim();
    if (/^(muse|muse\.ai|koda|new thread|untitled|新对话|新会话|新聊天|新话题)$/i.test(t)) return '';
    if (t.length > 120) t = t.slice(0, 120) + '…';
    return t;
  }

  function looksLikeId(t, id) {
    if (!t) return true;
    if (id && t.indexOf(id) >= 0) return true;
    if (/^https?:\/\//i.test(t) || /\/thread\//i.test(t)) return true;
    if (/^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/i.test(t)) return true;
    return false;
  }

  function textOf(el, id) {
    const raw = String(el.innerText || el.textContent || '').trim();
    if (!raw || raw.length > 200) return '';
    const first = raw.split('\n')[0];
    if (looksLikeId(first, id)) return '';
    return cleanTitle(first);
  }

  function sidebarActiveTitle(id) {
    let scopes = [];
    try {
      scopes = [...document.querySelectorAll('aside, nav, [role="navigation"], [class*="sidebar" i]')];
    } catch (_) {}
    const uiWords = /^(chats?|all chats|我全部的会话|new chat|新对话|设置|settings|搜索|search)$/i;
    for (const scope of scopes) {
      if (!isVisible(scope)) continue;
      let act = null;
      try {
        act = scope.querySelector(
          '[aria-current="page"], [data-active="true"], [aria-selected="true"], .active, .selected'
        );
      } catch (_) {}
      if (!act || !isVisible(act)) continue;
      const t = textOf(act, id);
      if (t && !uiWords.test(t)) return t;
    }
    return '';
  }

  function navChatTitle(id) {
    let items = [];
    try {
      items = [...document.querySelectorAll('[data-testid="hatch-nav-chat"]')];
    } catch (_) {}
    if (!items.length) return '';

    const titleOf = el => {
      const raw = String(el.innerText || el.textContent || '').trim();
      if (!raw) return '';
      return cleanTitle(raw.split('\n')[0]);
    };

    const idAttrs = ['href', 'data-href', 'data-thread-id', 'data-threadid', 'data-chat-id', 'data-id', 'data-key'];
    for (const it of items) {
      let matched = false;
      for (const a of idAttrs) {
        const v = it.getAttribute(a);
        if (v && v.indexOf(id) >= 0) { matched = true; break; }
      }
      if (!matched && it.querySelector) {
        try { matched = !!it.querySelector(`a[href*="${id}"]`); } catch (_) {}
      }
      if (!matched) continue;
      const t = titleOf(it);
      if (t && !looksLikeId(t, id)) return t;
    }

    const act = items.find(it => {
      if (it.getAttribute('aria-current') === 'page') return true;
      if (it.getAttribute('data-active') === 'true') return true;
      const cls = String(it.className || '');
      return /(^|[\s_-])(active|selected|current)([\s_-]|$)/i.test(cls);
    });
    if (act) {
      const t = titleOf(act);
      if (t && !looksLikeId(t, id)) return t;
    }
    return '';
  }

  function getThreadTitle() {
    const id = threadOfPath(location.pathname);
    if (!id) return '';

    const navTitle = navChatTitle(id);
    if (navTitle) return navTitle;

    const refs = [];
    const actionLike = /^(复制|分享|打开|继续|删除|重命名|置顶|取消置顶|open|copy|share|continue|delete|rename|pin)$/i;
    try {
      const nodes = document.querySelectorAll(
        `a[href*="${id}"], [data-thread-id*="${id}"], [data-threadid*="${id}"], [data-id*="${id}"]`
      );
      for (const el of nodes) {
        let t = textOf(el, id);
        if (!t && typeof el.closest === 'function') {
          const wrap = el.closest('li, [role="listitem"], [role="option"], [data-testid*="thread"]');
          if (wrap) t = textOf(wrap, id);
        }
        if (!t || actionLike.test(t)) continue;
        refs.push({ t, visible: isVisible(el) });
      }
    } catch (_) {}

    const visibleRef = refs.find(r => r.visible);
    if (visibleRef) return visibleRef.t;
    if (refs.length) return refs[0].t;

    const inSidebar = sidebarActiveTitle(id);
    if (inSidebar) return inSidebar;

    try {
      const heads = document.querySelectorAll(
        '.hatch-route-header-title, main h1, main h2, [role="main"] h1, [role="main"] h2, header h1, header h2'
      );
      for (const h of heads) {
        if (!isVisible(h)) continue;
        const t = textOf(h, id);
        if (t) return t;
      }
    } catch (_) {}

    const docTitle = cleanTitle(document.title);
    return looksLikeId(docTitle, id) ? '' : docTitle;
  }

  function titleDiagnostics() {
    const id = threadOfPath(location.pathname);
    const lines = [
      'URL: ' + location.href,
      'threadId: ' + (id || '(none)'),
      'document.title: ' + JSON.stringify(document.title),
      'chosen: ' + JSON.stringify(getThreadTitle()),
      'busy: ' + busy + ' (since ' + (busySince ? Math.round((Date.now() - busySince) / 1000) + 's' : '-') + ')',
      'paused: ' + readState().settings.paused,
      '--- elements referencing thread id ---',
    ];
    try {
      const nodes = document.querySelectorAll(
        `a[href*="${id}"], [data-thread-id*="${id}"], [data-threadid*="${id}"], [data-id*="${id}"]`
      );
      let n = 0;
      for (const el of nodes) {
        if (n++ >= 20) break;
        lines.push(
          `<${el.tagName.toLowerCase()}> href=${JSON.stringify(el.getAttribute('href') || '')} ` +
          `data-id=${JSON.stringify(el.getAttribute('data-id') || '')} ` +
          `visible=${isVisible(el)} text=${JSON.stringify(String(el.innerText || '').slice(0, 100))}`
        );
      }
      if (!n) lines.push('(none)');
    } catch (_) {}
    lines.push('--- sidebar active ---');
    try {
      const act = document.querySelector(
        'aside [aria-current="page"], nav [aria-current="page"], aside [data-active="true"], nav [data-active="true"]'
      );
      lines.push(act ? `<${act.tagName.toLowerCase()}> ${JSON.stringify(String(act.innerText || '').slice(0, 120))}` : '(none)');
    } catch (_) {}
    lines.push('--- hatch-nav-chat items ---');
    try {
      const items = [...document.querySelectorAll('[data-testid="hatch-nav-chat"]')].slice(0, 10);
      if (!items.length) lines.push('(none)');
      for (const it of items) {
        const attrs = {};
        for (const a of ['href', 'data-href', 'data-thread-id', 'data-threadid', 'data-chat-id', 'data-id', 'aria-current']) {
          const v = it.getAttribute(a);
          if (v) attrs[a] = v;
        }
        lines.push(
          `<${it.tagName.toLowerCase()}> cls=${JSON.stringify(String(it.className || '').slice(0, 60))} ` +
          `attrs=${JSON.stringify(attrs)} text=${JSON.stringify(String(it.innerText || '').slice(0, 90))}`
        );
      }
    } catch (_) {}
    return lines.join('\n');
  }

  function nextDaily(hhmm, from) {
    const parts = String(hhmm || '09:00').split(':').map(Number);
    const d = new Date(from);
    d.setHours(parts[0] || 0, parts[1] || 0, 0, 0);
    if (d.getTime() <= from) d.setDate(d.getDate() + 1);
    return d.getTime();
  }

  function parseCronField(field, min, max, names = []) {
    const numberOf = value => {
      if (/^\d+$/.test(value)) return Number(value);
      const index = names.indexOf(value);
      return index < 0 ? NaN : min + index;
    };
    const values = new Set();
    for (const part of field.split(',')) {
      const match = /^(\*|[0-9]+|[A-Z]{3})(?:-([0-9]+|[A-Z]{3}))?(?:\/([0-9]+))?$/.exec(part);
      if (!match) return null;
      const [, start, end, stride] = match;
      if ((start === '*' && end) || (stride && start !== '*' && !end)) return null;
      const first = start === '*' ? min : numberOf(start);
      const last = start === '*' ? max : end ? numberOf(end) : first;
      const step = stride ? Number(stride) : 1;
      if (!(first >= min && last <= max && first <= last) || !Number.isSafeInteger(step) || step < 1) return null;
      for (let value = first; value <= last; value += step) values.add(value);
    }
    return values;
  }

  function parseCron(expr) {
    const fields = String(expr || '').trim().toUpperCase().split(/\s+/);
    if (fields.length !== 5) return null;
    const [minute, hour, day, month, weekday] = fields;
    const minutes = parseCronField(minute, 0, 59);
    const hours = parseCronField(hour, 0, 23);
    const days = parseCronField(day, 1, 31);
    const months = parseCronField(month, 1, 12, 'JAN FEB MAR APR MAY JUN JUL AUG SEP OCT NOV DEC'.split(' '));
    const weekdays = parseCronField(weekday, 0, 7, 'SUN MON TUE WED THU FRI SAT'.split(' '));
    if (!minutes || !hours || !days || !months || !weekdays) return null;
    if (weekdays.delete(7)) weekdays.add(0);
    return { minutes, hours, days, months, weekdays, requireBothDays: day.startsWith('*') || weekday.startsWith('*') };
  }

  function nextCron(cron, from) {
    const minuteMs = 60 * 1000;
    const start = new Date(from);
    // Weekdays and leap dates repeat every 400 Gregorian years.
    const limit = new Date(start.getFullYear() + 400, start.getMonth(), start.getDate() + 1).getTime();
    let at = Math.floor(from / minuteMs) * minuteMs + minuteMs;
    while (at < limit) {
      const d = new Date(at);
      const year = d.getFullYear();
      const month = d.getMonth();
      if (!cron.months.has(month + 1)) {
        at = new Date(year, month + 1, 1).getTime();
        continue;
      }
      const day = cron.days.has(d.getDate());
      const weekday = cron.weekdays.has(d.getDay());
      const matchesDay = cron.requireBothDays ? day && weekday : day || weekday;
      if (!matchesDay) {
        at = new Date(year, month, d.getDate() + 1).getTime();
        continue;
      }
      // Advance in real minutes so skipped and repeated local times are handled correctly.
      if (cron.hours.has(d.getHours()) && cron.minutes.has(d.getMinutes())) return at;
      at += minuteMs;
    }
    return 0;
  }

  function computeNext(task, from) {
    const s = task.schedule || {};
    if (s.type === 'interval') return from + Math.max(1, Number(s.minutes) || 30) * 60000;
    if (s.type === 'daily') return nextDaily(s.time, from);
    if (s.type === 'cron') {
      const cron = parseCron(s.expr);
      return cron ? nextCron(cron, from) : 0;
    }
    if (s.type === 'once') return Number(s.at) || 0;
    return from + 3600000;
  }

  function describe(task) {
    const s = task.schedule || {};
    if (s.type === 'interval') return `每 ${Math.max(1, Number(s.minutes) || 30)} 分钟`;
    if (s.type === 'daily') return `每天 ${s.time || '09:00'}`;
    if (s.type === 'cron') return `Cron ${s.expr}`;
    return `一次 ${fmt(Number(s.at) || 0)}`;
  }

  function isVisible(el) {
    if (!el || !el.getBoundingClientRect) return false;
    const r = el.getBoundingClientRect();
    if (r.width <= 0 || r.height <= 0) return false;
    const cs = getComputedStyle(el);
    return cs.visibility !== 'hidden' && cs.display !== 'none';
  }

  function isPageControl(el) {
    return isVisible(el) && !panelEl?.contains(el);
  }

  function waitFor(fn, timeout, interval) {
    return new Promise(resolve => {
      const t0 = now();
      const step = interval || 250;
      (function loop() {
        let v = null;
        try { v = fn(); } catch (_) {}
        if (v) return resolve(v);
        if (now() - t0 >= timeout) return resolve(null);
        setTimeout(loop, step);
      })();
    });
  }

  async function waitIdle(maxMs, stallMs, findTarget) {
    const t0 = now();
    const sig = () => {
      const nodes = document.querySelectorAll('div[class*="hatch-chat-groupable-bubble"],div[class*="hatch-agent-bubble"]');
      if (!nodes.length) return '0';
      const last = nodes[nodes.length - 1];
      return nodes.length + ':' + (last.textContent || '').length;
    };
    let lastSig = sig();
    let lastChange = now();
    while (now() - t0 < maxMs) {
      if (!isGenerating(findTarget())) return { idle: true, stalled: false };
      const cur = sig();
      if (cur !== lastSig) {
        lastSig = cur;
        lastChange = now();
      } else if (now() - lastChange >= stallMs) {
        return { idle: false, stalled: true };
      }
      await sleep(2000);
    }
    return { idle: false, stalled: false };
  }

  /* ---------------- 页面操作 ---------------- */

  function findComposer(main = chatPath(location.pathname) === MAIN_CHAT, includeDisabled = false) {
    const all = [...document.querySelectorAll('textarea,[contenteditable="true"],[role="textbox"]')]
      .filter(el => isPageControl(el) && (includeDisabled ||
        (!el.disabled && !el.readOnly && el.getAttribute('aria-disabled') !== 'true')));
    if (!all.length) return null;
    const hatch = main ? all.filter(el => (el.tagName === 'TEXTAREA' || el.isContentEditable) && el.closest(HATCH_COMPOSER)) : [];
    if (main && new Set(hatch.map(el => el.closest(HATCH_COMPOSER))).size !== 1) return null;
    const boxed = all.filter(el => {
      try { return !!el.closest('[data-testid*="composer" i]'); } catch (_) { return false; }
    });
    const inForm = all.filter(el => {
      try {
        const f = el.closest('form');
        return !!(f && f.querySelector('[data-testid*="composer" i]'));
      } catch (_) { return false; }
    });
    const pool = main ? hatch : (inForm.length ? inForm : (boxed.length ? boxed : all));
    const score = el => {
      const r = el.getBoundingClientRect();
      let s = Math.max(1, r.width) * Math.max(1, r.height);
      if (el.isContentEditable) s *= 2.5;
      if (r.bottom > window.innerHeight * 0.55) s *= 3;
      return s;
    };
    pool.sort((a, b) => score(b) - score(a));
    return pool[0];
  }

  function composerStatus(main = chatPath(location.pathname) === MAIN_CHAT) {
    const selector = 'textarea,[contenteditable="true"],[role="textbox"]';
    const candidates = [...document.querySelectorAll(selector)];
    const visible = candidates.filter(isPageControl);
    const usable = visible.filter(el =>
      !el.disabled && !el.readOnly && el.getAttribute('aria-disabled') !== 'true'
    );
    const roots = main ? [...document.querySelectorAll(HATCH_COMPOSER)] : [];
    const visibleRoots = roots.filter(isPageControl);
    return [
      `目标=${chatLabel(chatPath(location.pathname) || '非会话页')}`,
      `ready=${document.readyState || 'unknown'}`,
      `visibility=${document.visibilityState || 'unknown'}`,
      `focus=${typeof document.hasFocus === 'function' ? document.hasFocus() : 'unknown'}`,
      `online=${typeof navigator !== 'undefined' ? navigator.onLine : 'unknown'}`,
      `编辑区=${candidates.length}/${visible.length}/${usable.length}(总数/可见/可用)`,
      main ? `主聊天容器=${roots.length}/${visibleRoots.length}(总数/可见)` : ''
    ].filter(Boolean).join('，');
  }

  function composerText(el) {
    if (!el) return '';
    return (el.isContentEditable ? el.innerText : el.value) || '';
  }

  function composerHasDraft() {
    const composers = chatPath(location.pathname) === MAIN_CHAT
      ? [...document.querySelectorAll(`${HATCH_COMPOSER} textarea, ${HATCH_COMPOSER} [contenteditable="true"]`)].filter(isPageControl)
      : [findComposer(false, true)];
    return composers.some(el => composerText(el).trim());
  }

  function panelHasDraft() {
    if (!panelEl) return false;
    const t = panelEl.querySelector('#m2a-thread');
    const x = panelEl.querySelector('#m2a-text');
    const cron = panelEl.querySelector('#m2a-cron');
    return !!(t?.value.trim() || x?.value.trim() || (panelEl.querySelector('#m2a-type').value === 'cron' && cron?.value.trim()));
  }

  function onScreen(el, pad) {
    try {
      const r = el.getBoundingClientRect();
      const p = pad || 0;
      return r.width > 0 && r.height > 0 &&
        r.bottom > -p && r.right > -p &&
        r.top < window.innerHeight + p && r.left < window.innerWidth + p;
    } catch (_) { return false; }
  }

  function isGenerating(composer = findComposer()) {
    const scope = composer && composerScope(composer);
    if (chatPath(location.pathname) === MAIN_CHAT) {
      return !!scope && (scope.getAttribute('aria-busy') === 'true' ||
        [...scope.querySelectorAll('[data-testid="hatch-composer-stop-button"]')].some(isVisible));
    }
    const hit = [...document.querySelectorAll('button,[role="button"]')].some(b => {
      const raw = (b.getAttribute('aria-label') || '') + ' ' + (b.getAttribute('data-testid') || '') + ' ' + (b.innerText || '');
      if (!/stop|停止/i.test(raw)) return false;
      if (!onScreen(b)) return false;
      if (scope && scope.contains(b)) return true;
      return /^(hatch-composer-stop-button|stop|stop generating|停止|停止生成)$/i.test(
        (b.getAttribute('data-testid') || b.getAttribute('aria-label') || '').trim()
      );
    });
    return hit;
  }

  function scrollChatToBottom() {
    try {
      const els = [...document.querySelectorAll('*')].filter(e => {
        const s = getComputedStyle(e);
        return (s.overflowY === 'auto' || s.overflowY === 'scroll') && e.scrollHeight > e.clientHeight + 100;
      });
      els.sort((a, b) => b.scrollHeight - a.scrollHeight);
      if (els[0]) els[0].scrollTop = els[0].scrollHeight;
      const sc = document.scrollingElement || document.body;
      if (sc) sc.scrollTop = sc.scrollHeight;
    } catch (_) {}
  }

  function userBubbles() {
    try {
      const items = [...document.querySelectorAll('[data-message-item][data-message-role="user"]')];
      if (items.length) return items;
      return [...document.querySelectorAll('div[class*="hatch-chat-groupable-bubble"]')]
        .filter(el => !/hatch-agent-bubble-bg/.test(String(el.className || '')));
    } catch (_) { return []; }
  }

  function sendMessageState(bubbles, text) {
    const normalize = value => String(value || '').replace(/\s+/g, ' ').trim();
    const expected = normalize(text);
    const bubble = [...bubbles].reverse().find(el => normalize(el.innerText || el.textContent).includes(expected));
    if (!bubble) return { found: false, failed: false, sending: false };
    let scope = bubble.closest?.('[data-message-item]') || bubble;
    let ancestor = scope.parentElement;
    for (let depth = 0; ancestor && depth < 5; depth += 1, ancestor = ancestor.parentElement) {
      if (/(^|\s)group\/msg(\s|$)/.test(String(ancestor.className || ''))) {
        scope = ancestor;
        break;
      }
    }
    const alertNodes = [...scope.querySelectorAll(
      '[role="alert"], [data-pel-impression="error_content_impression"], .text-text-destructive'
    )];
    const statusNodes = [...scope.querySelectorAll('[role="status"]')];
    const sendingNode = statusNodes.find(node => /仍在发送中|still sending/i.test(node.textContent || ''));
    const busyNode = scope.querySelector('.hatch-chat-groupable-bubble[aria-busy="true"]');
    const failure = /未确认送达|未能送达|发送失败|发送未成功|failed to send|not delivered|delivery failed|delivery not confirmed/i;
    const failed = alertNodes.some(node =>
      failure.test(normalize(node.textContent)) ||
      node.getAttribute('data-pel-impression') === 'error_content_impression'
    );
    return {
      found: true,
      failed,
      sending: !failed && (!!busyNode || !!sendingNode),
    };
  }

  async function waitForMessageSettlement(messageState) {
    const startedAt = now();
    let finalState = null;
    let settledAt = 0;
    let sawSending = false;
    while (now() - startedAt < MESSAGE_SETTLE_TIMEOUT_MS) {
      const state = messageState();
      if (state.failed) {
        return { kind: 'failed', elapsedMs: now() - startedAt, sawSending };
      }
      if (state.found) {
        finalState = state;
        if (state.sending) {
          sawSending = true;
          settledAt = 0;
        } else if (!settledAt) {
          settledAt = now();
        } else if (now() - settledAt >= MESSAGE_SETTLE_GRACE_MS) {
          return { kind: 'settled', elapsedMs: now() - startedAt, sawSending };
        }
      }
      await sleep(250);
    }
    if (finalState?.failed) {
      return { kind: 'failed', elapsedMs: now() - startedAt, sawSending };
    }
    return {
      kind: finalState ? 'timeout' : 'missing',
      elapsedMs: now() - startedAt,
      sawSending,
    };
  }

  function setNativeValue(el, value) {
    const proto = el instanceof HTMLTextAreaElement
      ? HTMLTextAreaElement.prototype
      : HTMLInputElement.prototype;
    const setter = Object.getOwnPropertyDescriptor(proto, 'value').set;
    setter.call(el, value);
    el.dispatchEvent(new Event('input', { bubbles: true }));
    el.dispatchEvent(new Event('change', { bubbles: true }));
  }

  function fillComposer(el, text) {
    el.scrollIntoView({ block: 'center', inline: 'nearest' });
    el.focus();
    if (!el.isContentEditable) {
      setNativeValue(el, text);
      return;
    }
    const sel = window.getSelection();
    const range = document.createRange();
    range.selectNodeContents(el);
    sel.removeAllRanges();
    sel.addRange(range);
    let ok = false;
    try { ok = document.execCommand('insertText', false, text); } catch (_) {}
    if (!ok) {
      el.textContent = text;
      el.dispatchEvent(new InputEvent('input', { bubbles: true, data: text, inputType: 'insertText' }));
    }
  }

  function sendLabel(btn) {
    return (btn.getAttribute('aria-label') || '') + ' ' +
      (btn.getAttribute('data-testid') || '') + ' ' +
      (btn.getAttribute('title') || '') + ' ' +
      (btn.innerText || '');
  }

  function btnKey(btn) {
    const part = s => String(s || '').replace(/\s+/g, ' ').trim().slice(0, 40);
    return ['btn', btn.tagName.toLowerCase(), btn.getAttribute('data-testid') || '',
      btn.getAttribute('aria-label') || '', btn.getAttribute('title') || '', part(btn.innerText)].join('|');
  }

  function hasReadySend(composer) {
    const cRect = composer.getBoundingClientRect();
    const dist = el => {
      const r = el.getBoundingClientRect();
      return Math.abs((r.left + r.width / 2) - (cRect.right - 16)) +
        Math.abs((r.top + r.height / 2) - (cRect.top + cRect.height / 2));
    };
    const btns = [...document.querySelectorAll('button,[role="button"]')]
      .filter(isPageControl)
      .sort((a, b) => dist(a) - dist(b));
    const exact = btns.find(b => /^(send|send message|发送|发送消息)$/i.test(
      (b.getAttribute('aria-label') || b.getAttribute('title') || '').trim()
    ));
    const loose = btns.filter(b => dist(b) < 300).find(b => /send|发送/i.test(sendLabel(b)));
    const t = exact || loose;
    return !!t && !t.disabled && t.getAttribute('aria-disabled') !== 'true';
  }

  function composerScope(composer) {
    try {
      return (chatPath(location.pathname) === MAIN_CHAT && composer.closest(HATCH_COMPOSER)) || composer.closest('form') ||
        composer.closest('[data-testid*="composer" i]') || composer.parentElement;
    } catch (_) {
      return composer.parentElement;
    }
  }

  function btnBad(btn) {
    try { if (btn.querySelector('input[type="file"]')) return true; } catch (_) {}
    return /attach|upload|file|image|photo|mic|voice|stop|model|tool|more|menu|设置|附件|图片|语音|停止|更多/i.test(sendLabel(btn));
  }

  function clickButton(btn) {
    try { btn.scrollIntoView({ block: 'nearest', inline: 'nearest' }); } catch (_) {}
    try {
      for (const type of ['mousedown', 'mouseup']) {
        btn.dispatchEvent(new MouseEvent(type, { bubbles: true, cancelable: true, view: window, button: 0 }));
      }
    } catch (_) {}
    try { btn.click(); } catch (_) {}
  }

  function dismissPopup() {
    try {
      for (const type of ['keydown', 'keyup']) {
        document.body.dispatchEvent(new KeyboardEvent(type, {
          key: 'Escape', code: 'Escape', keyCode: 27, which: 27, bubbles: true, cancelable: true,
        }));
      }
    } catch (_) {}
  }

  function pressEnterKey(composer, mod) {
    try { composer.focus(); } catch (_) {}
    for (const type of ['keydown', 'keypress', 'keyup']) {
      composer.dispatchEvent(new KeyboardEvent(type, Object.assign({
        key: 'Enter', code: 'Enter', keyCode: 13, which: 13, bubbles: true, cancelable: true,
      }, mod)));
    }
  }

  function sendCandidates(composer, beforeBtns, main = false) {
    const out = [];
    const all = [...document.querySelectorAll('button,[role="button"]')].filter(isPageControl);
    const scope = composerScope(composer);
    const inner = scope && scope.querySelectorAll
      ? [...scope.querySelectorAll('button,[role="button"]')].filter(isPageControl)
      : [];
    const exactRe = /^(send|send message|send now|发送|发送消息)$/i;
    const labelOf = b => (b.getAttribute('aria-label') || b.getAttribute('title') || '').trim();
    const exact = b => exactRe.test(labelOf(b)) || b.getAttribute('data-testid') === 'hatch-composer-send-button';
    const loose = b => /send|发送/i.test(sendLabel(b));
    const usable = b => !b.disabled && b.getAttribute('aria-disabled') !== 'true' && !btnBad(b);
    const push = (tag, el) => { if (el) out.push({ tag, el }); };

    if (main) {
      const canSend = b => usable(b) && !b.closest(HATCH_APPROVALS);
      const actions = inner.filter(b => b.closest(HATCH_ACTIONS));
      const lastAction = actions.at(-1);
      push('主聊天发送', inner.find(b => canSend(b) && exact(b)) || (lastAction && canSend(lastAction) ? lastAction : null));
      return out;
    }

    push('框内发送', inner.find(b => usable(b) && exact(b)) || inner.find(b => usable(b) && loose(b)));

    if (beforeBtns) {
      const fresh = all.filter(b => !beforeBtns.has(b) && usable(b));
      push('新按钮', fresh.find(exact) || fresh.find(loose) || (fresh.length === 1 ? fresh[0] : null));
    }

    const cRect = composer.getBoundingClientRect();
    const gap = el => {
      const r = el.getBoundingClientRect();
      const dx = Math.max(0, cRect.left - r.right, r.left - cRect.right);
      const dy = Math.max(0, cRect.top - r.bottom, r.top - cRect.bottom);
      return Math.sqrt(dx * dx + dy * dy);
    };
    const nearby = all.filter(usable).sort((a, b) => gap(a) - gap(b));
    push('附近发送',
      nearby.find(b => gap(b) < 400 && exact(b)) || nearby.find(b => gap(b) < 400 && loose(b)));

    const cy = cRect.top + cRect.height / 2;
    const row = all.filter(usable).filter(b => {
      const r = b.getBoundingClientRect();
      return Math.abs((r.top + r.height / 2) - cy) < Math.max(60, Math.min(150, cRect.height)) &&
        r.left > cRect.left - 60;
    }).sort((a, b) => b.getBoundingClientRect().right - a.getBoundingClientRect().right);
    push('同一行最右', row[0]);

    const last = inner.filter(usable).slice(-1)[0];
    push('框内最后一个', last);

    const seen = new Set();
    return out.filter(c => {
      if (!c.el || seen.has(c.el)) return false;
      seen.add(c.el);
      return true;
    });
  }

  async function attemptSend(composer, text, beforeBtns, ok, checkTarget, main) {
    const tried = [];
    const pref = readState().settings.sendPref || '';
    const restoreSendText = () => {
      if (main) return;
      dismissPopup();
      const cur = composerText(composer).trim();
      if (cur && cur !== text.trim()) fillComposer(composer, text);
    };
    const cands = sendCandidates(composer, beforeBtns, main);
    if (pref.indexOf('btn|') === 0) {
      const i = cands.findIndex(c => btnKey(c.el) === pref);
      if (i > 0) cands.unshift(cands.splice(i, 1)[0]);
    }
    for (const c of cands) {
      if (tried.length && ok()) return { ok: true, how: '页面已确认', tried };
      checkTarget();
      const label = (sendLabel(c.el).trim().replace(/\s+/g, ' ').slice(0, 32)) || c.el.tagName.toLowerCase();
      if (!c.el.isConnected) continue;
      clickButton(c.el);
      tried.push(c.tag + ':' + label);
      addLog('尝试发送（' + c.tag + '）：' + label, 'info');
      await sleep(500);
      scrollChatToBottom();
      if (await waitFor(ok, 2500, 200)) return { ok: true, how: c.tag + '：' + label, tried, el: c.el };
      checkTarget();
      restoreSendText();
    }
    const keys = [['Ctrl+Enter', { ctrlKey: true }], ['Enter', {}]];
    if (main) keys.reverse();
    else if (pref.indexOf('enter|') === 0) {
      const i = keys.findIndex(k => k[0] === pref.slice(6));
      if (i > 0) keys.unshift(keys.splice(i, 1)[0]);
    }
    for (const pair of keys) {
      if (tried.length && ok()) return { ok: true, how: '页面已确认', tried };
      checkTarget();
      pressEnterKey(composer, pair[1]);
      tried.push(pair[0]);
      addLog('尝试发送：' + pair[0], 'info');
      await sleep(600);
      scrollChatToBottom();
      if (await waitFor(ok, 2500, 200)) return { ok: true, how: pair[0], tried, key: pair[0] };
      checkTarget();
      restoreSendText();
    }
    return { ok: false, how: '', tried };
  }

  async function performSend(task) {
    const target = chatPath(task.thread);
    const main = target === MAIN_CHAT;
    const missingComposer = '未找到聊天输入框（可能未登录或页面未加载完）';
    const onTarget = () => target && chatPath(location.pathname) === target;
    const checkThread = () => {
      if (!onTarget()) {
        throw new Error('当前页面不是目标会话');
      }
    };
    const checkComposer = composer => {
      checkThread();
      if (!composer) throw new Error(missingComposer);
      const existing = composerText(composer).trim();
      if (existing && existing !== task.text.trim()) {
        throw new Error('输入框已有未发送内容，已跳过以免覆盖草稿');
      }
    };

    const findTarget = () => {
      checkThread();
      return findComposer(main);
    };
    checkThread();
    const composerWaitStarted = now();
    const initial = await waitFor(() => !onTarget() || findComposer(main), 30000);
    checkThread();
    if (!initial) {
      const elapsed = Math.round((now() - composerWaitStarted) / 1000);
      addLog(`输入框等待 ${elapsed} 秒后超时（设定 30 秒）：${composerStatus(main)}`, 'warn');
      return { status: 'no-composer', message: missingComposer };
    }
    checkComposer(initial);

    const w = await waitIdle(180000, 150000, findTarget);
    if (!w.idle && !w.stalled) throw new Error('会话一直在生成中，本次跳过（5 分钟后重试）');
    const composer = findTarget();
    checkComposer(composer);
    const checkTarget = () => {
      checkThread();
      if (!composer.isConnected || (main && findComposer(true) !== composer)) {
        throw new Error('聊天输入框已切换，本次发送已停止');
      }
    };
    const checkSend = () => {
      checkTarget();
      if (main && composer.closest(HATCH_COMPOSER).querySelector(HATCH_APPROVALS)) {
        throw new Error('主聊天有待确认的操作，本次发送已停止');
      }
      if (main && composerText(composer).trim() !== task.text.trim()) {
        throw new Error('主聊天输入框内容已变化，本次发送已停止');
      }
    };
    if (w.stalled && main) throw new Error('主聊天仍在生成，本次跳过（5 分钟后重试）');
    if (w.stalled) addLog('生成状态长时间无变化，按卡住处理，继续发送', 'warn');

    if (main && composer.closest(HATCH_COMPOSER).querySelector(HATCH_APPROVALS)) {
      throw new Error('主聊天有待确认的操作，本次发送已停止');
    }
    const beforeBtns = main ? null : new Set([...document.querySelectorAll('button,[role="button"]')]);
    try {
      for (const type of ['mousedown', 'mouseup', 'click']) {
        composer.dispatchEvent(new MouseEvent(type, { bubbles: true, cancelable: true, view: window, button: 0 }));
      }
    } catch (_) {}
    fillComposer(composer, task.text);
    await sleep(150);
    checkTarget();
    if (composerText(composer).trim() !== task.text.trim()) {
      fillComposer(composer, task.text);
      await sleep(150);
      checkTarget();
    }
    if (composerText(composer).trim() !== task.text.trim()) {
      throw new Error('无法写入输入框（页面可能未就绪或输入框被禁用）');
    }
    const hasSend = main ? sendCandidates(composer, beforeBtns, true).length > 0 : hasReadySend(composer);
    if (!hasSend && !composer.isContentEditable) {
      try {
        composer.focus();
        composer.setSelectionRange(0, composer.value.length);
        document.execCommand('insertText', false, task.text);
      } catch (_) {}
      await sleep(250);
      checkTarget();
      if (!composerText(composer).trim()) fillComposer(composer, task.text);
    }

    const previousBubbles = new Set(userBubbles());
    const messageState = () => sendMessageState(
      userBubbles().filter(bubble => !previousBubbles.has(bubble)),
      task.text
    );
    const stillMine = () => composerText(composer).trim() === task.text.trim();
    const newBubble = () => messageState().found;
    const wasGenerating = isGenerating(composer);
    const startedGenerating = () => isGenerating(composer) && !wasGenerating;
    const confirmed = () => onTarget() && (newBubble() || startedGenerating() ||
      (composer.isConnected && !composerText(composer).trim()));

    const res = await attemptSend(composer, task.text, beforeBtns, confirmed, checkSend, main);
    if (res.ok) {
      addLog('发送动作已触发（' + res.how + '），等待消息状态确认', 'info');
      if (!main && (res.el || res.key)) {
        saveSettings({ sendPref: res.el ? btnKey(res.el) : 'enter|' + res.key });
      }
    } else {
      scrollChatToBottom();
      if (!(await waitFor(confirmed, 3000, 300))) {
        throw new Error(
          '未能确认发送成功（试过 ' + res.tried.length + ' 种方式：' + res.tried.slice(-3).join(' / ') +
          '；输入框内容仍在，且未检测到新消息）'
        );
      }
    }
    const settlement = await waitForMessageSettlement(messageState);
    if (settlement.kind === 'failed') {
      return { status: 'uncertain', message: '消息气泡显示未确认送达，未自动重发以避免重复消息' };
    }
    if (settlement.kind === 'missing') {
      return { status: 'uncertain', message: '页面未出现对应消息气泡，无法确认是否送达' };
    }
    if (settlement.kind === 'timeout') {
      return {
        status: 'uncertain',
        message: settlement.sawSending
          ? `消息持续显示仍在发送中超过 ${Math.round(MESSAGE_SETTLE_TIMEOUT_MS / 1000)} 秒，无法确认是否送达`
          : `消息状态超过 ${Math.round(MESSAGE_SETTLE_TIMEOUT_MS / 1000)} 秒仍未确认，未自动重发`,
      };
    }
    if (onTarget() && composer.isConnected && stillMine() && (newBubble() || startedGenerating())) fillComposer(composer, '');
    return {
      status: 'ok',
      confirmation: `消息气泡已结算，等待 ${Math.round(settlement.elapsedMs / 1000)} 秒${settlement.sawSending ? '（曾显示发送中）' : ''}`,
    };
  }

  /* ---------------- 跨标签页协调 ---------------- */

  function readTabs() {
    try { return JSON.parse(localStorage.getItem(TABS_KEY) || '{}') || {}; } catch (_) { return {}; }
  }

  function heartbeat() {
    const tabs = readTabs();
    const t = now();
    for (const k of Object.keys(tabs)) {
      if (!tabs[k] || t - tabs[k].ts > 20000) delete tabs[k];
    }
    tabs[TAB_ID] = { p: location.pathname, ts: t };
    try { localStorage.setItem(TABS_KEY, JSON.stringify(tabs)); } catch (_) {}
  }

  function otherTabMatches(thread) {
    const target = chatPath(thread);
    if (!target) return false;
    const tabs = readTabs();
    const t = now();
    return Object.keys(tabs).some(k =>
      k !== TAB_ID && tabs[k] && t - tabs[k].ts < 20000 &&
      chatPath(tabs[k].p) === target
    );
  }

  function claim(taskId) {
    const key = LOCK_PREFIX + taskId;
    const t = now();
    let prev = null;
    try { prev = JSON.parse(localStorage.getItem(key) || 'null'); } catch (_) {}
    if (prev && t - prev.ts < LOCK_TTL && prev.tab !== TAB_ID) return false;
    try { localStorage.setItem(key, JSON.stringify({ ts: t, tab: TAB_ID })); } catch (_) { return false; }
    return true;
  }

  function lockStatus(taskId) {
    try {
      const lock = JSON.parse(localStorage.getItem(LOCK_PREFIX + taskId) || 'null');
      if (!lock) return '锁记录不可读';
      const age = Math.max(0, now() - Number(lock.ts || 0));
      const tabs = readTabs();
      const owner = tabs[lock.tab];
      const ownerState = owner && now() - owner.ts < 20000
        ? `活动标签页 ${chatLabel(chatPath(owner.p) || '非会话页')}`
        : '持有标签页心跳已过期';
      return `锁年龄 ${Math.round(age / 1000)} 秒，${ownerState}`;
    } catch (_) {
      return '锁状态读取失败';
    }
  }

  async function confirmClaim(taskId) {
    await sleep(180);
    try {
      const cur = JSON.parse(localStorage.getItem(LOCK_PREFIX + taskId) || 'null');
      return !!(cur && cur.tab === TAB_ID);
    } catch (_) { return false; }
  }

  function release(taskId) {
    try {
      const key = LOCK_PREFIX + taskId;
      const cur = JSON.parse(localStorage.getItem(key) || 'null');
      if (!cur || cur.tab === TAB_ID) localStorage.removeItem(key);
    } catch (_) {}
  }

  function resetRuntime() {
    try {
      for (const k of Object.keys(localStorage)) {
        if (k.indexOf(LOCK_PREFIX) === 0) localStorage.removeItem(k);
      }
      localStorage.removeItem(NAV_KEY);
    } catch (_) {}
    busy = false;
    busySince = 0;
    busyTaskId = null;
    tickRunning = false;
    addLog('已复位发送状态并清除发送锁', 'warn');
    renderHint();
    tick();
  }

  /* ---------------- 调度 ---------------- */

  function warnOnce(task, msg, windowMs) {
    const last = warnCache.get(task.id) || 0;
    if (now() - last < (windowMs || 10 * 60 * 1000)) return;
    warnCache.set(task.id, now());
    addLog(msg, 'warn');
  }

  function refreshTitles() {
    const cur = threadOfPath(location.pathname);
    if (!cur) return;
    if (now() - lastTitleScan < 15000) return;
    lastTitleScan = now();
    const title = getThreadTitle();
    if (!title) return;
    const st = readState();
    let changed = false;
    for (const t of st.tasks) {
      if (threadOfPath(t.thread) !== cur) continue;
      if (t.titleManual) continue;
      if (t.title !== title) { t.title = title; changed = true; }
    }
    if (changed) {
      writeState(st);
      renderTasks();
      renderHint();
    }
  }

  function maybeNavigate(task) {
    const target = chatPath(task.thread);
    if (!target) return;
    const label = chatLabel(target);
    const st = readState();
    if (!st.settings.autoNav) {
      warnOnce(task, `到点但当前页面不是 ${label}，未开启自动跳转，暂不发送`);
      return;
    }
    if (otherTabMatches(task.thread)) {
      warnOnce(task, `另一个标签页已在目标会话，跳过跳转`);
      return;
    }
    const t = now();
    const lastNav = Number(localStorage.getItem(NAV_KEY) || 0);
    if (t - lastNav < 90000) {
      warnOnce(task, '刚刚跳转过一次，90 秒内不重复跳转');
      return;
    }
    if (composerHasDraft() || panelHasDraft()) {
      warnOnce(task, '当前页面或面板里有未完成的内容，暂不跳转');
      return;
    }
    try {
      localStorage.setItem(NAV_KEY, String(t));
      sessionStorage.setItem(PENDING_NAV_KEY, JSON.stringify({ id: task.id, thread: target, ts: t }));
    } catch (_) {}
    addLog(`跳转到 ${label} 以发送定时消息`, 'info');
    addDiagnosticEvent('navigation_requested', {
      taskThread: target,
      dueDelayMs: Math.max(0, t - task.nextRun),
    });
    location.href = location.origin + target;
  }

  function resolvePendingNav() {
    let p = null;
    try { p = JSON.parse(sessionStorage.getItem(PENDING_NAV_KEY) || 'null'); } catch (_) {}
    if (!p) return;
    if (now() - p.ts > 10 * 60 * 1000) {
      try { sessionStorage.removeItem(PENDING_NAV_KEY); } catch (_) {}
      return;
    }
    const target = chatPath(p.thread);
    if (!target || chatPath(location.pathname) === target) {
      try { sessionStorage.removeItem(PENDING_NAV_KEY); } catch (_) {}
      return;
    }
    if (now() - p.ts < 25000) return;
    try { sessionStorage.removeItem(PENDING_NAV_KEY); } catch (_) {}
    patchTask(p.id, { nextRun: now() + 30 * 60 * 1000 });
    addLog(`跳转后仍未进入 ${chatLabel(target)}，可能链接无效或无权限；该任务 30 分钟后再试`, 'err');
    addDiagnosticEvent('navigation_not_confirmed', {
      taskThread: target,
      elapsedMs: Math.max(0, now() - p.ts),
    });
    renderTasks();
  }

  function reloadForMissingComposer(task) {
    const state = readState();
    const current = state.tasks.find(item => item.id === task.id);
    const target = chatPath(task.thread);
    if (state.settings.paused) return { reloaded: false, reason: '所有任务已暂停' };
    if (!current?.enabled || current.nextRun !== task.nextRun) {
      return { reloaded: false, reason: '任务已停用或计划已变更' };
    }
    if (!target || chatPath(current.thread) !== target || chatPath(location.pathname) !== target) {
      return { reloaded: false, reason: '当前页面已不是目标会话' };
    }
    if (current.composerReloadFor === task.nextRun) {
      return { reloaded: false, reason: '本次尝试已刷新过，避免重复刷新' };
    }
    if (composerHasDraft() || panelHasDraft()) {
      return { reloaded: false, reason: '检测到输入框或面板草稿，为保护内容跳过刷新' };
    }
    if (isGenerating()) return { reloaded: false, reason: '页面仍在生成，跳过刷新' };

    // Keep the due time so the scheduler can resume the same attempt after reload.
    current.composerReloadFor = task.nextRun;
    writeState(state);
    const saved = readState().tasks.find(item => item.id === task.id);
    if (saved?.composerReloadFor !== task.nextRun) {
      return { reloaded: false, reason: '刷新标记未能保存' };
    }

    addLog(`未找到聊天输入框，正在刷新目标会话；${composerStatus()}`, 'warn');
    addDiagnosticEvent('reload_requested', {
      taskThread: target,
      dueDelayMs: Math.max(0, now() - task.nextRun),
      reason: 'missing-composer',
    });
    location.reload();
    return { reloaded: true, reason: '' };
  }

  async function runTask(task) {
    if (busy) return;
    busy = true;
    busySince = now();
    busyTaskId = task.id;
    let keepAlive = null;
    let result = 'fail';
    let uncertainMessage = '';
    let confirmationDetail = '';
    let err = '';
    try {
      if (!claim(task.id)) {
        warnOnce(task, `跳过：另一个标签页持有发送锁；${lockStatus(task.id)}`, 60000);
        return;
      }
      if (!(await confirmClaim(task.id))) {
        warnOnce(task, '跳过：发送锁被其他标签页抢占', 60000);
        return;
      }
      const state = readState();
      const scheduled = state.tasks.find(item => item.id === task.id);
      if (state.settings.paused || !scheduled?.enabled || scheduled.nextRun !== task.nextRun) return;
      task = scheduled;
      keepAlive = setInterval(() => {
        try {
          const key = LOCK_PREFIX + task.id;
          const cur = JSON.parse(localStorage.getItem(key) || 'null');
          if (cur && cur.tab === TAB_ID) {
            localStorage.setItem(key, JSON.stringify({ ts: now(), tab: TAB_ID }));
          }
        } catch (_) {}
      }, 30000);
      const resumedAfterReload = task.composerReloadFor === task.nextRun;
      addLog(`开始发送 → ${chatLabel(task.thread)}：${task.text.slice(0, 40)}${task.text.length > 40 ? '…' : ''}${resumedAfterReload ? '（刷新后续跑）' : ''}`, 'info');
      addDiagnosticEvent(resumedAfterReload ? 'task_resumed_after_reload' : 'task_started', {
        taskThread: task.thread,
        dueDelayMs: Math.max(0, now() - task.nextRun),
        scheduledAt: new Date(task.nextRun).toISOString(),
      });

      const sendResult = await Promise.race([
        performSend(task),
        sleep(SEND_TIMEOUT).then(() => { throw new Error('发送整体超时（6 分钟）'); }),
      ]);
      if (sendResult.status === 'no-composer') {
        const recovery = reloadForMissingComposer(task);
        if (recovery.reloaded) return;
        addLog(`本次未刷新：${recovery.reason}；${composerStatus()}`, 'warn');
        throw new Error(sendResult.message);
      }
      result = sendResult.status;
      uncertainMessage = sendResult.message || '';
      confirmationDetail = sendResult.confirmation || '';
    } catch (e) {
      err = (e && e.message) || String(e);
    } finally {
      if (keepAlive) clearInterval(keepAlive);
      release(task.id);
      busy = false;
      busySince = 0;
      busyTaskId = null;
    }

    const current = readState().tasks.find(item => item.id === task.id);
    if (!current?.enabled || current.nextRun !== task.nextRun) return;

    const t = now();
    const previousRetry = task.retry === 1 || task.retry === 2 ? task.retry : 0;
    const retry = result !== 'fail' ? 0 : previousRetry + 1;
    const willRetry = retry > 0 && retry < 3;
    let next;
    let enabled = task.enabled;
    if (result !== 'fail') {
      next = task.schedule.type === 'once' ? 0 : computeNext(task, t);
      if (task.schedule.type === 'once') enabled = false;
    } else if (retry >= 3) {
      next = task.schedule.type === 'once' ? 0 : computeNext(task, t);
      if (task.schedule.type === 'once') enabled = false;
      addLog(`连续失败 3 次，改为按计划等待下一次`, 'err');
    } else {
      next = t + RETRY_MS;
    }

    patchTask(task.id, {
      lastRun: t,
      lastResult: result,
      lastError: result === 'uncertain' ? uncertainMessage : err,
      retry: willRetry ? retry : 0,
      composerReloadFor: 0,
      nextRun: next,
      enabled,
    });
    addDiagnosticEvent('task_result', {
      taskThread: task.thread,
      result,
      error: result === 'uncertain' ? uncertainMessage : err,
      confirmation: result === 'ok'
        ? (confirmationDetail || 'page-bubble-without-delivery-error')
        : (uncertainMessage || 'not-confirmed'),
    });

    if (result === 'ok') {
      addLog(`✓ 页面已确认消息，未见送达错误：${chatLabel(task.thread)}`, 'ok');
    } else if (result === 'uncertain') {
      addLog(`? 送达未确认：${uncertainMessage}`, 'warn');
    } else {
      addLog(`✗ 发送失败：${err}`, 'err');
    }
    renderTasks();
  }

  async function tick() {
    if (tickRunning) return;
    tickRunning = true;
    try { await tickBody(); } finally { tickRunning = false; }
  }

  async function tickBody() {
    if (busy) {
      if (now() - busySince > SEND_TIMEOUT + 60000) {
        addLog('发送流程长时间未结束，已自动复位', 'warn');
        if (busyTaskId) release(busyTaskId);
        busy = false;
        busySince = 0;
        busyTaskId = null;
      } else {
        warnOnce({ id: '__busy' }, '上一次发送尚未结束，本次检查跳过');
        return;
      }
    }
    heartbeat();
    refreshTitles();
    const st = readState();
    if (st.settings.paused) {
      if (st.tasks.some(t => t.enabled && t.nextRun && now() >= t.nextRun)) {
        warnOnce({ id: '__paused' }, '有任务已到点，但「暂停所有任务」勾选着，未发送');
      }
      renderHint();
      return;
    }

    const current = chatPath(location.pathname);
    for (const task of st.tasks) {
      if (!task.enabled) continue;
      if (!task.nextRun) {
        const nextRun = computeNext(task, now());
        if (nextRun) patchTask(task.id, { nextRun });
        else if (task.schedule?.type === 'cron') {
          patchTask(task.id, { enabled: false, lastError: 'Cron 表达式无效或没有匹配日期' });
          renderTasks();
        }
        continue;
      }
    }

    for (const task of st.tasks) {
      if (!task.enabled || !task.nextRun || now() < task.nextRun) continue;
      if (!current || chatPath(task.thread) !== current) continue;
      await runTask(task);
      renderHint();
      return;
    }

    for (const task of st.tasks) {
      if (!task.enabled || !task.nextRun || now() < task.nextRun || !chatPath(task.thread)) continue;
      maybeNavigate(task);
      renderHint();
      return;
    }

    renderHint();
  }

  function diagnosticHeartbeat() {
    const wallNow = Date.now();
    const monoNow = performance.now();
    const wallGap = diagHeartbeatAt ? Math.max(0, wallNow - diagHeartbeatAt) : 0;
    const monoGap = diagHeartbeatMono ? Math.max(0, monoNow - diagHeartbeatMono) : 0;
    const delayed = diagHeartbeatAt > 0 && wallGap >= DIAG_GAP_MS;
    const shouldPersist = !diagHeartbeatSavedAt || wallNow - diagHeartbeatSavedAt >= DIAG_WRITE_MS;
    diagHeartbeatAt = wallNow;
    diagHeartbeatMono = monoNow;
    if (delayed) {
      diagHeartbeatSavedAt = wallNow;
      addDiagnosticEvent('timer_resume_after_gap', {
        wallGapMs: wallGap,
        monoGapMs: Math.round(monoGap),
      });
    } else if (shouldPersist) {
      diagHeartbeatSavedAt = wallNow;
      addDiagnosticEvent('periodic_heartbeat', {
        wallGapMs: wallGap,
        monoGapMs: Math.round(monoGap),
      });
    }
  }

  function setupUnattendedDiagnostics() {
    const initial = new Date();
    diagVisibilityChangedAt = initial.getTime();
    diagFocusChangedAt = diagBool(() => document.hasFocus()) ? initial.getTime() : 0;
    diagHeartbeatAt = initial.getTime();
    diagHeartbeatMono = performance.now();
    diagHeartbeatSavedAt = initial.getTime();
    addDiagnosticEvent('script_start', {
      scriptVersion: VERSION,
      documentTimeline: Number.isFinite(document.timeline?.currentTime)
        ? Math.round(document.timeline.currentTime)
        : null,
    });

    document.addEventListener('visibilitychange', () => {
      diagVisibilityChangedAt = Date.now();
      addDiagnosticEvent('visibility_change', { visibilityState: document.visibilityState });
    });
    window.addEventListener('focus', () => {
      diagFocusChangedAt = Date.now();
      addDiagnosticEvent('window_focus');
    });
    window.addEventListener('blur', () => {
      diagFocusChangedAt = Date.now();
      addDiagnosticEvent('window_blur');
    });
    window.addEventListener('online', () => addDiagnosticEvent('browser_online'));
    window.addEventListener('offline', () => addDiagnosticEvent('browser_offline'));
    window.addEventListener('pageshow', event => addDiagnosticEvent('page_show', { persisted: !!event.persisted }));
    window.addEventListener('pagehide', event => addDiagnosticEvent('page_hide', { persisted: !!event.persisted }));
    document.addEventListener('freeze', () => addDiagnosticEvent('page_freeze'));
    document.addEventListener('resume', () => addDiagnosticEvent('page_resume'));

    const noteTrustedInput = event => {
      if (!event.isTrusted) return;
      const inputAt = Date.now();
      const previous = diagLastTrustedInputAt;
      diagLastTrustedInputAt = inputAt;
      if (!previous || inputAt - previous >= 10 * 60 * 1000) {
        addDiagnosticEvent('trusted_input_resumed', {
          inputType: event.type,
          previousInputAgeMs: previous ? inputAt - previous : null,
        });
      }
    };
    for (const inputType of ['pointerdown', 'pointermove', 'keydown', 'touchstart', 'wheel']) {
      document.addEventListener(inputType, noteTrustedInput, { capture: true, passive: true });
    }
    setInterval(diagnosticHeartbeat, DIAG_HEARTBEAT_MS);
  }

  /* ---------------- 面板 ---------------- */

  const CSS = `
    #m2a-sched-ball{position:fixed;bottom:24px;left:24px;z-index:999995;width:44px;height:44px;border-radius:50%;
      background:linear-gradient(135deg,#7c3aed,#2563eb);color:#fff;display:flex;align-items:center;justify-content:center;
      cursor:grab;touch-action:none;box-shadow:0 8px 24px rgba(37,99,235,.45);font-size:20px;user-select:none;
      transition:transform .2s,box-shadow .2s}
    #m2a-sched-ball:hover{transform:scale(1.08)}
    #m2a-sched-ball.dragging{cursor:grabbing;transition:none;transform:none;box-shadow:0 12px 32px rgba(37,99,235,.6)}
    #m2a-sched-panel{position:fixed;top:20px;right:20px;z-index:999996;width:400px;max-width:calc(100vw - 40px);box-sizing:border-box;
      max-height:calc(100vh - 40px);overflow:auto;background:linear-gradient(180deg,rgba(15,23,42,.97),rgba(8,13,26,.98));
      color:#f8fafc;border-radius:16px;padding:16px 18px;font-family:-apple-system,BlinkMacSystemFont,'Segoe UI',Roboto,sans-serif;
      font-size:13px;line-height:1.45;box-shadow:0 20px 50px rgba(0,0,0,.6),0 0 0 1px rgba(96,165,250,.25);backdrop-filter:blur(16px)}
    #m2a-sched-panel .m2a-head{display:flex;align-items:center;justify-content:space-between;margin-bottom:12px;
      padding-bottom:10px;border-bottom:1px solid #1e293b}
    #m2a-sched-panel .m2a-title{font-size:15px;font-weight:700;color:#f1f5f9;letter-spacing:.3px;display:flex;align-items:center;gap:8px}
    #m2a-sched-panel .m2a-dot{width:9px;height:9px;border-radius:50%;background:#38bdf8;box-shadow:0 0 10px #38bdf8}
    #m2a-sched-panel .m2a-ver{font-size:11px;background:#1e293b;color:#94a3b8;padding:1px 6px;border-radius:6px}
    #m2a-sched-panel .m2a-x{background:transparent;border:none;color:#64748b;font-size:18px;cursor:pointer;padding:0 4px;line-height:1}
    #m2a-sched-panel label{display:block;font-size:11px;color:#94a3b8;margin:0 0 5px;font-weight:500}
    #m2a-sched-panel input[type=text],#m2a-sched-panel input[type=number],#m2a-sched-panel input[type=time],
    #m2a-sched-panel input[type=date],#m2a-sched-panel textarea,#m2a-sched-panel select{
      width:100%;box-sizing:border-box;padding:8px 10px;background:#0b1120;border:1px solid #334155;border-radius:8px;
      color:#f1f5f9;font-size:12px;outline:none;font-family:inherit}
    #m2a-sched-panel textarea{resize:vertical;min-height:70px;line-height:1.5}
    #m2a-sched-panel .m2a-row{display:flex;gap:8px;align-items:center;margin-bottom:10px}
    #m2a-sched-panel .m2a-row>*{margin-bottom:0}
    #m2a-sched-panel .m2a-grow{flex:1;min-width:0}
    #m2a-field-once{flex-wrap:wrap;align-items:flex-start}
    #m2a-field-once>div{flex:1 1 148px;min-width:0}
    #m2a-once-date{color-scheme:dark}
    #m2a-sched-panel button.m2a-btn{border:none;border-radius:9px;padding:9px 12px;font-size:12px;font-weight:600;cursor:pointer;
      background:linear-gradient(135deg,#0284c7,#2563eb);color:#fff;transition:opacity .2s}
    #m2a-sched-panel button.m2a-btn:hover{opacity:.9}
    #m2a-sched-panel button.m2a-ghost{background:#0f172a;border:1px solid #334155;color:#cbd5e1;border-radius:9px;
      padding:8px 10px;font-size:12px;cursor:pointer;white-space:nowrap}
    #m2a-sched-panel .m2a-section{font-size:11px;color:#64748b;text-transform:uppercase;letter-spacing:.6px;margin:14px 0 8px;
      padding-top:12px;border-top:1px solid #1e293b}
    #m2a-sched-panel .m2a-task{background:#0f172a;border:1px solid #1e293b;border-radius:10px;padding:9px 10px;margin-bottom:8px}
    #m2a-sched-panel .m2a-task.off{opacity:.55}
    #m2a-sched-panel .m2a-task-top{display:flex;align-items:center;gap:6px;margin-bottom:4px}
    #m2a-sched-panel .m2a-name{flex:1;min-width:0;font-size:12px;font-weight:600;color:#f1f5f9;
      overflow:hidden;text-overflow:ellipsis;white-space:nowrap;cursor:pointer}
    #m2a-sched-panel .m2a-name:hover{color:#7dd3fc}
    #m2a-sched-panel .m2a-id{font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:10.5px;color:#7dd3fc;
      overflow:hidden;text-overflow:ellipsis;white-space:nowrap;margin:1px 0 3px}
    #m2a-sched-panel .m2a-meta{font-size:11px;color:#94a3b8;display:flex;gap:8px;flex-wrap:wrap}
    #m2a-sched-panel .m2a-text{font-size:12px;color:#e2e8f0;margin:2px 0 6px;word-break:break-word;
      display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;overflow:hidden}
    #m2a-sched-panel .m2a-acts{display:flex;gap:6px;margin-top:6px}
    #m2a-sched-panel .m2a-acts button{background:#111c33;border:1px solid #334155;color:#cbd5e1;border-radius:7px;
      padding:4px 8px;font-size:11px;cursor:pointer}
    #m2a-sched-panel .m2a-acts button.danger{color:#fca5a5;border-color:#7f1d1d}
    #m2a-sched-panel .m2a-hint{font-size:11px;color:#94a3b8;background:#0b1120;border:1px solid #1e293b;border-radius:9px;
      padding:8px 10px;margin-bottom:10px}
    #m2a-sched-panel .m2a-hint b{color:#fbbf24;font-weight:600}
    #m2a-sched-panel .m2a-log{margin-top:8px;max-height:150px;overflow:auto;font-size:11px;font-family:ui-monospace,Menlo,monospace}
    #m2a-sched-panel .m2a-log div{padding:2px 0;color:#94a3b8;border-bottom:1px dashed #16233b;word-break:break-all}
    #m2a-sched-panel .m2a-log .ok{color:#4ade80}
    #m2a-sched-panel .m2a-log .err{color:#f87171}
    #m2a-sched-panel .m2a-log .warn{color:#fbbf24}
    #m2a-sched-panel .m2a-empty{color:#64748b;font-size:12px;padding:8px 0}
    #m2a-sched-panel .m2a-check{display:flex;align-items:center;gap:7px;font-size:12px;color:#cbd5e1;margin-top:8px}
    #m2a-sched-panel .m2a-check input{margin:0}
  `;

  function injectCss() {
    if (document.getElementById('m2a-sched-css')) return;
    const style = document.createElement('style');
    style.id = 'm2a-sched-css';
    style.textContent = CSS;
    document.head.appendChild(style);
  }

  function applyBallPos(ball, left, top) {
    ball.style.left = Math.round(left) + 'px';
    ball.style.top = Math.round(top) + 'px';
    ball.style.right = 'auto';
    ball.style.bottom = 'auto';
  }

  function clampBall(left, top) {
    const w = 44;
    const maxLeft = Math.max(6, window.innerWidth - w - 6);
    const maxTop = Math.max(6, window.innerHeight - w - 6);
    return {
      left: Math.min(Math.max(6, Math.round(left)), maxLeft),
      top: Math.min(Math.max(6, Math.round(top)), maxTop),
    };
  }

  function mountBall() {
    if (document.getElementById('m2a-sched-ball')) return;
    const ball = document.createElement('div');
    ball.id = 'm2a-sched-ball';
    ball.title = 'Muse 定时发信（可拖动位置；单击打开面板）';
    ball.textContent = '⏰';
    document.body.appendChild(ball);

    const pos = readState().settings.ballPos;
    if (pos && Number.isFinite(pos.left) && Number.isFinite(pos.top)) {
      const p = clampBall(pos.left, pos.top);
      applyBallPos(ball, p.left, p.top);
    }

    let drag = null;
    ball.addEventListener('pointerdown', ev => {
      if (ev.button !== 0) return;
      const r = ball.getBoundingClientRect();
      drag = {
        id: ev.pointerId,
        ox: ev.clientX - r.left,
        oy: ev.clientY - r.top,
        sx: ev.clientX,
        sy: ev.clientY,
        left: r.left,
        top: r.top,
        moved: false,
      };
      try { ball.setPointerCapture(ev.pointerId); } catch (_) {}
      ball.classList.add('dragging');
      ev.preventDefault();
    });
    ball.addEventListener('pointermove', ev => {
      if (!drag || ev.pointerId !== drag.id) return;
      if (!drag.moved && Math.abs(ev.clientX - drag.sx) + Math.abs(ev.clientY - drag.sy) < 5) return;
      drag.moved = true;
      const p = clampBall(ev.clientX - drag.ox, ev.clientY - drag.oy);
      drag.left = p.left;
      drag.top = p.top;
      applyBallPos(ball, p.left, p.top);
    });
    const finish = ev => {
      if (!drag || (ev && ev.pointerId !== drag.id)) return;
      const d = drag;
      drag = null;
      ball.classList.remove('dragging');
      try { ball.releasePointerCapture(d.id); } catch (_) {}
      if (d.moved) {
        const p = clampBall(d.left, d.top);
        applyBallPos(ball, p.left, p.top);
        saveSettings({ ballPos: p });
      } else {
        togglePanel();
      }
    };
    ball.addEventListener('pointerup', finish);
    ball.addEventListener('pointercancel', finish);

    window.addEventListener('resize', () => {
      if (!readState().settings.ballPos) return;
      const r = ball.getBoundingClientRect();
      const p = clampBall(r.left, r.top);
      applyBallPos(ball, p.left, p.top);
      saveSettings({ ballPos: p });
    });
  }

  function togglePanel() {
    if (panelEl) { panelEl.remove(); panelEl = null; return; }
    showPanel();
  }

  function showPanel() {
    if (panelEl) panelEl.remove();
    injectCss();

    let editId = null;
    const timeOptions = count => Array.from({ length: count }, (_, i) => `<option>${pad(i)}</option>`).join('');
    const st = readState();
    const panel = document.createElement('div');
    panel.id = 'm2a-sched-panel';
    panel.innerHTML = `
      <div class="m2a-head">
        <div class="m2a-title"><span class="m2a-dot"></span>定时发信
          <span class="m2a-ver">v${VERSION}</span></div>
        <button class="m2a-x" id="m2a-close" title="关闭">✕</button>
      </div>

      <div class="m2a-hint">
        到点后由<b>本浏览器</b>在目标会话里直接填入并发送。请保持 muse.ai 标签页打开（可固定）；
        标签页被切到后台时，定时精度可能被浏览器限制到约 1 分钟。
        会话<b>标题</b>会在你打开该会话时自动抓取并显示；点标题可手动改名。
      </div>
      <div style="margin:-2px 0 10px">
        <span id="m2a-diag" role="button"
              style="color:#7dd3fc;font-size:11px;cursor:pointer;user-select:none">标题不对？点此复制诊断信息</span>
      </div>

      <label for="m2a-target">发送目标</label>
      <div class="m2a-row">
        <select id="m2a-target" aria-label="发送目标">
          <option value="side">指定旁聊</option>
          <option value="main">主聊天</option>
        </select>
        <button class="m2a-ghost" id="m2a-use-current">用当前</button>
      </div>
      <div class="m2a-row" id="m2a-field-thread">
        <input type="text" id="m2a-thread" aria-label="旁聊链接或会话 ID" placeholder="旁聊链接或会话 ID">
      </div>

      <label>消息内容</label>
      <textarea id="m2a-text" placeholder="定时发送的文本…"></textarea>

      <label style="margin-top:10px">发送计划</label>
      <div class="m2a-row">
        <select id="m2a-type" style="width:110px">
          <option value="interval">每隔</option>
          <option value="daily">每天</option>
          <option value="once">一次性</option>
          <option value="cron">Cron</option>
        </select>
        <span id="m2a-field-interval" class="m2a-row m2a-grow" style="margin:0">
          <input type="number" id="m2a-minutes" min="1" step="1" value="30" style="width:80px">
          <span style="color:#94a3b8;font-size:12px">分钟</span>
        </span>
        <input type="time" id="m2a-time" value="09:00" style="width:120px;display:none">
      </div>
      <div class="m2a-row" id="m2a-field-once" style="display:none">
        <div>
          <label for="m2a-once-date">发送日期</label>
          <input type="date" id="m2a-once-date">
        </div>
        <div role="group" aria-labelledby="m2a-once-time-label">
          <label id="m2a-once-time-label">发送时间（24 小时制）</label>
          <div class="m2a-row" style="margin:0">
            <select id="m2a-once-hour" class="m2a-grow" aria-label="小时">
              <option value="" disabled selected>小时</option>${timeOptions(24)}
            </select>
            <span aria-hidden="true">:</span>
            <select id="m2a-once-minute" class="m2a-grow" aria-label="分钟">
              <option value="" disabled selected>分钟</option>${timeOptions(60)}
            </select>
          </div>
        </div>
      </div>
      <div id="m2a-field-cron" style="display:none;margin-bottom:10px">
        <label for="m2a-cron">Cron（分 时 日 月 星期，本地时间）</label>
        <input type="text" id="m2a-cron" placeholder="0 9 * * 1-5" spellcheck="false" autocapitalize="off">
      </div>

      <div class="m2a-row">
        <button class="m2a-btn m2a-grow" id="m2a-save">添加定时任务</button>
        <button class="m2a-ghost" id="m2a-cancel" style="display:none">取消编辑</button>
      </div>

      <label class="m2a-check"><input type="checkbox" id="m2a-autonav"> 到点自动跳转到目标会话（否则需手动保持该会话打开）</label>
      <label class="m2a-check"><input type="checkbox" id="m2a-paused"> 暂停所有任务</label>

      <div class="m2a-section">任务列表 <span id="m2a-count"></span></div>
      <div id="m2a-tasks"></div>

      <div class="m2a-section" style="display:flex;justify-content:space-between;align-items:center">
        <span>运行日志</span>
        <span>
          <button class="m2a-ghost" id="m2a-reset" style="padding:3px 8px;font-size:11px" title="清除发送锁、复位卡住的发送">复位</button>
          <button class="m2a-ghost" id="m2a-clear-log" style="padding:3px 8px;font-size:11px">清空</button>
        </span>
      </div>
      <div class="m2a-log" id="m2a-log"></div>
      <div class="m2a-section" style="display:flex;justify-content:space-between;align-items:center">
        <span>无人值守诊断 <span id="m2a-diag-count"></span></span>
        <span>
          <button class="m2a-ghost" id="m2a-diag-copy" style="padding:3px 8px;font-size:11px">复制诊断</button>
          <button class="m2a-ghost" id="m2a-diag-clear" style="padding:3px 8px;font-size:11px">清空</button>
        </span>
      </div>
      <div class="m2a-hint" style="margin-bottom:0">
        记录可见性、焦点、刷新、定时器延迟、可信输入和任务结果，不含消息正文或按键内容。
        保存在本机 Tampermonkey 脚本存储；最多 300 条，超限自动丢弃最早记录。
      </div>
      <div class="m2a-log" id="m2a-unattended-log" style="max-height:120px"></div>
      <div id="m2a-hint" style="font-size:11px;color:#64748b;margin-top:10px"></div>
    `;
    document.body.appendChild(panel);
    panelEl = panel;

    panel.querySelector('#m2a-close').onclick = togglePanel;

    panel.querySelector('#m2a-diag').onclick = ev => {
      ev.preventDefault();
      const text = titleDiagnostics();
      console.log('[muse-sched] 标题诊断\n' + text);
      copyText(text).then(ok => {
        toast(ok ? '诊断信息已复制，可直接发给作者' : '复制失败，请从控制台复制', ok ? 'ok' : 'warn');
      });
    };

    const targetIn = panel.querySelector('#m2a-target');
    const threadIn = panel.querySelector('#m2a-thread');
    const textIn = panel.querySelector('#m2a-text');
    const typeIn = panel.querySelector('#m2a-type');
    const minIn = panel.querySelector('#m2a-minutes');
    const timeIn = panel.querySelector('#m2a-time');
    const onceFields = panel.querySelector('#m2a-field-once');
    const dateIn = panel.querySelector('#m2a-once-date');
    const hourIn = panel.querySelector('#m2a-once-hour');
    const minuteIn = panel.querySelector('#m2a-once-minute');
    const cronIn = panel.querySelector('#m2a-cron');
    const saveBtn = panel.querySelector('#m2a-save');
    const cancelBtn = panel.querySelector('#m2a-cancel');
    const autoIn = panel.querySelector('#m2a-autonav');
    const pausedIn = panel.querySelector('#m2a-paused');

    autoIn.checked = !!st.settings.autoNav;
    pausedIn.checked = !!st.settings.paused;
    autoIn.onchange = () => saveSettings({ autoNav: autoIn.checked });
    pausedIn.onchange = () => { saveSettings({ paused: pausedIn.checked }); renderHint(); };

    function syncFields() {
      const type = typeIn.value;
      panel.querySelector('#m2a-field-thread').style.display = targetIn.value === 'side' ? 'flex' : 'none';
      panel.querySelector('#m2a-field-interval').style.display = type === 'interval' ? 'flex' : 'none';
      timeIn.style.display = type === 'daily' ? 'block' : 'none';
      onceFields.style.display = type === 'once' ? 'flex' : 'none';
      panel.querySelector('#m2a-field-cron').style.display = type === 'cron' ? 'block' : 'none';
    }
    typeIn.onchange = targetIn.onchange = syncFields;
    syncFields();

    panel.querySelector('#m2a-use-current').onclick = () => {
      const path = chatPath(location.pathname);
      if (!path) return toast('当前页面不是会话页面', 'err');
      targetIn.value = path === MAIN_CHAT ? 'main' : 'side';
      threadIn.value = path === MAIN_CHAT ? '' : location.origin + path;
      syncFields();
    };

    function resetForm() {
      editId = null;
      targetIn.value = 'side';
      threadIn.value = '';
      textIn.value = '';
      typeIn.value = 'interval';
      minIn.value = '30';
      timeIn.value = '09:00';
      dateIn.value = '';
      hourIn.value = '';
      minuteIn.value = '';
      cronIn.value = '';
      syncFields();
      saveBtn.textContent = '添加定时任务';
      cancelBtn.style.display = 'none';
      panel.querySelectorAll('.m2a-task').forEach(el => el.classList.remove('editing'));
    }

    cancelBtn.onclick = resetForm;

    saveBtn.onclick = () => {
      const thread = targetIn.value === 'main' ? MAIN_CHAT : normThread(threadIn.value);
      const text = textIn.value.trim();
      if (!thread) return toast('请填写有效的会话链接或 ID', 'err');
      if (!text) return toast('请填写消息内容', 'err');

      const type = typeIn.value;
      const schedule = { type };
      if (type === 'interval') {
        const m = Math.max(1, parseInt(minIn.value, 10) || 30);
        schedule.minutes = m;
      } else if (type === 'daily') {
        schedule.time = timeIn.value || '09:00';
      } else if (type === 'cron') {
        schedule.expr = cronIn.value.trim().split(/\s+/).join(' ');
        if (!parseCron(schedule.expr)) return toast('Cron 格式无效，请填写五个字段，例如 0 9 * * 1-5', 'err');
      } else {
        if (!dateIn.value || !hourIn.value || !minuteIn.value) return toast('请选择发送日期、小时和分钟', 'err');
        const local = `${dateIn.value}T${hourIn.value}:${minuteIn.value}`;
        const at = new Date(local);
        schedule.at = at.getTime();
        if (!Number.isFinite(schedule.at) || localDateTime(at) !== local) return toast('发送日期或时间无效', 'err');
        if (schedule.at <= now()) return toast('发送时间已经过去了', 'err');
      }
      const nextRun = computeNext({ schedule }, now());
      if (!nextRun) return toast('Cron 表达式没有匹配的日期', 'err');

      const st2 = readState();
      const onCurrent = chatPath(location.pathname) === thread;
      const title = thread === MAIN_CHAT ? '主聊天' : onCurrent ? getThreadTitle() : '';
      if (editId) {
        const t = st2.tasks.find(x => x.id === editId);
        if (!t) { resetForm(); return; }
        const sameThread = chatPath(t.thread) === thread;
        const keepManual = sameThread && !!t.titleManual;
        Object.assign(t, {
          thread, text, schedule,
          title: keepManual ? t.title : (title || (sameThread ? t.title : '')),
          titleManual: keepManual,
          nextRun, retry: 0,
        });
        writeState(st2);
        addLog(`已更新任务 ${chatLabel(thread)}`, 'info');
      } else {
        st2.tasks.push({
          id: 't_' + Date.now().toString(36) + Math.random().toString(36).slice(2, 6),
          thread,
          title,
          text,
          schedule,
          enabled: true,
          retry: 0,
          nextRun,
          createdAt: now(),
        });
        writeState(st2);
        addLog(`已添加任务 → ${chatLabel(thread)}（${describe({ schedule })}）`, 'info');
      }
      resetForm();
      renderTasks();
      renderHint();
      toast('✓ 已保存', 'ok');
    };

    panel.querySelector('#m2a-clear-log').onclick = () => {
      const s = readState();
      s.logs = [];
      writeState(s);
      renderLog();
    };

    panel.querySelector('#m2a-reset').onclick = resetRuntime;
    panel.querySelector('#m2a-diag-copy').onclick = copyUnattendedDiagnostics;
    panel.querySelector('#m2a-diag-clear').onclick = () => {
      writeDiagnosticStore({ schema: 1, dropped: 0, events: [] });
      renderUnattendedLog();
      toast('已清空无人值守诊断', 'ok');
    };

    panel.querySelector('#m2a-tasks').addEventListener('click', ev => {
      const btn = ev.target.closest('[data-act]');
      if (!btn) return;
      const id = btn.getAttribute('data-id');
      const act = btn.getAttribute('data-act');
      const st3 = readState();
      const task = st3.tasks.find(x => x.id === id);
      if (!task) return;

      if (act === 'rename') {
        const v = prompt('修改会话标题（留空则恢复自动抓取）', task.title || '');
        if (v === null) return;
        const trimmed = v.trim();
        patchTask(id, { title: trimmed, titleManual: !!trimmed });
        renderTasks();
        if (trimmed) toast('标题已修改', 'ok');
        else { lastTitleScan = 0; tick(); }
      } else if (act === 'toggle') {
        const enabled = !task.enabled;
        const t = now();
        const nextRun = enabled ? computeNext(task, t) : task.nextRun;
        if (enabled && task.schedule.type === 'cron' && !nextRun) {
          btn.checked = false;
          return toast('Cron 表达式无效或没有匹配日期，请编辑任务', 'warn');
        }
        if (enabled && task.schedule.type === 'once' && nextRun <= t) {
          btn.checked = false;
          return toast('发送时间已经过去了，请编辑任务并选择新的时间', 'warn');
        }
        patchTask(id, { enabled, retry: 0, nextRun });
        renderTasks(); renderHint();
      } else if (act === 'run') {
        if (busy) { toast('上一次发送还没结束，请稍候再试', 'warn'); return; }
        if (st3.settings.paused) return toast('当前已暂停所有任务，请先取消「暂停」', 'warn');
        patchTask(id, { enabled: true, nextRun: now(), retry: 0 });
        addLog(`已加入立即发送队列：${chatLabel(task.thread)}`, 'info');
        renderTasks();
        tick();
      } else if (act === 'edit') {
        editId = id;
        targetIn.value = task.thread === MAIN_CHAT ? 'main' : 'side';
        threadIn.value = task.thread === MAIN_CHAT ? '' : location.origin + task.thread;
        textIn.value = task.text;
        typeIn.value = task.schedule.type || 'interval';
        minIn.value = task.schedule.minutes || '30';
        timeIn.value = task.schedule.time || '09:00';
        cronIn.value = task.schedule.expr || '';
        const at = new Date(Number(task.schedule.at));
        const [date = '', hour = '', minute = ''] = Number.isFinite(at.getTime()) ? localDateTime(at).split(/[T:]/) : [];
        dateIn.value = date;
        hourIn.value = hour;
        minuteIn.value = minute;
        syncFields();
        saveBtn.textContent = '保存修改';
        cancelBtn.style.display = 'block';
        panel.scrollTop = 0;
      } else if (act === 'del') {
        if (!confirm('删除这个定时任务？')) return;
        const s = readState();
        s.tasks = s.tasks.filter(x => x.id !== id);
        writeState(s);
        if (editId === id) resetForm();
        addLog('已删除任务', 'info');
        renderTasks(); renderHint();
      }
    });

    renderTasks();
    renderLog();
    renderUnattendedLog();
    renderHint();
  }

  function toast(msg, type) {
    const el = document.createElement('div');
    el.textContent = msg;
    const bg = type === 'ok' ? '#059669' : type === 'err' ? '#dc2626' : '#2563eb';
    el.style.cssText = `position:fixed;bottom:84px;left:50%;transform:translateX(-50%);z-index:9999999;padding:10px 18px;
      background:${bg};color:#fff;border-radius:10px;font-size:13px;font-weight:500;font-family:-apple-system,BlinkMacSystemFont,sans-serif;
      box-shadow:0 12px 30px rgba(0,0,0,.5);max-width:420px;text-align:center;line-height:1.5;pointer-events:none;`;
    document.body.appendChild(el);
    setTimeout(() => { el.style.opacity = '0'; setTimeout(() => el.remove(), 300); }, 2600);
  }

  async function copyText(text) {
    try {
      if (typeof GM_setClipboard === 'function') { GM_setClipboard(text); return true; }
    } catch (_) {}
    try {
      if (navigator.clipboard) { await navigator.clipboard.writeText(text); return true; }
    } catch (_) {}
    try {
      const ta = document.createElement('textarea');
      ta.value = text;
      ta.style.cssText = 'position:fixed;left:-9999px;top:0';
      document.body.appendChild(ta);
      ta.select();
      const ok = document.execCommand('copy');
      ta.remove();
      return ok;
    } catch (_) { return false; }
  }

  function renderTasks() {
    if (!panelEl) return;
    const box = panelEl.querySelector('#m2a-tasks');
    const count = panelEl.querySelector('#m2a-count');
    if (!box) return;
    const st = readState();
    count.textContent = st.tasks.length ? `(${st.tasks.length})` : '';

    if (!st.tasks.length) {
      box.innerHTML = '<div class="m2a-empty">还没有任务。填写会话链接和消息后点「添加定时任务」。</div>';
      return;
    }

    box.innerHTML = st.tasks.map(t => {
      const on = !!t.enabled;
      const stateTxt = t.lastResult === 'ok' ? '页面确认' : t.lastResult === 'uncertain' ? '送达未确认' : t.lastResult === 'fail' ? '上次失败' : '未运行';
      const resultColor = t.lastResult === 'ok' ? '#4ade80' : t.lastResult === 'uncertain' ? '#fbbf24' : t.lastResult === 'fail' ? '#f87171' : '#94a3b8';
      return `<div class="m2a-task${on ? '' : ' off'}">
        <div class="m2a-task-top">
          <input type="checkbox" ${on ? 'checked' : ''} data-act="toggle" data-id="${esc(t.id)}" title="启用/暂停">
          <span class="m2a-name" data-act="rename" data-id="${esc(t.id)}"
                title="点击修改标题">${esc(t.title || '（未获取标题）')}</span>
        </div>
        <div class="m2a-id" title="${esc('https://muse.ai' + t.thread)}">${esc(t.thread === MAIN_CHAT ? '主聊天' : t.thread.replace('/thread/', ''))}</div>
        <div class="m2a-text">${esc(t.text)}</div>
        <div class="m2a-meta">
          <span>${esc(describe(t))}</span>
          <span>下次 ${esc(on ? fmt(t.nextRun) : '—')}</span>
          <span style="color:${resultColor}">${stateTxt}</span>
          ${t.retry ? `<span style="color:#fbbf24">重试 ${t.retry}/3</span>` : ''}
          ${t.lastError ? `<span style="color:#f87171" title="${esc(t.lastError)}">${esc(String(t.lastError).slice(0, 22))}</span>` : ''}
        </div>
        <div class="m2a-acts">
          <button data-act="run" data-id="${esc(t.id)}">立即发送</button>
          <button data-act="edit" data-id="${esc(t.id)}">编辑</button>
          <button class="danger" data-act="del" data-id="${esc(t.id)}">删除</button>
        </div>
      </div>`;
    }).join('');
  }

  function renderLog() {
    if (!panelEl) return;
    const box = panelEl.querySelector('#m2a-log');
    if (!box) return;
    const logs = readState().logs;
    if (!logs.length) {
      box.innerHTML = '<div class="m2a-empty">暂无日志</div>';
      return;
    }
    box.innerHTML = logs.map(l => {
      return `<div class="${esc(l.type)}">${fmtLogTime(l.ts)} ${esc(l.msg)}</div>`;
    }).join('');
  }

  function renderUnattendedLog() {
    if (!panelEl) return;
    const box = panelEl.querySelector('#m2a-unattended-log');
    const count = panelEl.querySelector('#m2a-diag-count');
    const store = readDiagnosticStore();
    if (count) count.textContent = `(${store.events.length}/${MAX_DIAG_EVENTS})`;
    if (!box) return;
    if (!store.events.length) {
      box.innerHTML = '<div class="m2a-empty">暂无诊断事件</div>';
      return;
    }
    const names = {
      script_start: '脚本启动',
      visibility_change: '可见性变化',
      window_focus: '页面获得焦点',
      window_blur: '页面失去焦点',
      browser_online: '浏览器报告联网',
      browser_offline: '浏览器报告断网',
      page_show: '页面显示',
      page_hide: '页面隐藏/卸载',
      page_freeze: '页面冻结',
      page_resume: '页面恢复',
      trusted_input_resumed: '出现可信用户输入',
      periodic_heartbeat: '定时器心跳',
      timer_resume_after_gap: '定时器长时间停顿后恢复',
      navigation_requested: '请求跳转会话',
      reload_requested: '请求刷新页面',
      task_started: '任务实际开始',
      task_resumed_after_reload: '刷新后继续任务',
      task_result: '任务结果',
    };
    box.innerHTML = store.events.slice(0, 24).map(event => {
      const parts = [
        event.localTime || new Date(event.at).toLocaleString(),
        names[event.type] || event.type,
        `可见=${event.visibilityState === 'visible' ? '是' : '否'}`,
        `焦点=${event.hasFocus ? '是' : '否'}`,
        `联网=${event.online ? '是' : '否'}`,
      ];
      if (Number.isFinite(event.wallGapMs) && event.wallGapMs > 0) {
        parts.push(`定时器间隔=${Math.round(event.wallGapMs / 1000)}秒`);
      }
      if (Number.isFinite(event.dueDelayMs)) {
        parts.push(`晚于计划=${Math.round(event.dueDelayMs / 1000)}秒`);
      }
      if (event.result) parts.push(`结果=${event.result}`);
      return `<div>${esc(parts.join(' · '))}</div>`;
    }).join('');
  }

  function renderHint() {
    if (!panelEl) return;
    const el = panelEl.querySelector('#m2a-hint');
    if (!el) return;
    const st = readState();
    const path = chatPath(location.pathname);
    const parts = [];
    parts.push(path ? `当前会话：${chatLabel(path).replace('/thread/', '')}` : '当前页面不是会话页');
    if (st.settings.paused) parts.push('<span style="color:#fbbf24">已暂停</span>');
    else parts.push('调度运行中');
    el.innerHTML = parts.join(' · ');
  }

  function sendDiagnostics() {
    const lines = [];
    const vis = el => isPageControl(el);
    lines.push('URL: ' + location.href);
    lines.push('聊天目标: ' + (chatLabel(chatPath(location.pathname)) || '无'));
    lines.push('页面状态: ' + composerStatus());
    lines.push('记忆:' + (readState().settings.sendPref || '无'));
    const all = [...document.querySelectorAll('textarea,[contenteditable="true"],[role="textbox"]')];
    const eligible = all.filter(el => vis(el) && !el.disabled && !el.readOnly && el.getAttribute('aria-disabled') !== 'true');
    lines.push(`编辑区候选: ${all.length}，可见: ${all.filter(vis).length}，可用: ${eligible.length}`);
    all.forEach((el, i) => {
      const r = el.getBoundingClientRect();
      let box = '';
      try { const c = el.closest('[data-testid]'); box = c ? c.getAttribute('data-testid') : ''; } catch (_) {}
      const val = el.isContentEditable ? el.innerText : el.value;
      const visible = vis(el);
      const usable = visible && !el.disabled && !el.readOnly && el.getAttribute('aria-disabled') !== 'true';
      lines.push(`  [${i}] <${el.tagName.toLowerCase()}> visible=${visible} usable=${usable} disabled=${!!el.disabled} readonly=${!!el.readOnly} ariaDisabled=${el.getAttribute('aria-disabled') || ''} ce=${el.isContentEditable} ph=${JSON.stringify(el.getAttribute('placeholder') || '')} len=${String(val || '').length} rect=${Math.round(r.left)},${Math.round(r.top)},${Math.round(r.width)}x${Math.round(r.height)} box=${box} hatch=${!!el.closest(HATCH_COMPOSER)}`);
    });
    const cur = findComposer();
    if (cur) {
      const r = cur.getBoundingClientRect();
      lines.push(`选中: <${cur.tagName.toLowerCase()}> ce=${cur.isContentEditable} rect=${Math.round(r.left)},${Math.round(r.top)},${Math.round(r.width)}x${Math.round(r.height)}`);
    } else {
      lines.push('选中: 无');
    }
    const cRect = cur ? cur.getBoundingClientRect() : null;
    const btns = [...document.querySelectorAll('button,[role="button"]')].filter(vis);
    lines.push('生成中: ' + isGenerating() + '（视口 ' + window.innerWidth + 'x' + window.innerHeight + '）');
    const stops = btns.filter(b => /stop|停止/i.test(
      (b.getAttribute('aria-label') || '') + (b.getAttribute('data-testid') || '') + (b.innerText || '')
    ));
    stops.forEach(b => {
      const r = b.getBoundingClientRect();
      lines.push(`  stop候选 tid=${b.getAttribute('data-testid') || ''} aria=${JSON.stringify(b.getAttribute('aria-label') || '')} onScreen=${onScreen(b)} rect=${Math.round(r.left)},${Math.round(r.top)},${Math.round(r.width)}x${Math.round(r.height)}`);
    });
    const nearOf = b => {
      if (!cRect) return false;
      const r = b.getBoundingClientRect();
      return Math.abs((r.top + r.height / 2) - (cRect.top + cRect.height / 2)) < 90;
    };
    btns.sort((a, b) => {
      const na = nearOf(a) ? 0 : 1;
      const nb = nearOf(b) ? 0 : 1;
      if (na !== nb) return na - nb;
      return Math.abs(a.getBoundingClientRect().top) - Math.abs(b.getBoundingClientRect().top);
    });
    lines.push('按钮(可见): ' + btns.length);
    btns.slice(0, 40).forEach((b, i) => {
      const r = b.getBoundingClientRect();
      const near = nearOf(b);
      lines.push(`  [${i}] tid=${b.getAttribute('data-testid') || ''} aria=${JSON.stringify(b.getAttribute('aria-label') || '')} title=${JSON.stringify(b.getAttribute('title') || '')} text=${JSON.stringify((b.innerText || '').trim().slice(0, 20))} dis=${b.disabled} near=${near} rect=${Math.round(r.left)},${Math.round(r.top)},${Math.round(r.width)}x${Math.round(r.height)}`);
    });
    return lines.join('\n');
  }

  /* ---------------- 启动 ---------------- */

  if (typeof GM_registerMenuCommand === 'function') {
    GM_registerMenuCommand('⏰ 打开发信面板', togglePanel);
    GM_registerMenuCommand('▶ 立即检查一次任务', () => tick());
    GM_registerMenuCommand('🧹 复位发送状态（清除卡住的锁）', resetRuntime);
    GM_registerMenuCommand('🧽 清除发送方式记忆', () => {
      const st = readState();
      delete st.settings.sendPref;
      writeState(st);
      toast('已清除发送方式记忆', 'ok');
    });
    GM_registerMenuCommand('🧪 复制发送诊断信息', () => {
      const text = sendDiagnostics();
      console.log('[muse-sched] 发送诊断\n' + text);
      copyText(text).then(ok => toast(ok ? '发送诊断信息已复制' : '复制失败，见控制台', ok ? 'ok' : 'warn'));
    });
    GM_registerMenuCommand('🩺 复制无人值守诊断', copyUnattendedDiagnostics);
    GM_registerMenuCommand('🔍 复制标题诊断信息', () => {
      const text = titleDiagnostics();
      console.log('[muse-sched] 标题诊断\n' + text);
      copyText(text).then(ok => toast(ok ? '诊断信息已复制' : '复制失败，见控制台', ok ? 'ok' : 'warn'));
    });
  }

  function boot() {
    setupUnattendedDiagnostics();
    injectCss();
    mountBall();
    resolvePendingNav();
    setTimeout(tick, 1500);
    setTimeout(resolvePendingNav, 25000);
    setInterval(() => { tick(); }, TICK_MS);
    document.addEventListener('visibilitychange', () => { if (!document.hidden) tick(); });
    window.addEventListener('focus', () => tick());
    window.addEventListener('storage', ev => {
      if (ev.key === STATE_KEY) { renderTasks(); }
    });
  }

  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', boot);
  } else {
    boot();
  }
})();
