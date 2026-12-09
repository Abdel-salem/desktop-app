'use strict';
(() => {
const $ = id => document.getElementById(id);
const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
const fmt = x => Number(x || 0).toLocaleString('ar-EG');
const toEn = s => String(s ?? '').replace(/[٠-٩]/g, d => '٠١٢٣٤٥٦٧٨٩'.indexOf(d));
const norm = s => toEn(s).toLowerCase().replace(/[x×*]/g, '×').replace(/\s*×\s*/g, '×').replace(/[أإآ]/g, 'ا').replace(/ة/g, 'ه').replace(/ى/g, 'ي');
const uid = p => p + Date.now().toString(36) + Math.floor(Math.random() * 1e4).toString(36);

let data = { version: 2, tabs: [], items: [] }, imgBase = '', hashes = {};
let curTab = null, editing = null, curImgs = [];
const items = () => data.items;
const imgUrl = f => imgBase + encodeURIComponent(f);
const tabOf = id => data.tabs.find(t => t.id === id);

function toast(msg) {
  const t = $('toast'); t.textContent = msg;
  try { if (t.matches(':popover-open')) t.hidePopover(); t.showPopover(); } catch (e) { t.style.display = 'block'; }
  clearTimeout(toast.h); toast.h = setTimeout(() => { try { t.hidePopover(); } catch (e) { t.style.display = 'none'; } }, 2800);
}
async function persist(msg) { try { await window.afk.save(data); if (msg) toast(msg); } catch (e) { toast('ماتحفظش! ' + (e.message || '')); } }

/* ---------- similarity ---------- */
function hamming(a, b) { let x = BigInt('0x' + a) ^ BigInt('0x' + b), n = 0; while (x) { n += Number(x & 1n); x >>= 1n; } return n; }
function similar(hash, exceptItem) {
  if (!hash) return [];
  const best = new Map();
  for (const it of items()) {
    if (it === exceptItem) continue;
    for (const f of it.imgs || []) {
      const h = hashes[f]; if (!h) continue;
      const d = hamming(hash, h);
      if (d <= 14 && (!best.has(it) || best.get(it).d > d)) best.set(it, { it, f, d });
    }
  }
  return [...best.values()].sort((a, b) => a.d - b.d).slice(0, 6);
}
const simLabel = d => d <= 6 ? ['نفس الصورة غالبًا', ''] : ['شبهها', 'mid'];


/* ---------- suggested price ---------- */
const CX = { 1: 'بسيط', 2: 'عادي', 3: 'معقد', 4: 'معقد جدًا' };
function areaOf(size) {
  const t = norm(size || '');
  let m = t.match(/(\d+(?:\.\d+)?)×(\d+(?:\.\d+)?)/);
  if (m) return +m[1] * +m[2];
  m = t.match(/(\d+(?:\.\d+)?)\s*سم/) || t.match(/^(\d+(?:\.\d+)?)$/);
  if (m) return +m[1] * +m[1];
  return null;
}
function pts(tab, except) {
  return items().filter(x => x !== except && (!tab || x.tab === tab) && x.price >= 1000 && areaOf(x.size))
    .map(x => ({ x, la: Math.log(areaOf(x.size)), lp: Math.log(x.price), cx: x.cx || 2 }));
}
// least squares: ln(price) = a + b*ln(area) + c*cx
function fit(P, withCx) {
  const n = P.length; if (n < 4) return { a: Math.log(3300) - 0.4 * Math.log(1600), b: 0.4, c: 0.2 };
  const X = P.map(p => withCx ? [1, p.la, p.cx] : [1, p.la]), y = P.map(p => p.lp), k = X[0].length;
  const A = Array.from({ length: k }, (_, i) => Array.from({ length: k }, (_, j) => X.reduce((s, r) => s + r[i] * r[j], 0)));
  const v = Array.from({ length: k }, (_, i) => X.reduce((s, r, t) => s + r[i] * y[t], 0));
  for (let i = 0; i < k; i++) { // gaussian elimination
    let mx = i; for (let r = i + 1; r < k; r++) if (Math.abs(A[r][i]) > Math.abs(A[mx][i])) mx = r;
    [A[i], A[mx]] = [A[mx], A[i]]; [v[i], v[mx]] = [v[mx], v[i]];
    if (Math.abs(A[i][i]) < 1e-9) return { a: Math.log(3300) - 0.4 * Math.log(1600), b: 0.4, c: 0.2 };
    for (let r = 0; r < k; r++) if (r !== i) { const f = A[r][i] / A[i][i]; for (let c = i; c < k; c++) A[r][c] -= f * A[i][c]; v[r] -= f * v[i]; }
  }
  const sol = v.map((x, i) => x / A[i][i]);
  return { a: sol[0], b: Math.min(0.9, Math.max(0.15, sol[1])), c: withCx ? Math.min(0.5, Math.max(0.05, sol[2])) : 0.2 };
}
function wquant(arr, q) { // arr: [{v,w}]
  const s = [...arr].sort((a, b) => a.v - b.v), tot = s.reduce((t, x) => t + x.w, 0); let acc = 0;
  for (const x of s) { acc += x.w; if (acc >= q * tot) return x.v; } return s.length ? s[s.length - 1].v : 0;
}
const r100 = v => Math.round(v / 100) * 100;
function suggest({ size, cx, clear, led, tab, except }) {
  const A = areaOf(size); if (!A) return null;
  let P = pts(tab, except); if (P.length < 6) P = pts(null, except);
  if (!P.length) return null;
  const m = fit(P, true), la = Math.log(A);
  const scored = P.map(p => {
    const d = Math.abs(p.la - la) / 0.35 + Math.abs(p.cx - cx) * 1.2 + (!!p.x.clear !== !!clear ? 1.5 : 0) + (!!p.x.led !== !!led ? 1.5 : 0);
    // bring the neighbour's price to this size and complexity
    const adj = Math.exp(p.lp + m.b * (la - p.la) + m.c * (cx - p.cx));
    return { p, d, adj, w: (p.x.confirmed ? 1.5 : 1) / Math.pow(0.4 + d, 2) };
  }).sort((a, b) => a.d - b.d).slice(0, 8);
  const arr = scored.map(s => ({ v: s.adj, w: s.w }));
  let price = wquant(arr, 0.5), lo = wquant(arr, 0.25), hi = wquant(arr, 0.75);
  // flags not present in neighbours: small uplift
  if (clear && !scored.some(s => s.p.x.clear)) { price *= 1.35; lo *= 1.35; hi *= 1.35; }
  if (led && !scored.some(s => s.p.x.led)) { price *= 1.3; lo *= 1.3; hi *= 1.3; }
  const same = scored.filter(s => s.d < 0.8).length;
  return { price: r100(price), lo: r100(lo), hi: r100(hi), nbrs: scored.slice(0, 6), sure: same >= 3 ? 'عالية' : same >= 1 ? 'متوسطة' : 'قليلة' };
}
function drawSuggest() {
  const box = $('sug');
  const r = suggest({ size: $('fSize').value, cx: +$('fCx').value, clear: $('fClear').checked, led: $('fLed').checked, tab: $('fTab').value || curTab, except: editing });
  if (!r) { box.hidden = !$('fSize').value.trim() ? true : false; if (!box.hidden) box.innerHTML = '<div class="why">اكتب المقاس بالشكل ده: 40×40 أو «35 سم» عشان أقترح سعر.</div>'; return; }
  box.hidden = false;
  box.innerHTML = '<div class="big"><span>💡 السعر المقترح</span><b>' + fmt(r.price) + 'ج</b><button type="button" class="btn" id="useSug">استخدمه</button></div>' +
    '<div class="why">غالبًا من ' + fmt(r.lo) + ' لـ' + fmt(r.hi) + 'ج · الثقة: ' + r.sure + ' · محسوب من أقرب ' + r.nbrs.length + ' مشاريع في المقاس والتعقيد، بعد ما اتعدّلت أسعارهم على المقاس ده:</div>' +
    '<div class="nbrs">' + r.nbrs.map(s => { const x = s.p.x, im = (x.imgs || [])[0];
      return '<button type="button" class="nb" data-img="' + esc(im ? imgUrl(im) : '') + '">' + (im ? '<img src="' + esc(imgUrl(im)) + '" alt="">' : '<span class="ni">مفيش صورة</span>') + '<div><b>' + fmt(x.price) + 'ج</b> · ' + esc(x.size) + '<br><span class="cx">' + CX[x.cx || 2] + '</span> ' + esc((x.title || '').slice(0, 18)) + '</div></button>'; }).join('') + '</div>';
  $('useSug').onclick = () => { $('fPrice').value = r.price; toast('اتحط السعر المقترح'); };
}
$('sug').addEventListener('click', e => { const b = e.target.closest('.nb'); if (b && b.dataset.img) { $('viewImg').src = b.dataset.img; $('view').showModal(); } });
['fSize', 'fCx', 'fClear', 'fLed', 'fTab'].forEach(id => $(id).addEventListener('input', () => { if (id === 'fCx') $('fCxNote').hidden = true; drawSuggest(); }));

// first run of v3: estimate complexity of old projects from how their price sits vs. size
function autoComplexity() {
  for (const t of data.tabs) {
    const P = pts(t.id).filter(p => !p.x.cx);
    if (P.length < 4) continue;
    const m = fit(P, false);
    P.forEach(p => { const r = p.lp - (m.a + m.b * p.la); p.x.cx = r > 0.5 ? 4 : r > 0.2 ? 3 : r < -0.3 ? 1 : 2; p.x.cxAuto = true; });
  }
  items().forEach(x => { if (/شفاف/.test(x.title + ' ' + x.keys + ' ' + x.notes)) x.clear = true; if (/\bled\b|ليد/i.test(x.title + ' ' + x.keys)) x.led = true; });
}

/* ---------- tabs ---------- */
function drawTabs() {
  $('tabs').innerHTML = data.tabs.map(t => {
    const n = items().filter(x => x.tab === t.id).length;
    return '<button class="tab' + (t.id === curTab ? ' on' : '') + '" role="tab" data-t="' + esc(t.id) + '">' + esc(t.name) + ' <span class="cnt">' + n + '</span><span class="ed" data-ed="' + esc(t.id) + '" title="تعديل التاب">✎</span></button>';
  }).join('') + '<button class="tab add" id="addTab">+ تاب جديد</button>';
}
$('tabs').addEventListener('click', e => {
  if (e.target.closest('#addTab')) return openTab(null);
  const ed = e.target.closest('[data-ed]'); if (ed) return openTab(tabOf(ed.dataset.ed));
  const b = e.target.closest('[data-t]'); if (b) selectTab(b.dataset.t);
});
$('tabs').addEventListener('dblclick', e => { const b = e.target.closest('[data-t]'); if (b) openTab(tabOf(b.dataset.t)); });
// drag a card onto a tab to move it
$('tabs').addEventListener('dragover', e => { const b = e.target.closest('[data-t]'); if (b && e.dataTransfer.types.includes('text/afk-item')) { e.preventDefault(); b.classList.add('drag'); } });
$('tabs').addEventListener('dragleave', e => { const b = e.target.closest('[data-t]'); if (b) b.classList.remove('drag'); });
$('tabs').addEventListener('drop', async e => {
  const b = e.target.closest('[data-t]'); if (!b) return; e.preventDefault(); b.classList.remove('drag');
  const it = items().find(x => x.id === e.dataTransfer.getData('text/afk-item')); if (!it || it.tab === b.dataset.t) return;
  it.tab = b.dataset.t; drawTabs(); draw(); await persist('اتنقل لتاب «' + tabOf(it.tab).name + '»');
});
function selectTab(id) {
  curTab = id; try { localStorage.setItem('afk.tab', id); } catch (e) {}
  $('rules').value = tabOf(id)?.notes || ''; $('rulesSt').textContent = '';
  drawTabs(); sizes(); draw();
}
let tabEditing = null;
function openTab(t) {
  tabEditing = t || null; $('tT').textContent = t ? 'تعديل التاب' : 'تاب جديد'; $('tName').value = t?.name || ''; $('tErr').textContent = '';
  $('tDel').hidden = !t; $('tdlg').showModal(); setTimeout(() => $('tName').focus(), 30);
}
$('tCan').onclick = () => $('tdlg').close();
$('tf').onsubmit = async e => {
  e.preventDefault(); const name = $('tName').value.trim(); if (!name) return;
  if (tabEditing) tabEditing.name = name; else { const t = { id: uid('t'), name, notes: '' }; data.tabs.push(t); curTab = t.id; }
  $('tdlg').close(); selectTab(curTab); await persist('اتحفظ ✓');
};
$('tDel').onclick = () => {
  const t = tabEditing; if (!t) return;
  if (data.tabs.length < 2) { $('tErr').textContent = 'لازم يفضل تاب واحد على الأقل.'; return; }
  const n = items().filter(x => x.tab === t.id).length;
  const other = data.tabs.find(x => x !== t);
  $('tdlg').close();
  ask('تمسح تاب «' + t.name + '»؟', n ? 'فيه ' + n + ' عنصر. هيتنقلوا لتاب «' + other.name + '» ومش هيتمسحوا.' : 'التاب فاضي.', 'أيوه امسح التاب', async () => {
    items().forEach(x => { if (x.tab === t.id) x.tab = other.id; });
    data.tabs = data.tabs.filter(x => x !== t); selectTab(other.id); await persist('التاب اتمسح');
  });
};

/* ---------- list ---------- */
function sizes() {
  const sel = $('sz'), cur = sel.value;
  const list = [...new Set(items().filter(x => $('allTabs').checked || x.tab === curTab).map(x => x.size).filter(s => s && s !== '—'))].sort();
  sel.innerHTML = '<option value="">كل المقاسات</option>' + list.map(s => '<option' + (s === cur ? ' selected' : '') + '>' + esc(s) + '</option>').join('');
}
function draw() {
  const q = norm($('q').value.trim()), z = $('sz').value, so = $('so').value, oi = $('onlyImg').checked, all = $('allTabs').checked;
  const words = q.split(/\s+/).filter(Boolean);
  const stf = $('st').value;
  let r = items().filter(x => (all || x.tab === curTab) && (!stf || (x.status || 'quote') === stf) && (!z || x.size === z) && (!oi || (x.imgs || []).length) &&
    (!words.length || (h => words.every(w => h.includes(w)))(norm([x.title, x.customer, x.size, x.keys, x.notes, x.price].join(' ')))));
  r.sort(so === 'pa' ? (a, b) => a.price - b.price : so === 'pd' ? (a, b) => b.price - a.price : (a, b) => String(b.date).localeCompare(String(a.date)) || (b.imgs?.length || 0) - (a.imgs?.length || 0));
  $('n').textContent = r.length + ' عنصر'; shown = r;
  $('g').innerHTML = r.length ? r.map(x => {
    const im = x.imgs || [];
    return '<button class="c' + (sel.has(x.id) ? ' sel' : '') + '" draggable="' + !selMode + '" data-id="' + esc(x.id) + '"><div class="ph">' + (selMode ? '<span class="tick">' + (sel.has(x.id) ? '✓' : '') + '</span>' : '') + (im.length ? '<img loading="lazy" draggable="false" src="' + esc(imgUrl(im[0])) + '" alt="">' + (im.length > 1 ? '<span class="more">+' + (im.length - 1) + ' صورة</span>' : '') : '<span class="noimg">مفيش صورة</span>') +
      '</div><div class="bd"><div class="pr"><b>' + fmt(x.price) + 'ج</b><span class="sz">' + esc(x.size || '') + '</span></div><div class="t">' + esc(x.title) + '</div><div class="m">' + esc(x.customer || '') + (x.date ? ' · ' + esc(String(x.date).split('-').reverse().join('/')) : '') + '</div>' +
      (all ? '<div class="tabname">' + esc(tabOf(x.tab)?.name || '') + '</div>' : '') +
      ((x.cx || 2) !== 2 ? '<span class="cx">' + CX[x.cx] + '</span>' : '') +
      (x.status === 'order' ? '<span class="tag">أوردر' + (x.orderRef ? ' · ' + esc(x.orderRef) : '') + '</span>' : x.status === 'lost' ? '<span class="stl">مكمّلش</span>' : '<span class="stq">استفسار</span>') + (x.notes ? '<div class="note">' + esc(x.notes) + '</div>' : '') + '</div></button>';
  }).join('') : '<div class="empty">' + (words.length ? 'مفيش نتايج. لو ده جديد، اضغط «+ جديد» وسجّله.' : 'التاب ده لسه فاضي. اضغط «+ جديد» وضيف أول عنصر.') + '</div>';
}
['q', 'sz', 'so', 'onlyImg', 'st'].forEach(id => $(id).addEventListener('input', draw));
$('allTabs').addEventListener('input', () => { sizes(); draw(); });
$('g').addEventListener('click', e => {
  const c = e.target.closest('.c'); if (!c) return;
  if (selMode) { const id = c.dataset.id; sel.has(id) ? sel.delete(id) : sel.add(id); selUi(); draw(); return; }
  openEdit(items().find(x => x.id === c.dataset.id));
});
/* ---- multi-select ---- */
let selMode = false, shown = []; const sel = new Set();
function selUi() {
  $('selbar').hidden = !selMode; $('selB').classList.toggle('pri', selMode);
  $('selN').textContent = sel.size + ' متحدد';
  $('selTab').innerHTML = '<option value="">نقل لتاب…</option>' + data.tabs.map(t => '<option value="' + esc(t.id) + '">' + esc(t.name) + '</option>').join('');
  ['selDel', 'selTab', 'selSt'].forEach(id => $(id).disabled = !sel.size);
}
function setSel(on) { selMode = on; if (!on) sel.clear(); selUi(); draw(); }
$('selB').onclick = () => setSel(!selMode);
$('selDone').onclick = () => setSel(false);
$('selAll').onclick = () => { shown.forEach(x => sel.add(x.id)); selUi(); draw(); };
$('selNone').onclick = () => { sel.clear(); selUi(); draw(); };
$('selTab').onchange = async () => {
  const t = $('selTab').value; if (!t || !sel.size) return;
  const n = sel.size; items().forEach(x => { if (sel.has(x.id)) x.tab = t; });
  sel.clear(); drawTabs(); sizes(); selUi(); draw(); await persist('اتنقل ' + n + ' لتاب «' + tabOf(t).name + '»');
};
$('selSt').onchange = async () => {
  const v = $('selSt').value; if (!v || !sel.size) return;
  const n = sel.size; items().forEach(x => { if (sel.has(x.id)) { x.status = v; x.confirmed = v === 'order'; } });
  sel.clear(); selUi(); draw(); badges(); await persist('اتغيرت حالة ' + n + ' عنصر');
};
$('selDel').onclick = () => {
  if (!sel.size) return; const n = sel.size;
  ask('تمسح ' + n + ' عنصر؟', 'هيتمسحوا من البرنامج. البرنامج بيحتفظ بنسخة احتياطية يومية في فولدر auto-backups لو احتجت ترجعهم.', 'أيوه امسح ' + n, async () => {
    data.items = data.items.filter(x => !sel.has(x.id)); sel.clear(); drawTabs(); sizes(); selUi(); draw(); badges(); await persist('اتمسح ' + n + ' عنصر');
  });
};
$('g').addEventListener('dragstart', e => { const c = e.target.closest('.c'); if (c) { e.dataTransfer.setData('text/afk-item', c.dataset.id); e.dataTransfer.effectAllowed = 'move'; } });

/* ---------- edit dialog ---------- */
function renderThumbs() {
  $('fImgs').innerHTML = curImgs.map((f, i) => '<div class="th"><img src="' + esc(imgUrl(f)) + '" data-v="' + i + '" alt=""><button type="button" data-i="' + i + '" aria-label="شيل الصورة">×</button></div>').join('');
}
function showSim(list) {
  const box = $('fSim');
  if (!list.length) { box.hidden = true; return; }
  box.hidden = false;
  box.innerHTML = '⚠️ الصورة دي ' + simLabel(list[0].d)[0] + ' مشروع اتسعّر قبل كده: ' + list.slice(0, 3).map(m => '<div>• ' + esc(m.it.title) + ' — <b>' + fmt(m.it.price) + 'ج</b>' + (m.it.size ? ' (' + esc(m.it.size) + ')' : '') + (m.it.date ? ' · ' + esc(m.it.date.split('-').reverse().join('/')) : '') + '</div>').join('');
}
$('fImgs').addEventListener('click', e => {
  const b = e.target.closest('button[data-i]'); if (b) { curImgs.splice(+b.dataset.i, 1); renderThumbs(); return; }
  const v = e.target.closest('img[data-v]'); if (v) { $('viewImg').src = v.src; $('view').showModal(); }
});
$('viewX').onclick = () => $('view').close();
function today() { const d = new Date(); return d.getFullYear() + '-' + String(d.getMonth() + 1).padStart(2, '0') + '-' + String(d.getDate()).padStart(2, '0'); }
function openEdit(x, copyFrom, presetImgs) {
  editing = x || null; const s = x || copyFrom;
  $('dt').textContent = x ? 'تعديل' : 'جديد'; $('fErr').textContent = ''; $('fSim').hidden = true;
  $('fTitle').value = s?.title || (!x ? $('q').value : '') || ''; $('fPrice').value = s?.price ?? ''; $('fSize').value = s?.size || '';
  $('fCust').value = copyFrom ? '' : (s?.customer || ''); $('fDate').value = copyFrom || !x ? today() : (x.date || '');
  $('fNotes').value = s?.notes || ''; $('fKeys').value = s?.keys || ''; $('fStatus').value = copyFrom || !x ? 'quote' : (s?.status || (s?.confirmed ? 'order' : 'quote'));
  $('fPhone').value = copyFrom ? '' : (s?.phone || ''); $('fRef').value = copyFrom ? '' : (s?.orderRef || '');
  $('fTab').innerHTML = data.tabs.map(t => '<option value="' + esc(t.id) + '">' + esc(t.name) + '</option>').join('');
  $('fTab').value = s?.tab || curTab;
  $('fCx').value = String(s?.cx || 2); $('fClear').checked = !!s?.clear; $('fLed').checked = !!s?.led;
  $('fCxNote').hidden = !(x && x.cxAuto);
  curImgs = [...(presetImgs || s?.imgs || [])]; renderThumbs();
  $('delB').hidden = !x; $('dupB').hidden = !x;
  if (!$('dlg').open) $('dlg').showModal();
  drawSuggest();
  setTimeout(() => $(x ? 'fPrice' : 'fTitle').focus(), 30);
}
$('addB').onclick = () => openEdit(null);
$('canB').onclick = () => $('dlg').close();
$('dupB').onclick = () => { const src = editing; openEdit(null, src); toast('نسخة جديدة: عدّل العميل والتاريخ واحفظ'); };

async function saveFile(f) { const buf = new Uint8Array(await f.arrayBuffer()); const r = await window.afk.addImage(f.name || 'paste.png', buf); if (r.hash) hashes[r.file] = r.hash; return r; }
async function upload(files) {
  for (const f of files) {
    if (!f.type.startsWith('image/')) continue;
    try { const r = await saveFile(f); curImgs.push(r.file); renderThumbs(); showSim(similar(r.hash, editing)); }
    catch (e) { $('fErr').textContent = 'الصورة ماتحفظتش: ' + (e.message || ''); }
  }
}
$('fFile').onchange = e => { upload([...e.target.files]); e.target.value = ''; };
function dropZone(el, fn) {
  el.ondragover = e => { if (e.dataTransfer.types.includes('Files')) { e.preventDefault(); el.classList.add('on'); } };
  el.ondragleave = () => el.classList.remove('on');
  el.ondrop = e => { e.preventDefault(); el.classList.remove('on'); fn([...e.dataTransfer.files]); };
}
dropZone($('drop'), upload);
$('dlg').addEventListener('paste', e => { const fs = [...(e.clipboardData?.files || [])]; if (fs.length) { e.preventDefault(); upload(fs); } });

$('f').onsubmit = async e => {
  e.preventDefault();
  const price = parseFloat(toEn($('fPrice').value).replace(/[^\d.]/g, ''));
  if (!price) { $('fErr').textContent = 'اكتب السعر بالأرقام.'; return; }
  const rec = { title: $('fTitle').value.trim(), price, size: $('fSize').value.trim(), customer: $('fCust').value.trim(), date: $('fDate').value, notes: $('fNotes').value.trim(), keys: $('fKeys').value.trim(), status: $('fStatus').value, confirmed: $('fStatus').value === 'order', phone: $('fPhone').value.trim(), orderRef: $('fRef').value.trim(), imgs: curImgs, tab: $('fTab').value || curTab,
    cx: +$('fCx').value, clear: $('fClear').checked, led: $('fLed').checked };
  rec.cxAuto = !!(editing && editing.cxAuto && editing.cx === rec.cx);
  const wasEdit = !!editing;
  if (editing) Object.assign(editing, rec); else data.items.push({ id: uid('n'), ...rec });
  $('dlg').close(); drawTabs(); sizes(); draw(); badges(); await persist(wasEdit ? 'اتعدّل ✓' : 'اتضاف ✓');
};

/* ---------- "was this priced before?" ---------- */
let chkFileSaved = null;
$('checkB').onclick = () => { $('chkRes').innerHTML = ''; $('chkNew').hidden = true; chkFileSaved = null; $('chk').showModal(); setTimeout(() => $('chkDrop').focus(), 30); };
$('chkX').onclick = () => $('chk').close();
async function runCheck(files) {
  const f = files.find(x => x.type.startsWith('image/')); if (!f) return;
  const buf = new Uint8Array(await f.arrayBuffer());
  const url = URL.createObjectURL(f);
  const h = await window.afk.hashBytes(buf);
  const list = similar(h);
  chkFileSaved = f;
  $('chkRes').innerHTML = '<img class="prev" src="' + url + '" alt="">' + (list.length
    ? list.map(m => '<button class="hit" data-id="' + esc(m.it.id) + '"><img src="' + esc(imgUrl(m.f)) + '" alt=""><div><span class="badge ' + simLabel(m.d)[1] + '">' + simLabel(m.d)[0] + '</span><div style="font-weight:700">' + esc(m.it.title) + '</div><b>' + fmt(m.it.price) + 'ج</b> <span class="m">' + esc(m.it.size || '') + ' · ' + esc(m.it.customer || '') + ' · ' + esc(String(m.it.date || '').split('-').reverse().join('/')) + ' · ' + esc(tabOf(m.it.tab)?.name || '') + '</span></div></button>').join('')
    : '<div class="empty">مفيش صورة شبهها اتسعّرت قبل كده. ده مشروع جديد: سعّره وسجّله.</div>');
  $('chkNew').hidden = false;
}
dropZone($('chkDrop'), runCheck);
$('chkFile').onchange = e => { runCheck([...e.target.files]); e.target.value = ''; };
$('chk').addEventListener('paste', e => { const fs = [...(e.clipboardData?.files || [])]; if (fs.length) { e.preventDefault(); runCheck(fs); } });
$('chkRes').addEventListener('click', e => { const b = e.target.closest('.hit'); if (b) { $('chk').close(); openEdit(items().find(x => x.id === b.dataset.id)); } });
$('chkNew').onclick = async () => {
  if (!chkFileSaved) return;
  const r = await saveFile(chkFileSaved); $('chk').close(); openEdit(null, null, [r.file]);
};

/* ---------- confirm dialog ---------- */
let onYes = null;
function ask(title, text, yesLabel, fn) { $('cT').textContent = title; $('cTxt').textContent = text; $('cYes').textContent = yesLabel; onYes = fn; $('cdlg').showModal(); }
$('cNo').onclick = () => $('cdlg').close();
$('cYes').onclick = async () => { $('cdlg').close(); if (onYes) await onYes(); };
$('delB').onclick = () => ask('تمسحه؟', (editing?.title || '') + ' · ' + fmt(editing?.price) + 'ج', 'أيوه امسح', async () => {
  data.items = data.items.filter(x => x !== editing); $('dlg').close(); drawTabs(); sizes(); draw(); await persist('اتمسح');
});

/* ---------- tab notes ---------- */
let rulesT;
$('rules').addEventListener('input', () => {
  clearTimeout(rulesT); $('rulesSt').textContent = '…';
  const t = tabOf(curTab);
  rulesT = setTimeout(async () => { if (t) t.notes = $('rules').value; await persist(); $('rulesSt').textContent = 'اتحفظ'; }, 700);
});

/* ---------- menu ---------- */
$('menuB').onclick = e => { e.stopPropagation(); $('menu').hidden = !$('menu').hidden; };
document.addEventListener('click', () => $('menu').hidden = true);
$('dirB').onclick = () => window.afk.openFolder();
$('logoB').onclick = async () => { try { const u = await window.afk.setLogo(); if (u) { showLogo(u); toast('اللوجو اتغيّر ✓'); } } catch (e) { toast(String(e.message || e).replace(/^Error.*?: /, '')); } };
$('expB').onclick = async () => { try { const p = await window.afk.exportBackup(); if (p) toast('اتحفظت النسخة الاحتياطية ✓'); } catch (e) { toast('حصلت مشكلة: ' + (e.message || '')); } };
$('impB').onclick = () => ask('تسترجع نسخة احتياطية؟', 'البيانات الحالية هتتبدل بالنسخة اللي هتختارها. البرنامج بيحفظ نسخة من الحالية قبلها في فولدر auto-backups.', 'اختار الملف', async () => {
  try { const n = await window.afk.importBackup(); if (n != null) { await load(); toast('اترجع ' + n + ' عنصر ✓'); } } catch (e) { toast(String(e.message || e).replace(/^Error.*?: /, '')); }
});
function showLogo(u) { const l = $('logo'); l.src = u || 'logo.png'; l.hidden = false; }

document.addEventListener('keydown', e => {
  if (selMode && !document.querySelector('dialog[open]') && !/INPUT|TEXTAREA|SELECT/.test(document.activeElement?.tagName)) {
    if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === 'a') { e.preventDefault(); $('selAll').click(); return; }
    if (e.key === 'Delete') { e.preventDefault(); $('selDel').click(); return; }
    if (e.key === 'Escape') { e.preventDefault(); setSel(false); return; }
  }
  if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === 'f') { e.preventDefault(); $('q').focus(); $('q').select(); }
  if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === 'n') { e.preventDefault(); openEdit(null); }
});
// paste an image anywhere on the main screen = check it
document.addEventListener('paste', e => {
  const ae = document.activeElement; if (document.querySelector('dialog[open]') || (/INPUT|TEXTAREA/.test(ae?.tagName) && !ae.closest('dialog') && ae.id !== 'q')) return;
  const fs = [...(e.clipboardData?.files || [])]; if (!fs.length) return;
  e.preventDefault(); $('checkB').click(); runCheck(fs);
});


/* ================= v4: follow-ups, quotes, replies, dashboard, consistency ================= */
const DEF = {
  phone: '01026560330', deposit: '1000', duration: '10–12 يوم عمل', site: 'afkarii.org',
  materials: 'القاعدة والضهر فوم بورد مقوي · المجسمات طباعة 3D بلاستيك PLA · الكلام استيكرز',
  follow: 'أهلاً {الاسم} 👋 معاك أفكاري.\nكنا بعتنالك سعر {المشروع} ({المقاس}) بـ {السعر}ج.\nلسه محتاجه؟ لو حابب نبدأ، العربون {العربون}ج والتسليم خلال {المدة}، والأماكن بتتحجز بالترتيب.',
  quote: 'عرض سعر من أفكاري ✨\n\nالمشروع: {المشروع}\nالمقاس: {المقاس}\nالسعر: {السعر}ج\nالخامات: {الخامات}\nمدة التنفيذ: {المدة}\n\nعشان نبدأ: عربون {العربون}ج انستاباي أو فودافون كاش على {الرقم}، والباقي عند الاستلام.\nالتوصيل لكل محافظات مصر وسعره حسب المكان.',
  replies: [
    { t: 'الخامات', x: 'القاعدة والضهر فوم بورد مقوي، المجسمات مطبوعة 3D بلاستيك PLA، والكلام استيكرز. الشغل بيطلع ناشف ومتقفّل كويس 👌' },
    { t: 'مكانكم فين؟', x: 'إحنا أونلاين وبنوصّل لكل محافظات مصر 🚚 ابعتلنا مكانك ونقولك سعر التوصيل.' },
    { t: 'مدة التنفيذ', x: 'التنفيذ بياخد من 10 لـ 12 يوم عمل. ولو مستعجل قولنا ميعاد التسليم ونشوف نلحقه.' },
    { t: 'الدفع والعربون', x: 'عشان نبدأ بنحتاج عربون انستاباي أو فودافون كاش على 01026560330، والباقي عند الاستلام.' },
    { t: 'محتاجين صورة', x: 'ابعتلنا صورة للمشروع أو الفكرة، والمقاس اللي محتاجه، والكلية وميعاد التسليم، ونرد عليك بالسعر والتفاصيل.' },
    { t: 'شغلنا السابق', x: 'ده جزء من المشاريع اللي نفذناها 👇 وتقدر تشوف أكتر على صفحتنا.' }
  ]
};
const S = () => (data.settings = Object.assign({}, DEF, data.settings || {}));
const daysAgo = d => { if (!d) return 999; const t = new Date(d + 'T00:00:00'); return Math.floor((Date.now() - t.getTime()) / 864e5); };
function fill(tpl, x) {
  const s = S();
  const map = { 'الاسم': x?.customer || '', 'المشروع': x?.title || '', 'المقاس': x?.size || '', 'السعر': x ? fmt(x.price) : '', 'العربون': fmt(+toEn(s.deposit) || 0), 'المدة': s.duration, 'الخامات': s.materials, 'الرقم': s.phone, 'الموقع': s.site };
  return String(tpl || '').replace(/\{([^}]+)\}/g, (m, k) => k in map ? map[k] : m).replace(/ \(\)/g, '');
}
async function copy(t, msg) { try { await window.afk.copyText(t); toast(msg || 'اتنسخ ✓'); } catch (e) { toast('النسخ ماشتغلش'); } }
function waLink(phone, text) {
  let p = toEn(phone || '').replace(/\D/g, '');
  if (p.startsWith('0')) p = '2' + p; else if (p.startsWith('1') && p.length === 10) p = '20' + p;
  return 'https://wa.me/' + p + (text ? '?text=' + encodeURIComponent(text) : '');
}
// current values from the edit form (so actions work before saving)
function formItem() {
  return Object.assign({}, editing || {}, { title: $('fTitle').value.trim(), price: parseFloat(toEn($('fPrice').value).replace(/[^\d.]/g, '')) || 0, size: $('fSize').value.trim(), customer: $('fCust').value.trim(), phone: $('fPhone').value.trim(), notes: $('fNotes').value.trim(), imgs: curImgs });
}

/* ---- follow-ups ---- */
function dueList(all) {
  return items().filter(x => (x.status || 'quote') === 'quote' && x.price > 0 && (all || (daysAgo(x.date) >= 2 && daysAgo(x.date) <= 21)) && (all || !x.lastFollow || daysAgo(x.lastFollow) >= 3))
    .sort((a, b) => String(b.date).localeCompare(String(a.date)));
}
function badges() {
  $('followN').textContent = dueList(false).length;
  const g = groups(); $('incN').textContent = g.length; $('incB').hidden = !g.length;
}
function drawFollow() {
  const list = dueList($('fAll').checked);
  $('flist').innerHTML = list.length ? list.map(x => {
    const im = (x.imgs || [])[0], d = daysAgo(x.date);
    return '<div class="fr" data-id="' + esc(x.id) + '">' + (im ? '<img src="' + esc(imgUrl(im)) + '" alt="">' : '<span class="ni">مفيش صورة</span>') +
      '<div><div style="font-weight:700">' + esc(x.title) + '</div><div><b style="color:var(--acc)">' + fmt(x.price) + 'ج</b> · ' + esc(x.size || '') + ' · ' + esc(x.customer || 'من غير اسم') + (x.phone ? ' · ' + esc(x.phone) : '') + '</div>' +
      '<div class="age">خد السعر من ' + (d >= 999 ? '؟' : d + ' يوم') + (x.lastFollow ? ' · آخر متابعة من ' + daysAgo(x.lastFollow) + ' يوم' : '') + '</div></div>' +
      '<div class="acts2"><button class="btn" data-a="copy">انسخ الرسالة</button>' + '<button class="btn" data-a="wa">واتساب</button>' +
      '<button class="btn" data-a="done">اتابعت ✓</button><button class="btn pri" data-a="order">أكّد أوردر</button><button class="btn" data-a="lost">مكمّلش</button><button class="btn" data-a="open">فتح</button></div></div>';
  }).join('') : '<div class="empty">مفيش حد محتاج متابعة دلوقتي 👌</div>';
}
$('followB').onclick = () => { drawFollow(); $('fdlg').showModal(); };
$('fdX').onclick = () => $('fdlg').close();
$('fAll').addEventListener('input', drawFollow);
$('flist').addEventListener('click', async e => {
  const b = e.target.closest('[data-a]'), row = e.target.closest('.fr'); if (!b || !row) return;
  const x = items().find(i => i.id === row.dataset.id); if (!x) return;
  const a = b.dataset.a, msg = fill(S().follow, x);
  if (a === 'copy') { await copy(msg, 'رسالة المتابعة اتنسخت ✓'); x.lastFollow = today(); }
  if (a === 'wa') { const p = phoneOf(x); window.afk.openExternal(p ? waLink(p, msg) : 'https://api.whatsapp.com/send?text=' + encodeURIComponent(msg)); if (!p) toast('مفيش رقم: اختار الشات والرسالة مكتوبة'); x.lastFollow = today(); }
  if (a === 'done') x.lastFollow = today();
  if (a === 'order') { x.status = 'order'; x.confirmed = true; }
  if (a === 'lost') x.status = 'lost';
  if (a === 'open') { $('fdlg').close(); return openEdit(x); }
  await persist(a === 'order' ? 'اتحوّل أوردر ✓ (انقله للداشبورد من جوه المشروع)' : a === 'lost' ? 'اتعلّم إنه مكمّلش' : null);
  drawFollow(); badges(); draw();
});

/* ---- ready replies ---- */
function drawReplies() {
  $('rlist').innerHTML = S().replies.map((r, i) => '<div class="rr" data-i="' + i + '"><input value="' + esc(r.t) + '" data-f="t"><textarea data-f="x">' + esc(r.x) + '</textarea><div class="ra"><button class="btn del" data-a="del">حذف</button><button class="btn pri" data-a="copy">انسخ</button></div></div>').join('');
}
function readReplies() { return [...$('rlist').querySelectorAll('.rr')].map(r => ({ t: r.querySelector('[data-f=t]').value.trim(), x: r.querySelector('[data-f=x]').value })).filter(r => r.t || r.x); }
$('repliesB').onclick = () => { drawReplies(); $('rdlg').showModal(); };
$('rX').onclick = () => $('rdlg').close();
$('rAdd').onclick = () => { S().replies = readReplies(); S().replies.push({ t: 'رد جديد', x: '' }); drawReplies(); $('rlist').lastElementChild?.querySelector('input')?.select(); };
$('rSave').onclick = async () => { S().replies = readReplies(); await persist('الردود اتحفظت ✓'); };
$('rlist').addEventListener('click', async e => {
  const b = e.target.closest('[data-a]'), r = e.target.closest('.rr'); if (!b || !r) return;
  if (b.dataset.a === 'copy') copy(r.querySelector('[data-f=x]').value);
  if (b.dataset.a === 'del') { r.remove(); S().replies = readReplies(); await persist('اتمسح'); }
});

/* ---- settings ---- */
$('setB').onclick = () => {
  const s = S(); $('sPhone').value = s.phone; $('sDep').value = s.deposit; $('sDur').value = s.duration; $('sSite').value = s.site;
  $('sMat').value = s.materials; $('sFollow').value = s.follow; $('sQuote').value = s.quote; $('sdlg').showModal();
};
$('sX').onclick = () => $('sdlg').close();
$('sf').onsubmit = async e => {
  e.preventDefault(); const s = S();
  Object.assign(s, { phone: $('sPhone').value.trim(), deposit: $('sDep').value.trim(), duration: $('sDur').value.trim(), site: $('sSite').value.trim(), materials: $('sMat').value.trim(), follow: $('sFollow').value, quote: $('sQuote').value });
  $('sdlg').close(); await persist('الإعدادات اتحفظت ✓');
};

/* ---- quote: text, image, whatsapp ---- */
$('qTxtB').onclick = () => { const x = formItem(); if (!x.price) return toast('اكتب السعر الأول'); copy(fill(S().quote, x), 'نص عرض السعر اتنسخ ✓'); };
function phoneOf(x) { const p = x.phone || (/^[+\d\s()-]{8,}$/.test(toEn(x.customer || '').trim()) ? x.customer : ''); return toEn(p).replace(/\D/g, '').length >= 10 ? p : ''; }
$('waB').onclick = async () => {
  const x = formItem(), text = x.price ? fill(S().quote, x) : '', p = phoneOf(x);
  if (p) { await window.afk.openExternal(waLink(p, text)); toast('بيفتح واتساب…'); }
  else { await window.afk.openExternal('https://api.whatsapp.com/send?text=' + encodeURIComponent(text)); toast('مفيش رقم للعميل: اختار الشات من واتساب والرسالة هتبقى مكتوبة'); }
};
const loadImg = src => new Promise((ok, no) => { const i = new Image(); i.onload = () => ok(i); i.onerror = no; i.src = src; });
function wrap(ctx, text, maxW) {
  const words = String(text).split(/\s+/), lines = []; let line = '';
  for (const w of words) { const t = line ? line + ' ' + w : w; if (ctx.measureText(t).width > maxW && line) { lines.push(line); line = w; } else line = t; }
  if (line) lines.push(line); return lines;
}
async function drawQuote(x) {
  const c = $('qc'), g = c.getContext('2d'), W = 1080, H = 1350, s = S();
  await document.fonts.ready;
  const bg = g.createLinearGradient(0, 0, W, H); bg.addColorStop(0, '#2a1446'); bg.addColorStop(0.5, '#141225'); bg.addColorStop(1, '#4a1838');
  g.fillStyle = bg; g.fillRect(0, 0, W, H);
  g.direction = 'rtl';
  try { const logo = await loadImg(await window.afk.readLogoB64()); g.save(); g.beginPath(); g.roundRect(W / 2 - 80, 40, 160, 160, 32); g.clip(); g.drawImage(logo, W / 2 - 80, 40, 160, 160); g.restore(); } catch (e) {}
  // project image
  const box = { x: 70, y: 225, w: W - 140, h: 500 };
  g.fillStyle = '#ffffff10'; g.beginPath(); g.roundRect(box.x, box.y, box.w, box.h, 28); g.fill();
  const f = (x.imgs || [])[0];
  if (f) { try { const im = await loadImg(await window.afk.readImageB64(f)); const k = Math.min(box.w / im.width, box.h / im.height); const w = im.width * k, h = im.height * k; g.save(); g.beginPath(); g.roundRect(box.x, box.y, box.w, box.h, 28); g.clip(); g.drawImage(im, box.x + (box.w - w) / 2, box.y + (box.h - h) / 2, w, h); g.restore(); } catch (e) {} }
  g.textAlign = 'center'; g.fillStyle = '#fff'; g.font = '800 46px Cairo';
  const tl = wrap(g, x.title || 'مشروع', W - 160).slice(0, 2); g._t2 = tl.length > 1; tl.forEach((l, i) => g.fillText(l, W / 2, 795 + i * 56));
  g.fillStyle = '#ff6b2c'; g.font = '800 110px Cairo'; g.fillText(fmt(x.price) + ' ج', W / 2, (g._t2 ? 1000 : 950));
  g.textAlign = 'right'; g.font = '600 30px Cairo'; let y = g._t2 ? 1060 : 1020;
  const rows = [['المقاس', x.size || '—'], ['الخامات', s.materials], ['مدة التنفيذ', s.duration], ['العربون', fmt(+toEn(s.deposit) || 0) + ' ج · انستاباي / فودافون كاش']];
  for (const [k, v] of rows) {
    g.fillStyle = '#c9b8ff'; g.fillText(k + ':', W - 80, y);
    g.fillStyle = '#fff'; const kw = g.measureText(k + ':  ').width;
    const lines = wrap(g, v, W - 160 - kw).slice(0, 2); lines.forEach((l, i) => g.fillText(l, W - 80 - kw, y + i * 38)); y += 38 * Math.max(1, lines.length) + 10;
  }
  g.fillStyle = '#ffffff22'; g.fillRect(0, H - 80, W, 80);
  g.textAlign = 'center'; g.fillStyle = '#fff'; g.font = '700 32px Cairo';
  g.fillText('واتساب ' + s.phone + '   ·   ' + s.site, W / 2, H - 28);
}
const canvasBytes = () => new Promise(ok => $('qc').toBlob(async b => ok(new Uint8Array(await b.arrayBuffer())), 'image/png'));
$('qImgB').onclick = async () => { const x = formItem(); if (!x.price) return toast('اكتب السعر الأول'); await drawQuote(x); $('qdlg').showModal(); };
$('qX').onclick = () => $('qdlg').close();
$('qCopy').onclick = async () => { await window.afk.copyImage(await canvasBytes()); toast('الصورة اتنسخت ✓ الصقها في واتساب'); };
$('qSave').onclick = async () => { const p = await window.afk.saveImage(await canvasBytes(), 'عرض سعر - ' + ($('fTitle').value || 'أفكاري').slice(0, 40).replace(/[\\/:*?"<>|]/g, '')); if (p) toast('اتحفظت ✓'); };

/* ---- send to dashboard ---- */
$('dashB').onclick = async () => {
  const x = formItem(); if (!x.price) return toast('اكتب السعر الأول');
  const txt = ['اسم العميل: ' + (x.customer || ''), 'الموبايل: ' + (x.phone || ''), 'المنتج: ماكيت حسب الصورة — ' + x.title, 'المقاس المطلوب: ' + (x.size || ''), 'السعر: ' + x.price, x.notes ? 'ملاحظات: ' + x.notes : ''].filter(Boolean).join('\n');
  await copy(txt, 'بيانات الأوردر اتنسخت ✓');
  $('fStatus').value = 'order';
  window.afk.openExternal('https://admin.afkarii.org/orders/new');
  if (x.imgs?.[0]) window.afk.showImage(x.imgs[0]);
  toast('بيانات الأوردر اتنسخت وفتحتلك صفحة طلب جديد. احفظ هنا بعد ما تكتب رقم الأوردر.');
};

/* ---- import orders CSV from the dashboard ---- */
function parseCsv(text) {
  text = text.replace(/^﻿/, ''); const rows = []; let row = [], f = '', q = false;
  for (let i = 0; i < text.length; i++) {
    const ch = text[i];
    if (q) { if (ch === '"') { if (text[i + 1] === '"') { f += '"'; i++; } else q = false; } else f += ch; }
    else if (ch === '"') q = true; else if (ch === ',' || ch === ';' || ch === '\t') { row.push(f); f = ''; }
    else if (ch === '\n' || ch === '\r') { if (ch === '\r' && text[i + 1] === '\n') i++; row.push(f); rows.push(row); row = []; f = ''; }
    else f += ch;
  }
  if (f || row.length) { row.push(f); rows.push(row); }
  return rows.filter(r => r.some(c => c.trim()));
}
function toIsoDate(s) {
  s = toEn(s || '').trim(); let m;
  if ((m = s.match(/(\d{4})-(\d{1,2})-(\d{1,2})/))) return m[1] + '-' + m[2].padStart(2, '0') + '-' + m[3].padStart(2, '0');
  if ((m = s.match(/(\d{1,2})\/(\d{1,2})\/(\d{2,4})/))) { const y = m[3].length === 2 ? '20' + m[3] : m[3]; return y + '-' + m[1].padStart(2, '0') + '-' + m[2].padStart(2, '0'); }
  return today();
}
$('csvB').onclick = async () => {
  const text = await window.afk.pickCsv(); if (!text) return;
  const rows = parseCsv(text); if (rows.length < 2) return toast('الملف فاضي أو مش مفهوم');
  const H = rows[0].map(h => norm(h));
  const col = re => H.findIndex(h => re.test(h));
  const cNo = col(/رقم|order|number|#/), cName = col(/عميل|اسم|name|customer/), cPhone = col(/هاتف|تليفون|موبايل|phone|mobile/),
    cTot = col(/اجمالي|الاجمالي|total|amount|المبلغ/), cDate = col(/تاريخ|date/), cSt = col(/حاله|status/), cIt = col(/منتج|منتجات|items|products|تفاصيل|details/), cNote = col(/ملاحظ|notes?/);
  if (cTot < 0) return toast('مش لاقي عمود الإجمالي في الملف');
  const have = new Set(items().map(x => x.orderRef).filter(Boolean)); let add = 0, skip = 0;
  for (const r of rows.slice(1)) {
    const get = i => i >= 0 ? (r[i] || '').trim() : '';
    const no = get(cNo), st = norm(get(cSt)), its = get(cIt), note = get(cNote), price = parseFloat(toEn(get(cTot)).replace(/[^\d.]/g, '')) || 0;
    if (!price || /ملغي|cancel/.test(st) || (no && have.has(no))) { skip++; continue; }
    const custom = /ماكيت|مخصص|حسب الصوره|طباعه ثلاثيه|custom|مجسم/.test(norm(its + ' ' + note));
    if (cIt >= 0 ? !custom : price < 1000) { skip++; continue; }
    const sm = norm(its + ' ' + note).match(/(\d+)\s*(?:ف|×|في)\s*(\d+)/);
    data.items.push({ id: uid('d'), title: its.replace(/\s+/g, ' ').slice(0, 80) || ('أوردر ' + no), price, size: sm ? sm[1] + '×' + sm[2] : '', customer: get(cName), phone: get(cPhone), date: toIsoDate(get(cDate)), notes: note, keys: 'من الداشبورد', status: 'order', confirmed: true, orderRef: no, imgs: [], tab: curTab, cx: 2, cxAuto: true });
    if (no) have.add(no); add++;
  }
  drawTabs(); sizes(); draw(); badges(); await persist();
  toast('اتضاف ' + add + ' أوردر من الداشبورد' + (skip ? ' · اتجاهل ' + skip + ' (مكرر أو مش ماكيت أو ملغي)' : ''));
};

/* ---- same design, different prices ---- */
function groups() {
  const P = items().filter(x => x.price >= 1000 && (x.imgs || []).some(f => hashes[f]));
  const parent = new Map(P.map(x => [x, x])), find = x => parent.get(x) === x ? x : find(parent.get(x));
  for (let i = 0; i < P.length; i++) for (let j = i + 1; j < P.length; j++) {
    const a = P[i], b = P[j], ka = sizeKeyOf(a.size), kb = sizeKeyOf(b.size);
    if (ka && kb && ka !== kb) continue;
    let close = false;
    for (const fa of a.imgs || []) for (const fb of b.imgs || []) if (hashes[fa] && hashes[fb] && hamming(hashes[fa], hashes[fb]) <= 12) close = true;
    if (close) parent.set(find(a), find(b));
  }
  const by = new Map(); P.forEach(x => { const r = find(x); if (!by.has(r)) by.set(r, []); by.get(r).push(x); });
  const ign = new Set(S().ignored || []);
  return [...by.values()].filter(g => { if (g.length < 2 || g.some(x => x.fixed)) return false; const ps = g.map(x => x.price); return Math.max(...ps) / Math.min(...ps) > 1.08 && !ign.has(g.map(x => x.id).sort().join('|')); });
}
function sizeKeyOf(sz) { const m = norm(sz || '').match(/(\d+)×(\d+)/); return m ? Math.max(+m[1], +m[2]) + '×' + Math.min(+m[1], +m[2]) : null; }
function drawGroups() {
  const gs = groups();
  $('ilist').innerHTML = gs.length ? gs.map((g, gi) => {
    const ps = g.map(x => x.price).sort((a, b) => a - b), med = ps[Math.floor(ps.length / 2)];
    return '<div class="grp" data-g="' + gi + '"><div class="gi">' + g.map(x => '<button class="gc" data-id="' + esc(x.id) + '"><img src="' + esc(imgUrl(x.imgs[0])) + '" alt=""><div><b>' + fmt(x.price) + 'ج</b><br>' + esc(x.size || '') + ' · ' + esc(x.customer || '') + '<br><span class="m">' + esc(String(x.date || '').split('-').reverse().join('/')) + '</span></div></button>').join('') + '</div>' +
      '<div class="ga">السعر الثابت من دلوقتي: <input value="' + med + '" inputmode="numeric"> ج <button class="btn pri" data-a="fix">ثبّته</button><button class="btn" data-a="ign">دول مختلفين فعلًا</button></div></div>';
  }).join('') : '<div class="empty">كل التصميمات المتكررة متسعّرة بنفس السعر 👌</div>';
  $('ilist')._groups = gs;
}
$('incB').onclick = () => { drawGroups(); $('idlg').showModal(); };
$('iX').onclick = () => $('idlg').close();
$('ilist').addEventListener('click', async e => {
  const card = e.target.closest('.gc'); if (card) { $('idlg').close(); return openEdit(items().find(x => x.id === card.dataset.id)); }
  const b = e.target.closest('[data-a]'), box = e.target.closest('.grp'); if (!b || !box) return;
  const g = $('ilist')._groups[+box.dataset.g]; const key = g.map(x => x.id).sort().join('|');
  if (b.dataset.a === 'fix') {
    const p = parseFloat(toEn(box.querySelector('input').value).replace(/[^\d.]/g, '')); if (!p) return;
    // keep history: record the fixed price as a note on each, and add a "fixed price" entry future searches will find first
    const base = g[0];
    data.items.push({ id: uid('f'), title: '⭐ السعر الثابت: ' + base.title, price: p, size: base.size, customer: 'سعر ثابت', date: today(), notes: 'السعر المعتمد لأي حد يبعت التصميم ده. الأسعار القديمة: ' + g.map(x => fmt(x.price)).join(' / '), keys: (base.keys || '') + ' سعر ثابت', status: 'order', confirmed: true, imgs: [...base.imgs], tab: base.tab, cx: base.cx, clear: base.clear, led: base.led, fixed: true });
  }
  (S().ignored = S().ignored || []).push(key);
  await persist(b.dataset.a === 'fix' ? 'السعر اتثبّت ✓' : 'تمام'); drawGroups(); badges(); draw(); drawTabs();
});

/* ---------- load + migrate ---------- */
async function load() {
  const r = await window.afk.load();
  data = r.data || {}; data.items = data.items || []; imgBase = r.imgBase; showLogo(r.logo);
  if (!Array.isArray(data.tabs) || !data.tabs.length) {
    data.tabs = [{ id: 'projects', name: 'مشاريع', notes: data.rules || '' }, { id: 'characters', name: 'شخصيات', notes: '' }];
    delete data.rules; data.version = 2;
    data.items.forEach(x => { if (!x.tab) x.tab = 'projects'; });
    await window.afk.save(data);
  }
  data.items.forEach(x => { if (!tabOf(x.tab)) x.tab = data.tabs[0].id; });
  if ((data.version || 0) < 3) { autoComplexity(); data.version = 3; await window.afk.save(data); }
  if ((data.version || 0) < 4) { data.items.forEach(x => { if (!x.status) x.status = x.confirmed ? 'order' : 'quote'; }); S(); data.version = 4; await window.afk.save(data); }
  S();
  let saved = null; try { saved = localStorage.getItem('afk.tab'); } catch (e) {}
  selectTab(tabOf(saved) ? saved : data.tabs[0].id);
  try { hashes = await window.afk.hashes(); } catch (e) {}
  badges(); selUi();
}
load();
})();
