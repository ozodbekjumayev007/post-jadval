'use strict';
/* ===== 1. Formulani o'qish ===== */
const SUB = '₀₁₂₃₄₅₆₇₈₉';
const sub = s => String(s).replace(/\d/g, d => SUB[d]);
const norm = s => s.replace(/[₀-₉]/g, c => String(c.charCodeAt(0) - 8320));
const esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
const OPS = [['<->', 'EQ'], ['<=>', 'EQ'], ['↔', 'EQ'], ['->', 'IMP'], ['=>', 'IMP'], ['→', 'IMP'],
  ['\\/', 'OR'], ['/\\', 'AND'], ['∨', 'OR'], ['|', 'OR'], ['∧', 'AND'], ['&', 'AND'], ['*', 'AND'], ['·', 'AND'],
  ['⊕', 'XOR'], ['^', 'XOR'], ['+', 'XOR'], ['↑', 'NAND'], ['↓', 'NOR'],
  ['¬', 'NOT'], ['~', 'NOT'], ['!', 'NOT'], ['(', '('], [')', ')']];
const WORDS = { and: 'AND', or: 'OR', not: 'NOT', xor: 'XOR', nand: 'NAND', nor: 'NOR' };
const PREC = { EQ: 1, IMP: 2, XOR: 3, OR: 4, AND: 5, NAND: 6, NOR: 6 };
const SY = { AND: '∧', OR: '∨', XOR: '⊕', IMP: '→', EQ: '↔', NAND: '↑', NOR: '↓' };
const AP = { AND: (a, b) => a & b, OR: (a, b) => a | b, XOR: (a, b) => a ^ b, IMP: (a, b) => (1 - a) | b,
  EQ: (a, b) => 1 - (a ^ b), NAND: (a, b) => 1 - (a & b), NOR: (a, b) => 1 - (a | b) };

function parse(src) {
  const s = norm(src), t = [];
  let i = 0;
  while (i < s.length) {
    if (/\s/.test(s[i])) { i++; continue; }
    const m = OPS.find(([k]) => s.startsWith(k, i));
    if (m) { t.push({ t: m[1] }); i += m[0].length; continue; }
    const r = /^[A-Za-z_][A-Za-z0-9_]*/.exec(s.slice(i));
    if (r) { const w = WORDS[r[0].toLowerCase()]; t.push(w ? { t: w } : { t: 'VAR', v: r[0] }); i += r[0].length; continue; }
    if (s[i] === '0' || s[i] === '1') { t.push({ t: 'CONST', v: +s[i] }); i++; continue; }
    throw new Error(`"${s[i]}" belgisi tushunarsiz`);
  }
  if (!t.length) throw new Error('formula bo‘sh');
  let p = 0;
  const groups = [[]];
  const checkGroup = g => {
    if (g.length > 1 && g.some(o => o === 'NAND' || o === 'NOR'))
      throw new Error('↑ yoki ↓ boshqa amal bilan qavssiz aralashgan, qavs qo‘ying');
  };
  function unary() {
    const k = t[p++];
    if (!k) throw new Error('ifoda tugallanmagan, operand yetishmayapti');
    if (k.t === 'NOT') return { op: 'NOT', a: unary() };
    if (k.t === 'VAR') return { op: 'VAR', v: k.v };
    if (k.t === 'CONST') return { op: 'CONST', v: k.v };
    if (k.t === '(') {
      groups.push([]);
      const e = expr(1);
      if (!t[p] || t[p].t !== ')') throw new Error('")" yetishmayapti');
      p++;
      checkGroup(groups.pop());
      return e;
    }
    throw new Error('operand kutilgan joyda operator yoki ")" bor');
  }
  function expr(minP) {
    let left = unary();
    for (;;) {
      const k = t[p];
      if (!k || !(k.t in PREC) || PREC[k.t] < minP) break;
      p++;
      groups[groups.length - 1].push(k.t);
      const right = expr(k.t === 'IMP' ? PREC[k.t] : PREC[k.t] + 1);
      left = { op: k.t, a: left, b: right };
    }
    return left;
  }
  const e = expr(1);
  if (p < t.length) throw new Error(t[p].t === ')' ? 'ortiqcha ")" bor' : 'operator o‘rniga operand kelgan (amal belgisi qo‘yilmagan)');
  checkGroup(groups[0]);
  return e;
}
function ev(n, env) {
  if (n.op === 'VAR') return env[n.v];
  if (n.op === 'CONST') return n.v;
  if (n.op === 'NOT') return 1 - ev(n.a, env);
  return AP[n.op](ev(n.a, env), ev(n.b, env));
}
function show(n, env, top) {
  if (n.op === 'VAR') return env ? String(env[n.v]) : n.v;
  if (n.op === 'CONST') return String(n.v);
  if (n.op === 'NOT') return '¬' + show(n.a, env);
  const s = `${show(n.a, env)} ${SY[n.op]} ${show(n.b, env)}`;
  return top ? s : `(${s})`;
}

/* ===== 2. Hisoblash yadrosi ===== */
const pc = x => { let c = 0; for (; x; x &= x - 1) c++; return c; };
const mobius = f => { const a = f.slice(); for (let s = 1; s < a.length; s <<= 1) for (let i = 0; i < a.length; i++) if (i & s) a[i] ^= a[i ^ s]; return a; };

function compute(src) {
  const ast = parse(src), vs = new Set();
  (function w(n) { if (n.op === 'VAR') vs.add(n.v); else { if (n.a) w(n.a); if (n.b) w(n.b); } })(ast);
  const vars = [...vs].sort((a, b) => a.localeCompare(b, undefined, { numeric: true }));
  const n = vars.length;
  if (n > 6) throw new Error(`${n} ta o‘zgaruvchi bor, ko‘pi bilan 6 ta ruxsat etiladi`);
  const N = 1 << n;
  const env = i => Object.fromEntries(vars.map((v, k) => [v, (i >> (n - 1 - k)) & 1]));
  const tuple = i => vars.map((_, k) => (i >> (n - 1 - k)) & 1);
  const subs = [], seen = {};
  (function w(x) {
    if (x.a) w(x.a);
    if (x.b) w(x.b);
    if (x.op !== 'VAR' && x.op !== 'CONST') { const k = show(x); if (!seen[k]) { seen[k] = 1; subs.push(x); } }
  })(ast);
  const f = Array.from({ length: N }, (_, i) => ev(ast, env(i)));
  const mono = i => { const l = vars.filter((_, k) => (i >> (n - 1 - k)) & 1); return l.join(vars.every(v => v.length === 1) ? '' : '·'); };
  const cname = i => (i === 0 ? 'b' : `a(${mono(i)})`);

  const P0 = f[0] === 0, P1 = f[N - 1] === 1;
  const fstar = f.map((_, i) => 1 - f[N - 1 - i]);
  const S = fstar.every((v, i) => v === f[i]);
  const S2 = f.every((v, i) => v !== f[N - 1 - i]);
  const sBad = fstar.findIndex((v, i) => v !== f[i]);

  const c = Array(N).fill(0), steps = [];
  for (let i = 0; i < N; i++) {
    const known = []; let kx = 0;
    for (let s = i; ; s = (s - 1) & i) { if (s !== i) { known.push(s); kx ^= c[s]; } if (s === 0) break; }
    known.sort((a, b) => b - a);
    c[i] = f[i] ^ kx;
    steps.push({ i, known, v: f[i], a: c[i] });
  }
  const c2 = mobius(f);
  const jegSame = c.every((v, i) => v === c2[i]);
  const jegOk = f.every((v, j) => { let x = 0; for (let s = 0; s < N; s++) if ((s & j) === s) x ^= c[s]; return x === v; });
  const terms = c.map((v, i) => (v ? i : -1)).filter(i => i >= 0).sort((a, b) => pc(b) - pc(a) || b - a);
  const poly = terms.length ? terms.map(i => (i === 0 ? '1' : mono(i))).join(' + ') : '0';
  const nonlin = terms.filter(i => pc(i) >= 2);
  const L = nonlin.length === 0;

  let viol = null;
  for (let i = 0; i < N && !viol; i++) for (let b = 1; b < N && !viol; b <<= 1) if (!(i & b) && f[i] > f[i | b]) viol = [i, i | b];
  const M = !viol;
  let M2 = true;
  for (let i = 0; i < N; i++) for (let j = 0; j < N; j++) if ((i & j) === i && i !== j && f[i] > f[j]) M2 = false;

  return { ast, vars, n, N, env, tuple, subs, f, mono, cname, P0, P1, S, S2, fstar, sBad, c, c2, steps, poly, nonlin, L,
    viol, M, jegSame, jegOk, ok: jegSame && jegOk && S === S2 && M === M2,
    cls: [P0, P1, S, L, M] };
}
const CN = ['P₀', 'P₁', 'S', 'L', 'M'];
const analyzeSystem = srcs => srcs.map(compute);
const complete = rs => CN.map((_, k) => rs.some(r => !r.cls[k]));   // har ustunda "−" bormi
const isComplete = rs => complete(rs).every(Boolean);

/* ===== 3. Daftar shaklida chiqarish ===== */
const tup = a => '(' + a.join(',') + ')';
const vec = a => '{' + a.join('') + '}';
const tbl = (h, rows, cls = '') => `<div class="tw"><table class="${cls}"><tr>${h.map(x => `<th>${x}</th>`).join('')}</tr>${rows.map(r => `<tr>${r.map(x => `<td>${x}</td>`).join('')}</tr>`).join('')}</table></div>`;
const sec = (t, b) => `<section class="step"><h3>${t}</h3>${b}</section>`;
const Fn = k => 'f' + sub(k + 1);
const yes = (b, name, F) => `Demak ${F} formula ${name} sinfga tegishli${b ? '' : ' emas'}.`;

function render(rs) {
  let h = '';
  h += sec('O‘qilgan ko‘rinish (tekshiring)', rs.map((r, k) => `<p class="m">${Fn(k)} = ${show(r.ast, null, true)}</p>`).join('') +
    '<p class="hint">Agar bu ko‘rinish sizning formulangizga mos kelmasa, qavs qo‘yib qayta kiriting.</p>');
  h += sec('1-ish. O‘zgaruvchilar soni va qiymatlar to‘plamlari', rs.map((r, k) =>
    `<p>${Fn(k)}: o‘zgaruvchilar ${r.n ? r.vars.join(', ') : '(yo‘q)'}; n = ${r.n}, N = 2<sup>${r.n}</sup> = ${r.N}.</p>`).join(''));
  h += rs.map((r, k) => {
    const mid = r.subs.slice(0, -1).filter(x => r.ast.op !== 'VAR' && r.ast.op !== 'CONST' || true);
    const head = [...r.vars, ...(r.ast.op === 'VAR' || r.ast.op === 'CONST' ? [] : mid.map(x => show(x, null, true))), Fn(k)];
    const rows = Array.from({ length: r.N }, (_, i) => {
      const e = r.env(i);
      return [...r.tuple(i), ...(r.ast.op === 'VAR' || r.ast.op === 'CONST' ? [] : mid.map(x => ev(x, e))), `<b>${r.f[i]}</b>`];
    });
    return sec(`1.${k + 1}-ish. ${Fn(k)} = ${show(r.ast, null, true)} ning rostlik (chinlik) jadvali`,
      tbl(head, rows) + `<p><b>Xulosa:</b> ${Fn(k)} formulaning chinlik jadvali ${vec(r.f)}.</p>`);
  }).join('');
  h += sec('2-ish. P₀ sinfga tegishlilik (f(0,…,0) = 0 bo‘lsa tegishli)', rs.map((r, k) =>
    `<p>${k + 1}) ${Fn(k)}${tup(r.tuple(0))} = ${show(r.ast, r.env(0), true)} = <b>${r.f[0]}</b>. ${yes(r.P0, 'P₀', Fn(k))}</p>`).join(''));
  h += sec('3-ish. P₁ sinfga tegishlilik (f(1,…,1) = 1 bo‘lsa tegishli)', rs.map((r, k) =>
    `<p>${k + 1}) ${Fn(k)}${tup(r.tuple(r.N - 1))} = ${show(r.ast, r.env(r.N - 1), true)} = <b>${r.f[r.N - 1]}</b>. ${yes(r.P1, 'P₁', Fn(k))}</p>`).join(''));
  h += sec('4-ish. O‘z-o‘ziga ikki taraflama funksiyalar sinfi (S)',
    '<p class="hint">f*(α) = ¬f(ᾱ), bunda ᾱ — α ning inkori. f* = f bo‘lsa, funksiya S ga tegishli.</p>' +
    rs.map((r, k) => {
      const rows = Array.from({ length: r.N }, (_, i) => [tup(r.tuple(i)), r.f[i], r.f[r.N - 1 - i], r.fstar[i]]);
      const why = r.S ? `${Fn(k)}* = ${Fn(k)}.` : `masalan, α = ${tup(r.tuple(r.sBad))} da f* = ${r.fstar[r.sBad]}, f = ${r.f[r.sBad]}.`;
      return `<p>${k + 1}) ${Fn(k)}</p>` + tbl(['α', 'f(α)', 'f(ᾱ)', 'f*(α)'], rows) +
        `<p>${Fn(k)} = ${vec(r.f)}, ${Fn(k)}* = ${vec(r.fstar)}. Demak ${Fn(k)}* ${r.S ? '=' : '≠'} ${Fn(k)}, ${why} ${yes(r.S, 'S', Fn(k))}</p>` +
        `<p class="hint">Tekshiruv: f(α) ≠ f(ᾱ) sharti barcha α uchun ${r.S2 ? 'bajariladi' : 'bajarilmaydi'}.</p>`;
    }).join(''));
  h += sec('5-ish. Chiziqlilikka tekshirish (L)',
    '<p class="hint">Jegalkin ko‘phadi noma‘lum koeffitsiyentlar usuli bilan topiladi (qo‘shish — mod 2). Koeffitsiyentlar qiymatlar to‘plami tartibida topiladi.</p>' +
    rs.map((r, k) => {
      const lines = r.steps.map(s => {
        const names = [r.cname(s.i), ...s.known.map(r.cname)].join(' + ');
        const vals = [r.cname(s.i), ...s.known.map(j => r.c[j])].join(' + ');
        return `<li>f${tup(r.tuple(s.i))} = ${s.v} = ${names} = ${vals} ⇒ ${r.cname(s.i)} = <b>${s.a}</b></li>`;
      }).join('');
      return `<p>${k + 1}) ${Fn(k)} = ${vec(r.f)}</p><ul class="eq">${lines}</ul>` +
        `<p>Bundan ${Fn(k)} = <span class="m">${r.poly}</span>. ` +
        (r.L ? `Ko‘paytma hadlari yo‘q. ${yes(true, 'L (chiziqli funksiyalar)', Fn(k))}` :
          `Ko‘paytma hadlari bor (${r.nonlin.map(i => r.mono(i)).join(', ')}). <b>${Fn(k)} chiziqli emas.</b>`) + '</p>' +
        `<p class="hint">Tekshiruv: Möbius (uchburchak) usuli ${r.jegSame ? 'bir xil ko‘phad beradi' : '<b class="bad">boshqa natija berdi</b>'}; ko‘phad barcha ${r.N} qatorda ${r.jegOk ? 'vektorga mos' : '<b class="bad">vektorga mos emas</b>'}.</p>`;
    }).join(''));
  h += sec('6-ish. Monotonlikka tekshirish (M)',
    '<p class="hint">α ≺ β: α ning har bir koordinatasi β nikidan oshmaydi va α ≠ β. f(α) &gt; f(β) bo‘lsa, funksiya monoton emas.</p>' +
    rs.map((r, k) => `<p>${k + 1}) ` + (r.viol
      ? `${tup(r.tuple(r.viol[0]))} ≺ ${tup(r.tuple(r.viol[1]))} va ${Fn(k)}${tup(r.tuple(r.viol[0]))} = ${r.f[r.viol[0]]} &gt; ${Fn(k)}${tup(r.tuple(r.viol[1]))} = ${r.f[r.viol[1]]}. Demak ${Fn(k)} monoton emas.`
      : `barcha α ≺ β juftliklarda f(α) ≤ f(β). ${yes(true, 'M (monoton funksiyalar)', Fn(k))}`) + '</p>').join(''));
  const miss = complete(rs);
  const rows = rs.map((r, k) => [`<b>${Fn(k)}</b>`, ...r.cls.map(b => `<span class="${b ? 'pl' : 'mi'}">${b ? '+' : '−'}</span>`)]);
  const full = CN.filter((_, k) => !miss[k]);
  h += sec('7-ish. Post jadvali', tbl(['', ...CN], rows, 'post') +
    (full.length
      ? `<p class="res no"><b>Xulosa:</b> ${full.join(', ')} ustun${full.length > 1 ? 'larida' : 'ida'} barcha belgilar “+”. Demak F = {${rs.map((_, k) => Fn(k)).join(', ')}} sistema ${full.join(' va ')} maksimal funksional yopiq sinfning qism to‘plami. Post teoremasiga ko‘ra <b>berilgan funksiyalar sistemasi to‘liq emas</b>.</p>`
      : `<p class="res yes"><b>Xulosa:</b> jadvalning har bir ustunida kamida bitta “−” bor. Post teoremasiga ko‘ra <b>berilgan funksiyalar sistemasi to‘liq</b>.</p>`));
  const allOk = rs.every(r => r.ok);
  h += `<p class="hint">Ichki tekshiruv: Jegalkin ko‘phadi ikki usulda, S sinfi ikki shart bilan, M sinfi ikki usulda tekshirildi, natijalar ${allOk ? 'mos keldi ✓' : '<b class="bad">MOS KELMADI, natijaga ishonmang</b>'}.</p>`;
  return h;
}

if (typeof module !== 'undefined') module.exports = { parse, compute, analyzeSystem, isComplete, complete, render };

/* ===== 4. Interfeys ===== */
if (typeof document !== 'undefined') {
  const $ = s => document.querySelector(s);
  const box = $('#rows'), out = $('#out');
  let last = null;
  const names = () => [...box.children].forEach((d, k) => { d.querySelector('.lb').textContent = Fn(k) + ' ='; });
  function addRow(v = '') {
    const d = document.createElement('div');
    d.className = 'row';
    d.innerHTML = '<span class="lb"></span><input type="text" spellcheck="false" autocomplete="off" placeholder="(x -> y) | ~z" aria-label="Formula"><button type="button" class="ic" aria-label="Formulani o‘chirish">×</button>';
    const inp = d.querySelector('input');
    inp.value = v;
    inp.addEventListener('focus', () => { last = inp; });
    inp.addEventListener('keydown', e => { if (e.key === 'Enter') solve(); });
    d.querySelector('.ic').addEventListener('click', () => {
      if (box.children.length > 1) { d.remove(); last = null; names(); } else { inp.value = ''; inp.focus(); }
    });
    box.appendChild(d); names();
    return inp;
  }
  function insert(txt) {
    const inp = last || box.querySelector('input');
    inp.focus();
    const a = inp.selectionStart, b = inp.selectionEnd, v = inp.value;
    if (txt === 'BS') {
      const from = a === b ? Math.max(0, a - 1) : a;
      inp.value = v.slice(0, from) + v.slice(b); inp.setSelectionRange(from, from);
    } else { inp.value = v.slice(0, a) + txt + v.slice(b); inp.setSelectionRange(a + txt.length, a + txt.length); }
  }
  function solve() {
    const items = [...box.querySelectorAll('input')].map(i => i.value.trim()).filter(Boolean);
    $('#printBtn').hidden = true;
    if (!items.length) { out.innerHTML = '<p class="err">Kamida bitta formula kiriting.</p>'; return; }
    const rs = [], errs = [];
    items.forEach((s, k) => { try { rs.push(compute(s)); } catch (e) { errs.push(`${Fn(k)} = ${esc(s)}: ${esc(e.message)}`); } });
    if (errs.length) { out.innerHTML = '<div class="err"><b>Formulani o‘qib bo‘lmadi.</b><ul>' + errs.map(x => `<li>${x}</li>`).join('') + '</ul></div>'; return; }
    out.innerHTML = render(rs);
    $('#printBtn').hidden = false;
    out.scrollIntoView({ behavior: 'smooth', block: 'start' });
  }
  [1, 2, 3].forEach(() => addRow());
  $('#pad').addEventListener('mousedown', e => e.preventDefault());
  $('#pad').addEventListener('click', e => { const b = e.target.closest('button'); if (b) insert(b.dataset.i); });
  $('#addBtn').addEventListener('click', () => addRow().focus());
  $('#solveBtn').addEventListener('click', solve);
  $('#clearBtn').addEventListener('click', () => { box.innerHTML = ''; [1, 2, 3].forEach(() => addRow()); out.innerHTML = ''; $('#printBtn').hidden = true; });
  $('#printBtn').addEventListener('click', () => window.print());
  document.querySelectorAll('[data-tab]').forEach(b => b.addEventListener('click', () => {
    document.querySelectorAll('[data-tab]').forEach(x => x.setAttribute('aria-pressed', x === b));
    $('#tab-calc').hidden = b.dataset.tab !== 'calc';
    $('#tab-theory').hidden = b.dataset.tab !== 'theory';
  }));
}