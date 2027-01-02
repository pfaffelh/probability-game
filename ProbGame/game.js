// The probability game. Each `.pg-level` (from the directives of ProbGame/Level.lean) is a board, a
// circuit of gates and Bernoulli trials (`::::circuit`), a board to fill in, or a quiz, and then a
// proof in Lean, checked line by line through the bridge (server/bridge.py); or a proof alone
// (`::::leanonly`). Masses on a board are polynomials in p with exact fractions, the same for every p;
// the picture draws them for an example p. A world page shows one level at a time, with a dot per
// level above it; progress is kept in the browser.
(function () {
  'use strict'

  // (until the stage is built, the page Verso wrote is not shown: else it flashes for a moment, all the
  // texts of the levels one under the other, on each world clicked; the user. At most 3 s, should
  // something fail)
  document.documentElement.classList.add('pg-boot')
  const booted = () => document.documentElement.classList.remove('pg-boot')
  setTimeout(booted, 3000)

  // ---------------------------------------------------------------- language

  // English, unless the player chose German with the switch EN | DE (not the browser's language).
  let LANG = 'en'
  try { LANG = (['pg:lang', 'home:lang', 'pg:lang', 'fg:lang', 'ag:lang', 'nng:lang'].map(k => localStorage.getItem(k)).find(v => v === 'de' || v === 'en') ?? ((navigator.language || '').toLowerCase().startsWith('de') ? 'de' : 'en')) } catch {}
  // (the width of the inventory column beside the proof, as the player dragged the line; the user)
  try { const w = localStorage.getItem('pg:sidew'); if (w) document.documentElement.style.setProperty('--pg-sidew', w + 'px') } catch {}
  // Progress is kept in the browser under the address of a world and the name of a level (`levelId`),
  // since 2026-12-20; until then under the number of the level, which moved whenever a level was put in
  // before it, with a migration each time. Those are gone; the last one (`moveKeys`) names what it finds.
  // (the world Bool was at /Circuits/ until then: its progress moves along)
  try {
    const o = '/Circuits/', n = '/Bool/'
    for (const k of Object.keys(localStorage)) {
      if (!k.startsWith('pg:')) continue
      const v = localStorage.getItem(k)
      if (!k.includes(o) && !(k.startsWith('pg:last:') && v?.includes(o))) continue
      localStorage.removeItem(k)
      localStorage.setItem(k.split(o).join(n), k.startsWith('pg:last:') ? v.split(o).join(n) : v)
    }
  } catch {}
  const DE = {     Undo: 'Zurück', 'Add a gate': 'Baustein hinzufügen', Gate: 'Baustein', 'Start over': 'Neu anfangen',
    Target: 'Ziel',
    
    
    'Level {i} of {n}': 'Level {i} von {n}', 
    
    
    
    
    
    
    '(only an example; the masses hold for every p)': '(nur ein Beispiel; die Massen gelten für jedes p)', '(only an example; the masses hold for every q)': '(nur ein Beispiel; die Massen gelten für jedes q)', 'Drag to change the width of the inventory': 'Ziehen ändert die Breite des Inventars',
  }
  // a screen large enough for the stage's two columns (as in game.css)
  // (the last world of the game: its last level ends the game, with a big 🎉)
  const FINAL_WORLD = 'ProbGame.Worlds.10-Hypergeometric'
  const WIDE = window.matchMedia('(min-width: 761px) and (min-height: 501px)')
  const tr = (s, vars = {}) => (LANG === 'de' ? DE[s] ?? s : s).replace(/\{(\w+)\}/g, (_, k) => vars[k])
  const applyLang = () => {
    document.documentElement.classList.toggle('pg-de', LANG === 'de')
    document.documentElement.lang = LANG
  }
  // Headings of the site, which come from Verso.
  const DE_TITLES = {
    'The Probability Game': 'Das Wahrscheinlichkeits\u00ADspiel',  // (a soft hyphen, for phones)
    'Discrete': 'Diskret', 'Uniform': 'Gleichverteilung', 'Hypergeometric': 'Hypergeometrisch', 'Lexicon': 'Lexikon', 'Table of Contents': 'Inhalt', 'Contents': 'Inhalt',
  }
  function translatePage() {
    const walk = document.createTreeWalker(document.body, NodeFilter.SHOW_TEXT)
    for (let n = walk.nextNode(); n; n = walk.nextNode()) {
      if (n.parentElement?.closest('.pg-level, .pg-lang')) continue
      if (LANG === 'de')
        for (const [en, de] of Object.entries(DE_TITLES)) if (n.nodeValue.includes(en)) n.nodeValue = n.nodeValue.replace(en, de)
    }
    if (LANG === 'de') {
      for (const [en, de] of Object.entries(DE_TITLES)) document.title = document.title.replace(en, de.replace('\u00AD', ''))
      document.querySelectorAll('input[placeholder="Search..."]').forEach(i => { i.placeholder = 'Suchen …' })
    }
  }
  // The switch in the header: EN | DE. Changing the language reloads the page; progress is kept.
  // The die top left, the mark of the whole site: back to the start page with all games (the user,
  // 2026-12-16). In the place of Verso's logo; on a phone, where Verso hides that place, after the menu.
  function homeButton() {
    // (and the title of the game: back to its front page, the progress stays, the user)
    const title = document.querySelector('header .header-title')
    if (title) title.title = LANG === 'de' ? 'Zurück zum Anfang dieses Spiels. Dein Spielstand bleibt erhalten.' : 'Back to the start of this game. Your progress is kept.'
    const spot = document.querySelector('header .header-logo-wrapper')
    if (!spot || spot.querySelector('.pg-home')) return
    const a = document.createElement('a')
    a.className = 'pg-home'; a.href = '/'
    a.title = LANG === 'de' ? 'Alle Spiele. Dein Spielstand bleibt erhalten.' : 'All games. Your progress is kept.'
    a.setAttribute('aria-label', a.title)
    a.innerHTML = '<svg viewBox="0 0 64 64" aria-hidden="true"><rect x="4" y="4" width="56" height="56" rx="12" fill="#f6f7fa" stroke="#2b3a55" stroke-width="4"/>'
      + '<g fill="#2b3a55"><circle cx="19" cy="19" r="6"/><circle cx="45" cy="19" r="6"/><circle cx="32" cy="32" r="6"/><circle cx="19" cy="45" r="6"/><circle cx="45" cy="45" r="6"/></g></svg>'
    spot.append(a)
  }
  function languageSwitch() {
    const header = document.querySelector('header')
    if (!header || header.querySelector('.pg-langs')) return
    const box = el('div', 'pg-langs')
    for (const l of ['en', 'de']) {
      const b = el('button', 'pg-langbtn' + (LANG === l ? ' pg-current' : ''), l.toUpperCase())
      b.type = 'button'
      b.setAttribute('aria-pressed', l === LANG)
      b.addEventListener('click', () => {
        if (l === LANG) return
        try { for (const k of ['home:lang', 'pg:lang', 'fg:lang', 'ag:lang', 'nng:lang']) localStorage.setItem(k, l) } catch {}
        location.reload()
      })
      box.append(b)
    }
    header.append(box)
  }

  const el = (tag, cls, text) => {
    const e = document.createElement(tag)
    if (cls) e.className = cls
    if (text !== undefined) e.textContent = text
    return e
  }
  // A choice in a bubble taken at press and release, not at click: a click is lost when, between press and
  // release, the page moves (a tip closes, the input loses focus) or is drawn anew. The press keeps the focus
  // in the input; a release more than a few pixels away (a scroll) takes nothing; Enter or Space still works.
  const onTap = (b, f) => {
    let last = 0
    const fire = ev => { last = Date.now(); f(ev) }
    b.addEventListener('mousedown', e => e.preventDefault())
    b.addEventListener('pointerdown', e => {
      if (e.button !== 0 || b.disabled) return
      e.preventDefault()
      const x = e.clientX, y = e.clientY
      const off = () => { document.removeEventListener('pointerup', up, true); document.removeEventListener('pointercancel', off, true) }
      const up = ev => { off(); if (Math.hypot(ev.clientX - x, ev.clientY - y) < 16) fire(ev) }
      document.addEventListener('pointerup', up, true); document.addEventListener('pointercancel', off, true)
    })
    // (a click that press and release did not take, as when the browser took the touch for a scroll or
    // the pointer moved a bit: taken all the same; one that they took just now is not taken twice)
    b.addEventListener('click', e => { if (e.detail === 0 || Date.now() - last > 700) fire(e); else e.stopPropagation() })
  }
  const svg = (tag, attrs = {}, text) => {
    const e = document.createElementNS('http://www.w3.org/2000/svg', tag)
    for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, v)
    if (text !== undefined) e.textContent = text
    return e
  }

  // ---------------------------------------------------------------- Lean

  // A backend with Lean (server/bridge.py, with the journal's Journal.Notes.RandDoUnbundled as base): on a server,
  // `/lean` next to the site; on a local page `?backend=http://127.0.0.1:8091` in the address (kept;
  // `?backend=` switches it off). It checks the proofs line by line.
  // (only on a local page: on the public site a link with ?backend= would send a visitor's proofs to
  // another server, or switch Lean off, for good; review 2026-12-19)
  let BACKEND = (() => {
    const local = !/^https?:$/.test(location.protocol) || /^(localhost|127\.0\.0\.1|\[::1\])$/.test(location.hostname)
    // (the bridge beside the site: /pg/lean/ for the game at /pg/, else /lean/)
    const served = local ? null : location.origin + (location.pathname.startsWith('/pg/') ? '/pg/lean' : '/lean')
    if (!local) return served
    try {
      const q = new URLSearchParams(location.search).get('backend')
      if (q !== null) localStorage.setItem('pg:backend', q)
      return localStorage.getItem('pg:backend') || null
    } catch { return null }
  })()

  // ---------------------------------------------------------------- exact fractions

  const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a))
  class Q {
    constructor(n, d = 1) {
      if (d < 0) { n = -n; d = -d }
      const g = gcd(n, d) || 1
      this.n = n / g; this.d = d / g
    }
    add(o) { return new Q(this.n * o.d + o.n * this.d, this.d * o.d) }
    get zero() { return this.n === 0 }
    get value() { return this.n / this.d }
    toString() { return this.d === 1 ? String(this.n) : `${this.n}/${this.d}` }
  }
  const neg = q => new Q(-q.n, q.d)

  // A mass: a polynomial in p (and q, for a second Bernoulli trial Ber q) with exact fractions as
  // coefficients, the same for every p and q; two masses are equal for every p and q exactly when
  // their coefficients are. Its terms: 'i,j' for p^i q^j; from an array, the coefficients of 1, p, p², …
  class Poly {
    constructor(c) {
      this.t = new Map()
      if (c instanceof Map) { for (const [k, v] of c) if (!v.zero) this.t.set(k, v) }
      else c.forEach((v, i) => { if (!v.zero) this.t.set(`${i},0`, v) })
    }
    get hasQ() { return [...this.t.keys()].some(k => !k.endsWith(',0')) }
    // (the coefficients in p, for a mass without q)
    get c() {
      const n = Math.max(-1, ...[...this.t.keys()].map(k => Number(k.split(',')[0])))
      return Array.from({ length: n + 1 }, (_, i) => this.t.get(`${i},0`) ?? new Q(0))
    }
    plain() { return new Poly(this.t) }
    add(o) { const m = new Map(this.t); for (const [k, v] of o.t) m.set(k, (m.get(k) ?? new Q(0)).add(v)); return new Poly(m) }
    neg() { return new Poly(new Map([...this.t].map(([k, v]) => [k, neg(v)]))) }
    sub(o) { return this.add(o.neg()) }
    mul(o) {
      const m = new Map()
      for (const [a, x] of this.t) for (const [b, y] of o.t) {
        const [i, j] = a.split(',').map(Number), [k, l] = b.split(',').map(Number), key = `${i + k},${j + l}`
        m.set(key, (m.get(key) ?? new Q(0)).add(new Q(x.n * y.n, x.d * y.d)))
      }
      return new Poly(m)
    }
    eq(o) { return this.sub(o).zero }
    get zero() { return this.t.size === 0 }
    value(p, q = QV) { let s = 0; for (const [k, v] of this.t) { const [i, j] = k.split(',').map(Number); s += v.value * p ** i * q ** j } return s }
    toString() { return this.text ?? showPoly(this) }
  }
  const SUP = n => (n === 1 ? '' : String(n).replace(/\d/g, d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]))
  // a mass in lines, one summand a line (the sign in front of the summand), and their distance
  const massLines = s => {
    const out = []; let d = 0, cur = ''
    for (let i = 0; i < s.length; i++) {
      const ch = s[i]
      if (ch === '(') d++; else if (ch === ')') d--
      // (a summand begins at a sign outside brackets)
      if (d === 0 && ch === ' ' && (s[i + 1] === '+' || s[i + 1] === '−') && s[i + 2] === ' ' && cur.trim()) { out.push(cur.trim()); cur = '' }
      cur += ch
    }
    if (cur.trim()) out.push(cur.trim())
    return out
  }
  const MASS_LH = 14
  const showQ = q => String(q).replace('-', '−')
  // c·p^i·(1 − p)^j, when the mass is of this form (as in the binomial masses); else as a sum
  function showPolyPQ(m) {
    const mono = (k, q) => {
      const [i, j] = k.split(',').map(Number), a = new Q(Math.abs(q.n), q.d), vars = `${i ? 'p' + SUP(i) : ''}${j ? 'q' + SUP(j) : ''}`
      return vars ? `${a.n === a.d ? '' : a.d === 1 ? String(a) : a + '·'}${vars}` : String(a)
    }
    const terms = t => [...t].sort(([a], [b]) => { const [i, j] = a.split(',').map(Number), [k, l] = b.split(',').map(Number); return (i + j) - (k + l) || k - i || l - j })
    const sum = t => terms(t).reduce((out, [k, q]) => out ? `${out} ${q.n < 0 ? '−' : '+'} ${mono(k, q)}` : (q.n < 0 ? '−' : '') + mono(k, q), '')
    const r = ONE.sub(m)
    if (m.t.size > 1 && r.t.size === 1) return `1 − ${sum(r.t)}`
    return sum(m.t)
  }
  function showPoly(m) {
    if (m.zero) return '0'
    if (m.hasQ) return showPolyPQ(m)
    if (m.c.length === 1) return showQ(m.c[0])
    let i = 0; while (m.c[i].zero) i++
    let r = new Poly(m.c.slice(i)), j = 0
    // divide by 1 − p while 1 is a root
    while (r.c.length > 1 && r.c.reduce((s, q) => s.add(q), new Q(0)).zero) {
      const d = r.c.length - 1, b = Array(d)
      b[d - 1] = r.c[d]
      for (let k = d - 1; k >= 1; k--) b[k - 1] = r.c[k].add(b[k])
      r = new Poly(b).neg(); j++
    }
    if (j > 0 && r.c.length === 1) {
      const c = r.c[0], cs = c.n === c.d ? '' : c.n === -c.d ? '−' : showQ(c)
      return `${cs}${i ? 'p' + SUP(i) : ''}${j === 1 && !i && !cs ? '1 − p' : `(1 − p)${SUP(j)}`}`
    }
    let out = ''
    m.c.forEach((q, k) => {
      if (q.zero) return
      const a = new Q(Math.abs(q.n), q.d), sign = q.n < 0 ? '−' : '+'
      const body = k === 0 ? String(a) : `${a.n === a.d ? '' : a.d === 1 ? String(a) : a + '·'}p${SUP(k)}`
      out += out ? ` ${sign} ${body}` : (sign === '−' ? '−' : '') + body
    })
    return out
  }
  // `p`, `1-p`, `p^2`, `2p(1-p)`, `(1-p)^2`, `1/2`, `3p^2-2p^3`; shown as written
  function parsePoly(str) {
    const r = parsePoly1(str)
    r.text = str.replace(/\s/g, '').replace(/\^(\d+)/g, (_, n) => SUP(Number(n))).replace(/\*/g, '·')
      .replace(/(?<=[\dpq)²³⁴⁵⁶⁷⁸⁹])-/g, ' − ').replace(/\+/g, ' + ').replace(/-/g, '−')
    return r
  }
  function parsePoly1(str) {
    const t = str.replace(/\s/g, '').match(/\d+|[pq+\-*/^()]/g) ?? []
    let i = 0
    const peek = () => t[i], take = () => t[i++]
    const expr = () => {
      let r = term()
      while (peek() === '+' || peek() === '-') r = take() === '+' ? r.add(term()) : r.sub(term())
      return r
    }
    const term = () => {
      let r = factor()
      for (;;) {
        if (peek() === '*') { take(); r = r.mul(factor()) }
        else if (peek() === '/') { take(); const d = factor(); r = r.mul(new Poly([new Q(d.c[0].d, d.c[0].n)])) }
        else if (peek() !== undefined && /^(\d+|p|q|\()$/.test(peek())) r = r.mul(factor())
        else return r
      }
    }
    const factor = () => {
      if (peek() === '-') { take(); return factor().neg() }
      let b
      const x = take()
      if (x === 'p') b = new Poly([new Q(0), new Q(1)])
      else if (x === 'q') b = new Poly(new Map([['0,1', new Q(1)]]))
      else if (x === '(') { b = expr(); take() }
      else b = new Poly([new Q(Number(x))])
      if (peek() === '^') { take(); const n = Number(take()); let r = ONE; for (let k = 0; k < n; k++) r = r.mul(b); b = r }
      return b
    }
    return expr()
  }
  const ONE = new Poly([new Q(1)]), ZERO = new Poly([])
  const complement = m => ONE.sub(m)
  // the example p of the picture
  let P = 0.3
  try { P = Number(localStorage.getItem('pg:p') ?? 0.3) || 0.3 } catch {}
  // (and the example q, for a board with a trial Ber q)
  let QV = 0.6
  try { QV = Number(localStorage.getItem('pg:q') ?? 0.6) || 0.6 } catch {}

  // ---------------------------------------------------------------- distributions

  // A distribution: a space and the masses of its points (keys: 'true'/'false', or numbers as text).
  function parseDist(spec) {
    const w = spec.trim().split(/\s+/)
    if (w[0] === 'bernoulli') { const m = parsePoly(w[1]); return { space: 'bool', mass: new Map([['true', m], ['false', complement(m)]]) } }
    if (w[0] === 'pure') return { space: /^-?\d+$/.test(w[1]) ? 'nat' : 'bool', mass: new Map([[w[1], ONE]]) }
    return { space: w[0], mass: new Map(w.slice(1).map(x => { const [k, q] = x.split(':'); return [k, parsePoly(q)] })) }
  }
  const sameDist = (a, b) => {
    if (a.space !== b.space) return false
    const keys = new Set([...a.mass.keys(), ...b.mass.keys()])
    return [...keys].every(k => (a.mass.get(k) ?? ZERO).eq(b.mass.get(k) ?? ZERO))
  }
  // the points shown on the axis: a coin always shows both sides, false left and true right (as 0
  // and 1 on the numbers, so that renaming moves nothing sideways); numbers in their order
  const axis = (space, keys) => space === 'bool' ? ['false', 'true']
    : [...new Set(keys)].sort((x, y) => Number(x) - Number(y))
  const spaceName = s => ({ bool: 'Bool', nat: 'ℕ', int: 'ℤ' })[s]



  // ---------------------------------------------------------------- the coin

  // A coin with its two faces, true (gold) and false (silver); after a move such as toNat, a token
  // with a number. `pose` puts it at (x, y), squashed across to sx while it turns over (a turn: sx from
  // 1 to -1, the face changing halfway), with the face v, and scaled.
  const COIN_R = 26
  function coin(v, r = COIN_R) {
    const g = svg('g', { class: 'pg-coin' }), body = svg('g')
    body.append(svg('circle', { class: 'pg-coin-face', r }), svg('circle', { class: 'pg-coin-rim', r: r * 0.8 }),
      svg('text', { class: 'pg-coin-text', 'text-anchor': 'middle', 'dominant-baseline': 'central' }))
    g.append(body); g.dataset.r = r; pose(g, 0, 0, 1, v)
    return g
  }
  function pose(g, x, y, sx = 1, v, scale = 1) {
    g.setAttribute('transform', `translate(${x} ${y}) scale(${scale})`)
    g.firstChild.setAttribute('transform', `scale(${Math.max(0.03, Math.abs(sx))} 1)`)
    if (v === undefined) return
    // the faces bear T and F, as heads and tails; a token its number
    const t = String(v), face = { true: 'T', false: 'F' }[t] ?? t, text = g.firstChild.lastChild
    g.setAttribute('class', 'pg-coin ' + ({ true: 'pg-coin-true', false: 'pg-coin-false', '?': 'pg-coin-q' }[t] ?? 'pg-coin-num'))
    text.textContent = face
    text.setAttribute('font-size', Math.round(Number(g.dataset.r) * (face.length === 1 ? 0.95 : face.length === 2 ? 0.7 : 0.5)))
  }


  // ---------------------------------------------------------------- circuits

  // a Lean argument, in brackets unless it is a word
  const arg = e => (/^\w+$/.test(e) ? e : `(${e})`)

  // A circuit, as the proofs of the IPM: the inputs above (a coin for each), gates that are dragged
  // onto the board from the side (or tapped there), wires from an output (below a block) to an input
  // (above one), and the output below. A wire is made by tapping an output and then an input (or
  // the other way round), or by dragging from one to the other; tapping a wire or a gate offers ✕,
  // and a gate dragged onto the bin is gone. Without coins the target is a truth table (a row for each
  // value of the inputs; tapping a row shows its coins on the board), with coins (`coin p` at each
  // input) it is the distribution of the output: the mass of a row is the product of the masses of
  // its inputs, and the mass at true is the sum over the rows where the output is true.
  const GATES = {
    not: { n: 1, f: ([a]) => !a, lean: ([a]) => `!${arg(a)}`, sym: '¬', label: 'not' },
    and: { n: 2, f: ([a, b]) => a && b, lean: ([a, b]) => `${arg(a)} && ${arg(b)}`, sym: '∧', label: 'and' },
    or: { n: 2, f: ([a, b]) => a || b, lean: ([a, b]) => `${arg(a)} || ${arg(b)}`, sym: '∨', label: 'or' },
    // counting: a coin becomes a number, numbers are added (wires of numbers are blue)
    toNat: { n: 1, ins: ['bool'], out: 'nat', f: ([a]) => (a ? 1 : 0), lean: ([a]) => `${arg(a)}.toNat`, sym: '#', label: 'toNat' },
    plus: { n: 2, ins: ['nat', 'nat'], out: 'nat', f: ([a, b]) => a + b, lean: ([a, b]) => `${a} + ${b}`, sym: '+', label: 'plus' },
  }
  // the four maps Bool → Bool (the boards with P.map f)
  const MAPS = {
    id: { f: v => v, label: 'id' },
    not: { f: v => !v, label: 'not' },
    true: { f: () => true, label: 'always T' },
    false: { f: () => false, label: 'always F' },
  }
  // a map Bool → Bool as a small picture in a box at (x, y) of width w, height h: F and T above,
  // F and T below, a line from each value to its image (not: crossed)
  function mapGlyph(m, x, y, w, h) {
    const g = svg('g', { class: 'pg-mapglyph' }), xs = [x + w * 0.3, x + w * 0.7], y1 = y + h * 0.22, y2 = y + h * 0.78
    if (m) for (const v of [false, true]) g.append(svg('line', { x1: xs[+v], y1, x2: xs[+MAPS[m].f(v)], y2 }))
    for (const yy of [y1, y2]) for (const v of [false, true]) g.append(svg('circle', { class: v ? 'pg-mapdot-t' : 'pg-mapdot-f', cx: xs[+v], cy: yy, r: Math.max(2.5, h * 0.09) }))
    return g
  }
  // the kind of what a port carries: a coin (bool) or a number (nat); the output takes either
  const gateIn = (kind, i) => (GATES[kind].ins?.[i] === 'nat' ? 'nat' : 'bool')
  const gateOut = kind => GATES[kind].out ?? 'bool'
  Object.assign(DE, {
    'and': 'und', 'or': 'oder', 'plus': 'plus',
    'A number does not fit into an input for a trial.': 'Eine Zahl passt nicht in einen Eingang für einen Bernoulli-Versuch.', 'A trial does not fit into an input for a number (first toNat).': 'Ein Bernoulli-Versuch passt nicht in einen Eingang für eine Zahl (erst toNat).', 'Output': 'Ausgang', 'Gates': 'Bausteine',
    'An input of a gate is still open.': 'Ein Eingang eines Bausteins ist noch offen.',
    '{k} of {n} rows are right.': '{k} von {n} Zeilen stimmen.', 
    
    'That would go round in a circle.': 'Das ginge im Kreis.', 'always T': 'immer T', 'always F': 'immer F',
            'value': 'Wert',
    'The trial {y} can only depend on the trials drawn before it.': 'Der Versuch {y} kann nur von Versuchen abhängen, die vor ihm gezogen werden.',
    'Wire the trial {y}: which trial it is depends on a wire into it, from a trial above or a gate.': 'Verdrahte den Versuch {y}: welcher Versuch es ist, hängt von einem Draht in ihn hinein ab, von einem Versuch oben oder einem Baustein.',
    
    'Now tap where it goes: a gate, or Output.': 'Tippe jetzt an, wohin es geht: einen Baustein oder den Ausgang.',
    'Now tap where it comes from: a trial above, or a gate.': 'Tippe jetzt an, woher es kommt: einen Versuch oben oder einen Baustein.',
    
    'Wire {g}: tap a trial above (or a gate), then {g}. Wires run from a dot ● down to a circle ○.': 'Verdrahte {g}: tippe einen Versuch oben (oder einen Baustein) an, dann {g}. Drähte laufen von einem Punkt ● nach unten zu einem Kreis ○.',
    

    'Task: build a circuit whose output has the distribution of the target.': 'Aufgabe: Bau eine Schaltung, deren Ausgang die Verteilung des Ziels hat.',
    'Drag the trial into a field, T or F.': 'Zieh den Versuch in ein Feld, T oder F.', 'Fill {y}: drag a trial into the field T and one into F (or tap a field).': 'Füll {y}: zieh einen Versuch ins Feld T und einen ins Feld F (oder tippe ein Feld an).',
  })
  // the bin: one for the page, shown while a gate is dragged
  const trashCan = () => document.querySelector('body > .pg-bin') ?? document.body.appendChild(el('div', 'pg-bin', '🗑'))
  const CW = 480, CH = 620, GW = 112, GH2 = 60
  // (a coin that waits: a bind box, its two fields hold the coins for true and for false)
  const CTLW = 160, CTLH = 104
  // the distributions a field of a waiting coin can take, and their picture: a small histogram (false,
  // true, for the p of the picture) and the name
  // (in Discrete there are no coins yet: the first draw is from P, with mass p at true, as on the
  // board of map_bool; no Ber (σ p) among the blocks)
  const MU_PAGE = (() => { try { return /\/Discrete\/?$/.test(location.pathname) } catch { return false } })()
  const DISTS = MU_PAGE ? ['p', '1', '0'] : ['p', '1-p', '1', '0']
  const distName = c => c === 'p' ? (MU_PAGE ? 'P' : 'Ber p') : c === '1-p' ? (MU_PAGE ? 'P.map not' : 'Ber (σ p)') : c === 'q' ? 'Ber q' : c === '1-q' ? 'Ber (σ q)' : c === '0' ? 'dirac false' : c === '1' ? 'dirac true' : `Ber (${c})`
  function distGlyph(c, x0, y0, w, h) {
    const g = svg('g', { class: 'pg-dglyph' })
    if (c === null || c === undefined) { g.append(svg('text', { class: 'pg-cfield pg-cfield-empty', x: x0 + w / 2, y: y0 + h / 2 + 4, 'text-anchor': 'middle' }, '?')); return g }
    const t = parsePoly(c).value(P), base = y0 + h - 13, hh = h - 18, bw = 9
    g.append(svg('line', { class: 'pg-dbase', x1: x0 + w / 2 - 16, y1: base, x2: x0 + w / 2 + 16, y2: base }))
    ;[[1 - t, -8, 'f'], [t, 8, 't']].forEach(([m, dx, k]) => g.append(svg('rect', { class: 'pg-dbar pg-dbar-' + k, x: x0 + w / 2 + dx - bw / 2, y: base - m * hh, width: bw, height: Math.max(0.5, m * hh) })))
    g.append(svg('text', { class: 'pg-cfield', x: x0 + w / 2, y: y0 + h - 3, 'text-anchor': 'middle' }, distName(c)))
    return g
  }
  // a gate as it lies on the board (box, sign, name, its inputs above, its output below), for the
  // buttons beside the board, the ＋ list and the gate being dragged
  const gateIcon = kind => {
    if (kind.startsWith('dist:')) {
      const c = kind.slice(5), s = svg('svg', { viewBox: '0 0 72 50', class: 'pg-gate-icon pg-map-icon pg-dist-icon' })
      s.append(svg('rect', { class: 'pg-cslot pg-cslot-full', x: 2, y: 2, width: 68, height: 46, rx: 6 }), distGlyph(c, 2, 2, 68, 46))
      return s
    }
    const G = GATES[kind], H = GH2, s = svg('svg', { viewBox: `${-GW / 2 - 3} ${-H / 2 - 11} ${GW + 6} ${H + 20}`, class: 'pg-gate-icon' })
    const g = svg('g', { class: 'pg-cblock' })
    g.append(svg('rect', { x: -GW / 2, y: -H / 2, width: GW, height: H, rx: 12 }))
    const pic = gatePicture(kind); pic.setAttribute('transform', 'translate(-14,-2)'); g.append(pic)
    for (let i = 0; i < G.n; i++) g.append(svg('circle', { class: 'pg-cport' + (gateIn(kind, i) === 'nat' ? ' pg-cport-nat' : ''), cx: -GW / 2 + GW * (i + 1) / (G.n + 1), cy: -H / 2, r: 9 }))
    g.append(svg('circle', { class: 'pg-cport' + (gateOut(kind) === 'nat' ? ' pg-cport-nat' : ''), 'data-kind': 'out', cx: 0, cy: H / 2, r: 7 }))
    s.append(g); return s
  }
  // the picture of a gate: its sign, its name below
  function gatePicture(kind) {
    const G = GATES[kind], g = svg('g', { class: 'pg-gpic' })
    g.append(svg('text', { class: 'pg-csym', x: 0, y: 4, 'text-anchor': 'middle' }, G.sym))
    g.append(svg('text', { class: 'pg-clabel', x: 0, y: 22, 'text-anchor': 'middle' }, tr(G.label)))
    return g
  }

  // A level in Lean only (`::::leanonly`): no board; the stage shows its proof at once.
  // The abbreviations of Lean's editors, for the input of a proof: the table of Lean's VS Code extension
  // (abbreviations.json of vscode-lean4, Apache 2.0): `\l` for ←, `\and` for ∧, `\1` for ₁, `\<` for ⟨, …
  const ABBREV = Object.assign({ up: '↑' }, {"0":"₀","1":"₁","2":"₂","3":"₃","4":"₄","5":"₅","6":"₆","7":"₇","8":"₈","9":"₉","{}":"{$CURSOR}","{}_":"{$CURSOR}_","{{}}":"⦃$CURSOR⦄","[]":"[$CURSOR]","[]_":"[$CURSOR]_","[[]]":"⟦$CURSOR⟧","<>":"⟨$CURSOR⟩","()":"($CURSOR)","()_":"($CURSOR)_","^()":"⁽$CURSOR⁾","_()":"₍$CURSOR₎","([])'":"⟮$CURSOR⟯","(())":"⸨$CURSOR⸩","f<>":"‹$CURSOR›","f<<>>":"«$CURSOR»","h<>":"❰$CURSOR❱","[--]":"⁅$CURSOR⁆","||||":"‖$CURSOR‖","nnnorm":"‖$CURSOR‖₊","norm":"‖$CURSOR‖","floor":"⌊$CURSOR⌋","ceil":"⌈$CURSOR⌉","nfloor":"⌊$CURSOR⌋₊","nceil":"⌈$CURSOR⌉₊","s[]":"⦋$CURSOR⦌","simplex":"⦋$CURSOR⦌","\\":"\\","a":"α","b":"β","c":"χ","d":"↓","e":"ε","g":"γ","i":"∩","m":"μ","n":"\\n","o":"∘","p":"Π","t":"▸","r":"→","u":"↑","v":"∨","x":"×","-":"⁻¹","~":"∼",".":"·","*":"⋆","!":"¬","?":"¿","l":"←","<":"⟨",">":"⟩","O":"Ø","&":"⅋","A":"𝔸","C":"ℂ","D":"Δ","F":"𝔽","G":"Γ","H":"ℍ","I":"⋂","I0":"⋂₀","K":"𝕂","L":"Λ","N":"ℕ","P":"Π","Q":"ℚ","R":"ℝ","S":"Σ","U":"⋃","U0":"⋃₀","Z":"ℤ","#":"♯",":":"∶","|":"∣","rw":"▸","coe":"↑","be":"β","ga":"γ","de":"δ","ep":"ε","ze":"ζ","et":"η","th":"θ","io":"ι","ka":"κ","la":"λ","mu":"μ","nu":"ν","xi":"ξ","pi":"π","rh":"ρ","vsi":"ς","si":"σ","ta":"τ","ph":"φ","ch":"χ","ps":"ψ","om":"ω","`A":"À","'A":"Á","^{A}":"Â","~A":"Ã","\"A":"Ä","-{A}":"Ā","cC":"Ç","`E":"È","'E":"É","^{E}":"Ê","\"E":"Ë","-{E}":"Ē","`I":"Ì","'I":"Í","^{I}":"Î","\"I":"Ï","-{I}":"Ī","~N":"Ñ","`O":"Ò","'O":"Ó","^{O}":"Ô","~O":"Õ","\"O":"Ö","/O":"Ø","-{O}":"Ō","`U":"Ù","'U":"Ú","^{U}":"Û","\"U":"Ü","-{U}":"Ū","'Y":"Ý","`a":"à","'a":"á","^{a}":"â","~a":"ã","\"a":"ä","-{a}":"ā","cc":"ç","`e":"è","'e":"é","^{e}":"ê","\"e":"ë","-{e}":"ē","`i":"ì","'i":"í","^{i}":"î","\"i":"ï","-{i}":"ī","~{n}":"ñ","`o":"ò","'o":"ó","^{o}":"ô","~o":"õ","\"o":"ö","/o":"ø","-{o}":"ō","`u":"ù","'u":"ú","^{u}":"û","\"u":"ü","-{u}":"ū","'y":"ý","\"y":"ÿ","/L":"Ł","note":"♩","not":"¬","notin":"∉","notlt":"≮","nomisma":"𐆎","nin":"∉","nni":"∌","ni":"∋","nattrans":"⟹","nat_trans":"⟹","natural":"♮","nat":"ℕ","naira":"₦","nabla":"∇","napprox":"≉","numero":"№","nLeftarrow":"⇍","nLeftrightarrow":"⇎","nRightarrow":"⇏","nVDash":"⊯","nVdash":"⊮","ncong":"≇","nearrow":"↗","neg":"¬","nequiv":"≢","neq":"≠","nexists":"∄","ne":"≠","ngeqq":"≱","ngeqslant":"≱","ngeq":"≱","ngtr":"≯","nleftarrow":"↚","nleftrightarrow":"↮","nleqq":"≰","nleqslant":"≰","nleq":"≰","nless":"≮","nmid":"∤","nparallel":"∦","npreceq":"⋠","nprec":"⊀","nrightarrow":"↛","nshortmid":"∤","nsimeq":"≄","nsim":"≁","nsubseteqq":"⊈","nsubseteq":"⊈","nsubset":"⊄","nsucceq":"⋡","nsucc":"⊁","nsupseteqq":"⊉","nsupseteq":"⊉","nsupset":"⊅","ntrianglelefteq":"⋬","ntriangleleft":"⋪","ntrianglerighteq":"⋭","ntriangleright":"⋫","nvDash":"⊭","nvdash":"⊬","nwarrow":"↖","eqn":"≠","equiv":"≃","eqcirc":"≖","eqcolon":"≕","eqslantgtr":"⋝","eqslantless":"⋜","entails":"⊢","en":"–","exn":"∄","exists":"∃","ex":"∃","emptyset":"∅","empty":"∅","em":"—","epsilon":"ε","eps":"ε","euro":"€","eta":"η","ell":"ℓ","iso":"≅","in":"∈","inn":"∉","inter":"∩","intercal":"⊺","intersection":"∩","integral":"∫","integral-":"⨍","int":"ℤ","inv":"⁻¹","increment":"∆","inf":"⊓","infi":"⨅","infty":"∞","iff":"↔","imp":"→","imath":"ı","iota":"ι","=n":"≠","==n":"≢","===":"≣","==>":"⟹","==":"≡","=:":"≕","=o":"≗","=>n":"⇏","=>":"⇒","~n":"≁","~~n":"≉","~~~":"≋","~~-":"≊","~~":"≈","~-n":"≄","~-":"≃","~=n":"≇","~=":"≅","homotopy":"∼","hom":"⟶","hori":"ϩ","hookleftarrow":"↩","hookrightarrow":"↪","hryvnia":"₴","heta":"ͱ","heartsuit":"♥","hbar":"ℏ",":t":"⦂",":~":"∻",":=":"≔","::-":"∺","::":"∷","-~":"≂","-|":"⊣","-1":"⁻¹","^-1":"⁻¹","-2":"⁻²","-3":"⁻³","-:":"∹","->n":"↛","->":"→","--x3e":"⟶","---":"─","--=":"═","--_":"━","--.":"╌","-o":"⊸",".=.":"≑",".=":"≐",".+":"∔",".-":"∸","...":"⋯","(=":"≘","(b":"⟅","and=":"≙","and":"∧","an":"∧","angle":"∠","rightangle":"∟","angstrom":"Å","all":"∀","allf":"∀ᶠ","all^f":"∀ᶠ","allm":"∀ᵐ","all^m":"∀ᵐ","alpha":"α","aleph":"ℵ","aleph0":"ℵ₀","asterisk":"⁎","ast":"∗","asymp":"≍","apl":"⌶","approxeq":"≊","approx":"≈","aa":"å","ae":"æ","austral":"₳","amalg":"∐","average":"⨍","-int":"⨍","or=":"≚","ordfeminine":"ª","ordmasculine":"º","or":"∨","oplus":"⊕","od":"ᵒᵈ","orderdual":"ᵒᵈ","addopposite":"ᵃᵒᵖ","aop":"ᵃᵒᵖ","mulopposite":"ᵐᵒᵖ","mop":"ᵐᵒᵖ","opposite":"ᵒᵖ","op":"ᵒᵖ","o+":"⊕","o--":"⊖","o-":"⊝","ox":"⊗","o/":"⊘","o.":"⊙","oo":"⊚","o*":"∘*","o=":"⊜","oe":"œ","octagonal":"🛑","ohm":"Ω","ounce":"℥","omega":"ω","omicron":"ο","ominus":"⊖","odot":"⊙","oint":"∮","oiint":"∯","oslash":"⊘","otimes":"⊗","tensorproduct":"⊗","pitensorproduct":"⨂","tensorpower":"⨂","pd":"∂","*=":"≛","t=":"≜","tint":"∯","transport":"▹","trans":"▹","triangledown":"▿","trianglelefteq":"⊴","triangleleft":"◃","triangleq":"≜","trianglerighteq":"⊵","triangleright":"▹","triangle":"▵","tr":"⬝","tb":"◂","twoheadleftarrow":"↞","twoheadrightarrow":"↠","tw":"◃","tie":"⁀","times":"×","theta":"θ","therefore":"∴","thickapprox":"≈","thicksim":"∼","telephone":"℡","typecolon":"⦂","tenge":"₸","textmusicalnote":"♪","textmu":"µ","textfractionsolidus":"⁄","textbaht":"฿","textdied":"✝","textdiscount":"⁒","textcolonmonetary":"₡","textcircledP":"℗","textwon":"₩","textnaira":"₦","textnumero":"№","textpeso":"₱","textpertenthousand":"‱","textlira":"₤","textlquill":"⁅","textrecipe":"℞","textreferencemark":"※","textrquill":"⁆","textinterrobang":"‽","textestimated":"℮","textopenbullet":"◦","tugrik":"₮","tau":"τ","top":"⊤","to":"→","to0":"→₀","r0":"→₀","to_0":"→₀","r_0":"→₀","finsupp":"→₀","to1":"→₁","r1":"→₁","to_1":"→₁","r_1":"→₁","l1":"→₁","to1s":"→₁ₛ","r1s":"→₁ₛ","to_1s":"→₁ₛ","r_1s":"→₁ₛ","l1simplefunc":"→₁ₛ","toa":"→ₐ","ra":"→ₐ","to_a":"→ₐ","r_a":"→ₐ","alghom":"→ₐ","tob":"→ᵇ","rb":"→ᵇ","to^b":"→ᵇ","r^b":"→ᵇ","boundedcontinuousfunction":"→ᵇ","tol":"→ₗ","rl":"→ₗ","to_l":"→ₗ","r_l":"→ₗ","linearmap":"→ₗ","tosl":"→ₛₗ","rsl":"→ₛₗ","to_sl":"→ₛₗ","r_sl":"→ₛₗ","semilinearmap":"→ₛₗ","tom":"→ₘ","rm":"→ₘ","to_m":"→ₘ","r_m":"→ₘ","aeeqfun":"→ₘ","rp":"→ₚ","to_p":"→ₚ","r_p":"→ₚ","dfinsupp":"→ₚ","tos":"→ₛ","rs":"→ₛ","to_s":"→ₛ","r_s":"→ₛ","simplefunc":"→ₛ","heyting":"⇨","himp":"⇨","hnot":"￢","covers":"⋖","covby":"⋖","wcovby":"⩿","wcovers":"⩿","def=":"≝","defs":"≙","degree":"°","dei":"ϯ","delta":"δ","doteqdot":"≑","doteq":"≐","dotplus":"∔","dotsquare":"⊡","dot":"·","dong":"₫","downarrow":"↓","downdownarrows":"⇊","downleftharpoon":"⇃","downrightharpoon":"⇂","dr-":"↘","dr=":"⇘","drachma":"₯","dr":"↘","dl-":"↙","dl=":"⇙","dl":"↙","d-2":"⇊","d-u-":"⇵","d-|":"↧","d-":"↓","d==":"⟱","d=":"⇓","dd-":"↡","ddagger":"‡","ddag":"‡","ddots":"⋱","dz":"↯","dib":"◆","diw":"◇","di.":"◈","die":"⚀","division":"÷","divideontimes":"⋇","div":"÷","diameter":"⌀","diamondsuit":"♢","diamond":"⋄","digamma":"ϝ","di":"◆","dagger":"†","dag":"†","daleth":"ℸ","dashv":"⊣","dh":"ð","dvd":"∣","m=":"≞","meet":"⊓","member":"∈","mem":"∈","measuredangle":"∡","ma":"↦","mapsto":"↦","male":"♂","maltese":"✠","manat":"₼","mathscr{I}":"ℐ","minus":"−","mill":"₥","micro":"µ","mid":"∣","multiplication":"×","multimap":"⊸","mho":"℧","models":"⊧","mp":"∓","?=":"≟","??":"⁇","?!":"‽","prohibited":"🛇","prod":"∏","propto":"∝","precapprox":"≾","preceq":"≼","precnapprox":"⋨","precnsim":"⋨","precsim":"≾","prec":"≺","preim":"⁻¹'","preimage":"⁻¹'","prime":"′","pr":"↣","powerset":"𝒫","pounds":"£","pound":"£","pab":"▰","paw":"▱","partnership":"㉐","partial":"∂","paragraph":"¶","parallel":"∥","pa":"▰","pm":"±","perp":"⟂","^perp":"ᗮ","permil":"‰","per":"⅌","peso":"₱","peseta":"₧","pilcrow":"¶","pitchfork":"⋔","psi":"ψ","phi":"φ","leqn":"≰","leqq":"≦","leqslant":"≤","leq":"≤","len":"≰","leadsto":"↝","leftarrowtail":"↢","leftarrow":"←","leftharpoondown":"↽","leftharpoonup":"↼","leftleftarrows":"⇇","leftrightarrows":"⇆","leftrightarrow":"↔","leftrightharpoons":"⇋","leftrightsquigarrow":"↭","leftthreetimes":"⋋","lessapprox":"≲","lessdot":"⋖","lesseqgtr":"⋚","lesseqqgtr":"⋚","lessgtr":"≶","lesssim":"≲","le":"≤","lub":"⊔","lr--":"⟷","lr-n":"↮","lr-":"↔","lr=n":"⇎","lr=":"⇔","lr~":"↭","lrcorner":"⌟","lr":"↔","l-2":"⇇","l-r-":"⇆","l--":"⟵","l-n":"↚","l-|":"↤","l->":"↢","l-":"←","l==":"⇚","l=n":"⇍","l=":"⇐","l~":"↜","ll-":"↞","llcorner":"⌞","llbracket":"〚","ll":"≪","lbag":"⟅","lambda":"λ","lamda":"λ","lam":"λ","lari":"₾","langle":"⟨","lira":"₤","lceil":"⌈","ldots":"…","ldq":"“","ldata":"《","lfloor":"⌊","lf":"⧏","<|":"⧏","lhd":"◁","lnapprox":"⋦","lneqq":"≨","lneq":"≨","lnsim":"⋦","lnot":"¬","longleftarrow":"⟵","longleftrightarrow":"⟷","longrightarrow":"⟶","looparrowleft":"↫","looparrowright":"↬","lozenge":"✧","lq":"‘","ltimes":"⋉","lvertneqq":"≨","geqn":"≱","geqq":"≧","geqslant":"≥","geq":"≥","gen":"≱","gets":"←","ge":"≥","glb":"⊓","glqq":"„","glq":"‚","guarani":"₲","gangia":"ϫ","gamma":"γ","ggg":"⋙","gg":"≫","gimel":"ℷ","gnapprox":"⋧","gneqq":"≩","gneq":"≩","gnsim":"⋧","gtrapprox":"≳","gtrdot":"⋗","gtreqless":"⋛","gtreqqless":"⋛","gtrless":"≷","gtrsim":"≳","gvertneqq":"≩","grqq":"“","grq":"‘","<=n":"≰","<=>n":"⇎","<=>":"⇔","<=":"≤","<~nn":"≴","<~n":"⋦","<~":"≲","<:":"⋖",":>":"⋗","<->n":"↮","<->":"↔","<--x3e":"⟷","<--":"⟵","<-n":"↚","<-":"←","<<":"⟪",">=n":"≱",">=":"≥",">n":"≯",">~nn":"≵",">~n":"⋧",">~":"≳",">>":"⟫","root":"√","scissor":"✂","ssubn":"⊄","ssub":"⊂","ssupn":"⊅","ssup":"⊃","ssqub":"⊏","ssqup":"⊐","ss":"⊆","subn":"⊈","subseteqq":"⊆","subseteq":"⊆","subsetneqq":"⊊","subsetneq":"⊊","subset":"⊆","ssubset":"⊂","sub":"⊆","supn":"⊉","supseteqq":"⊇","supseteq":"⊇","supsetneqq":"⊋","supsetneq":"⊋","supset":"⊇","ssupset":"⊃","sUnion":"⋃₀","sInter":"⋂₀","sup":"⊔","supr":"⨆","surd3":"∛","surd4":"∜","surd":"√","succapprox":"≿","succcurlyeq":"≽","succeq":"≽","succnapprox":"⋩","succnsim":"⋩","succsim":"≿","succ":"≻","sum":"∑","specializes":"⤳","~>":"⤳","squbn":"⋢","squb":"⊑","squpn":"⋣","squp":"⊒","square":"□","squigarrowright":"⇝","sqb":"■","sqw":"□","sq.":"▣","sqo":"▢","sqcap":"⊓","sqcup":"⊔","sqrt":"√","sqsubseteq":"⊑","sqsubset":"⊏","sqsupseteq":"⊒","sqsupset":"⊐","sq":"◾","sy":"⁻¹","symmdiff":"∆","st4":"✦","st6":"✶","st8":"✴","st12":"✹","stigma":"ϛ","star":"⋆","straightphi":"φ","st":"⋆","spesmilo":"₷","span":"∙","spadesuit":"♠","sphericalangle":"∢","section":"§","searrow":"↘","setminus":"\\","san":"ϻ","sampi":"ϡ","shortmid":"∣","sho":"ϸ","shima":"ϭ","shei":"ϣ","sharp":"♯","sigma":"σ","simeq":"≃","sim":"∼","sbs":"﹨","smallamalg":"∐","smallsetminus":"∖","smallsmile":"⌣","smile":"⌣","smul":"•","swarrow":"↙","Tr":"◀","Tb":"◀","Tw":"◁","Tau":"Τ","Theta":"Θ","TH":"Þ","union":"∪","undertie":"‿","uncertainty":"⯑","un":"∪","u+":"⊎","u.":"⊍","ud-|":"↨","ud-":"↕","ud=":"⇕","ud":"↕","ul-":"↖","ul=":"⇖","ulcorner":"⌜","ul":"↖","ur-":"↗","ur=":"⇗","urcorner":"⌝","ur":"↗","u-2":"⇈","u-d-":"⇅","u-|":"↥","u-":"↑","u==":"⟰","u=":"⇑","uu-":"↟","upsilon":"υ","uparrow":"↑","updownarrow":"↕","upleftharpoon":"↿","uplus":"⊎","uprightharpoon":"↾","upuparrows":"⇈","And":"⋀","AA":"Å","AE":"Æ","Alpha":"Α","Or":"⋁","O+":"⨁","directsum":"⨁","Ox":"⨂","O.":"⨀","O*":"⍟","OE":"Œ","Omega":"Ω","Omicron":"Ο","Int":"ℤ","Inter":"⋂","bInter":"⋂","Iota":"Ι","Im":"ℑ","Un":"⋃","Union":"⋃","bUnion":"⋃","U+":"⨄","U.":"⨃","Upsilon":"Υ","Uparrow":"⇑","Updownarrow":"⇕","Gl-":"ƛ","Gl":"λ","Gangia":"Ϫ","Gamma":"Γ","Glb":"⨅","Ga":"α","GA":"Α","Gb":"β","GB":"Β","Gg":"γ","GG":"Γ","Gd":"δ","GD":"Δ","Ge":"ε","GE":"Ε","Gz":"ζ","GZ":"Ζ","Gth":"θ","Gt":"τ","GTH":"Θ","GT":"Τ","Gi":"ι","GI":"Ι","Gk":"κ","GK":"Κ","GL":"Λ","Gm":"μ","GM":"Μ","Gn":"ν","GN":"Ν","Gx":"ξ","GX":"Ξ","Gr":"ρ","GR":"Ρ","Gs":"σ","GS":"Σ","Gu":"υ","GU":"Υ","Gf":"φ","GF":"Φ","Gc":"χ","GC":"Χ","Gp":"ψ","GP":"Ψ","Go":"ω","GO":"Ω","Inf":"⨅","Join":"⨆","Lub":"⨆","Lambda":"Λ","Lamda":"Λ","Leftarrow":"⇐","Leftrightarrow":"⇔","Letter":"✉","Lleftarrow":"⇚","Ll":"⋘","Longleftarrow":"⇐","Longleftrightarrow":"⇔","Longrightarrow":"⇒","Meet":"⨅","Sup":"⨆","Sqcap":"⨅","Sqcup":"⨆","Lsh":"↰","|-n":"⊬","|-":"⊢","|=n":"⊭","|=":"⊨","|->":"↦","|=>":"⇰","||-n":"⊮","||-":"⊩","||=n":"⊯","||=":"⊫","|||-":"⊪","||":"‖","fuzzy":"‖","|n":"∤","Com":"ℂ","Chi":"Χ","Cap":"⋒","Cup":"⋓","cul":"⌜","cuL":"⌈","currency":"¤","curlyeqprec":"⋞","curlyeqsucc":"⋟","curlypreceq":"≼","curlyvee":"⋎","curlywedge":"⋏","curvearrowleft":"↶","curvearrowright":"↷","cur":"⌝","cuR":"⌉","cup":"∪","cu":"⌜","cll":"⌞","clL":"⌊","clr":"⌟","clR":"⌋","clubsuit":"♣","cl":"⌞","construction":"🚧","cong":"≅","con":"⬝","compl":"ᶜ","complement":"ᶜ","complementprefix":"∁","Complement":"∁","comp":"∘","com":"ℂ","coloneq":"≔","colon":"₡","copyright":"©","cdots":"⋯","cdot":"·","cib":"●","ciw":"○","ci..":"◌","ci.":"◎","ciO":"◯","circeq":"≗","circlearrowleft":"↺","circlearrowright":"↻","circledR":"®","circledS":"Ⓢ","circledast":"⊛","circledcirc":"⊚","circleddash":"⊝","circ":"∘","ci":"●","centerdot":"·","cent":"¢","cedi":"₵","celsius":"℃","ce":"ȩ","checkmark":"✓","chi":"χ","cruzeiro":"₢","caution":"☡","cap":"∩","qed":"∎","quot":"⧸","bigsolidus":"⧸","/":"⧸","+ ":"⊹","b+":"⊞","b-":"⊟","bx":"⊠","b.":"⊡","bn":"ℕ","bz":"ℤ","bq":"ℚ","brokenbar":"¦","br":"ℝ","bc":"ℂ","bp":"ℙ","bb":"𝔹","bsum":"⅀","b0":"𝟘","b1":"𝟙","b2":"𝟚","b3":"𝟛","b4":"𝟜","b5":"𝟝","b6":"𝟞","b7":"𝟟","b8":"𝟠","b9":"𝟡","sb0":"𝟬","sb1":"𝟭","sb2":"𝟮","sb3":"𝟯","sb4":"𝟰","sb5":"𝟱","sb6":"𝟲","sb7":"𝟳","sb8":"𝟴","sb9":"𝟵","bub":"•","buw":"◦","but":"‣","bumpeq":"≏","bu":"•","biohazard":"☣","bihimp":"⇔","bigcap":"⋂","bigcirc":"◯","bigcoprod":"∐","bigcup":"⋃","bigglb":"⨅","biginf":"⨅","bigjoin":"⨆","biglub":"⨆","bigmeet":"⨅","bigsqcap":"⨅","bigsqcup":"⨆","bigstar":"★","bigsup":"⨆","bigtriangledown":"▽","bigtriangleup":"△","bigvee":"⋁","bigwedge":"⋀","beta":"β","beth":"ℶ","between":"≬","because":"∵","backcong":"≌","backepsilon":"∍","backprime":"‵","backsimeq":"⋍","backsim":"∽","barwedge":"⊼","blacklozenge":"✦","blacksquare":"▪","blacksmiley":"☻","blacktriangledown":"▾","blacktriangleleft":"◂","blacktriangleright":"▸","blacktriangle":"▴","bot":"⊥","^bot":"ᗮ","bowtie":"⋈","boxminus":"⊟","boxmid":"◫","hcomp":"◫","boxplus":"⊞","boxtimes":"⊠","join":"⊔","r-2":"⇉","r-3":"⇶","r-l-":"⇄","r--":"⟶","r-n":"↛","r-|":"↦","r->":"↣","r-o":"⊸","r-":"→","r==":"⇛","r=n":"⇏","r=":"⇒","r~":"↝","rr-":"↠","reb":"▬","rew":"▭","real":"ℝ","registered":"®","re":"▬","rbag":"⟆","rat":"ℚ","radioactive":"☢","rrbracket":"〛","rangle":"⟩","rq":"’","rightarrowtail":"↣","rightarrow":"→","rightharpoondown":"⇁","rightharpoonup":"⇀","rightleftarrows":"⇄","rightleftharpoons":"⇌","rightrightarrows":"⇉","rightthreetimes":"⋌","risingdotseq":"≓","ruble":"₽","rupee":"₨","rho":"ρ","rhd":"▷","rceil":"⌉","rfloor":"⌋","rtimes":"⋊","rdq":"”","rdata":"》","functor":"⥤","fun":"λ","f<<":"«","f>>":"»","f<":"‹","f>":"›","h<":"❰","h>":"❱","finprod":"∏ᶠ","finsum":"∑ᶠ","frac12":"½","frac13":"⅓","frac14":"¼","frac15":"⅕","frac16":"⅙","frac18":"⅛","frac1":"⅟","frac23":"⅔","frac25":"⅖","frac34":"¾","frac35":"⅗","frac38":"⅜","frac45":"⅘","frac56":"⅚","frac58":"⅝","frac78":"⅞","frac":"¼","frown":"⌢","frqq":"»","frq":"›","female":"♀","fei":"ϥ","facsimile":"℻","fallingdotseq":"≒","flat":"♭","flqq":"«","flq":"‹","forall":"∀",")b":"⟆","[[":"⟦","]]":"⟧","{{":"⦃","}}":"⦄","((":"⸨","))":"⸩","([":"⟮","])":"⟯","Xi":"Ξ","Nat":"ℕ","Nu":"Ν","Zeta":"Ζ","Rat":"ℚ","Real":"ℝ","Re":"ℜ","Rho":"Ρ","Rightarrow":"⇒","Rrightarrow":"⇛","Rsh":"↱","Fei":"Ϥ","Frowny":"☹","Hori":"Ϩ","Heta":"Ͱ","Khei":"Ϧ","Koppa":"Ϟ","Kappa":"Κ","^a":"ᵃ","^b":"ᵇ","^c":"ᶜ","^d":"ᵈ","^e":"ᵉ","^f":"ᶠ","^g":"ᵍ","^h":"ʰ","^i":"ⁱ","^j":"ʲ","^k":"ᵏ","^l":"ˡ","^m":"ᵐ","^n":"ⁿ","^o":"ᵒ","^p":"ᵖ","^r":"ʳ","^s":"ˢ","^t":"ᵗ","^u":"ᵘ","^v":"ᵛ","^w":"ʷ","^x":"ˣ","^y":"ʸ","^z":"ᶻ","^A":"ᴬ","^B":"ᴮ","^C":"ꟲ","^D":"ᴰ","^E":"ᴱ","^F":"ꟳ","^G":"ᴳ","^H":"ᴴ","^I":"ᴵ","^J":"ᴶ","^K":"ᴷ","^L":"ᴸ","^M":"ᴹ","^N":"ᴺ","^O":"ᴼ","^P":"ᴾ","^Q":"ꟴ","^R":"ᴿ","^S":"꟱","^T":"ᵀ","^U":"ᵁ","^V":"ⱽ","^W":"ᵂ","^0":"⁰","^1":"¹","^2":"²","^3":"³","^4":"⁴","^5":"⁵","^6":"⁶","^7":"⁷","^8":"⁸","^9":"⁹","^)":"⁾","^(":"⁽","^=":"⁼","^+":"⁺","^o_":"º","^-":"⁻","^a_":"ª","^uhook":"ꭟ","^ubar":"ᶶ","^upsilon":"ᶷ","^ltilde":"ꭞ","^ls":"ꭝ","^lhook":"ᶪ","^lretroflexhook":"ᶩ","^oe":"ꟹ","^heng":"ꭜ","^hhook":"ʱ","^hwithhook":"ʱ","^Hstroke":"ꟸ","^theta":"ᶿ","^turnedv":"ᶺ","^turnedmleg":"ᶭ","^turnedm":"ᵚ","^turnedh":"ᶣ","^turnedalpha":"ᶛ","^turnedae":"ᵆ","^turneda":"ᵄ","^turnedi":"ᵎ","^turnede":"ᵌ","^turnedrhook":"ʵ","^turnedrwithhook":"ʵ","^turnedr":"ʴ","^twithpalatalhook":"ᶵ","^otop":"ᵔ","^ezh":"ᶾ","^esh":"ᶴ","^eth":"ᶞ","^eng":"ᵑ","^zcurl":"ᶽ","^zretroflexhook":"ᶼ","^vhook":"ᶹ","^Ismall":"ᶦ","^Lsmall":"ᶫ","^Nsmall":"ᶰ","^Usmall":"ᶸ","^Istroke":"ᶧ","^Rinverted":"ʶ","^ccurl":"ᶝ","^chi":"ᵡ","^shook":"ᶳ","^gscript":"ᶢ","^schwa":"ᵊ","^usideways":"ᵙ","^phi":"ᶲ","^obarred":"ᶱ","^beta":"ᵝ","^obottom":"ᵕ","^nretroflexhook":"ᶯ","^nlefthook":"ᶮ","^mhook":"ᶬ","^jtail":"ᶨ","^iota":"ᶥ","^istroke":"ᶤ","^ereversedopen":"ᶟ","^stop":"ˤ","^varphi":"ᵠ","^vargamma":"ᵞ","^gamma":"ˠ","^ain":"ᵜ","^alpha":"ᵅ","^oopen":"ᵓ","^eopen":"ᵋ","^Ou":"ᴽ","^Nreversed":"ᴻ","^Ereversed":"ᴲ","^Bbarred":"ᴯ","^Ae":"ᴭ","^SM":"℠","^TEL":"℡","^TM":"™","_a":"ₐ","_c":"𞁞","_e":"ₑ","_h":"ₕ","_i":"ᵢ","_j":"ⱼ","_k":"ₖ","_l":"ₗ","_m":"ₘ","_n":"ₙ","_o":"ₒ","_p":"ₚ","_r":"ᵣ","_s":"ₛ","_t":"ₜ","_u":"ᵤ","_v":"ᵥ","_w":"₝","_x":"ₓ","_y":"₞","_z":"₟","_0":"₀","_1":"₁","_2":"₂","_3":"₃","_4":"₄","_5":"₅","_6":"₆","_7":"₇","_8":"₈","_9":"₉","_)":"₎","_(":"₍","_=":"₌","_+":"₊","_-":"₋","!!":"‼","!?":"⁉","San":"Ϻ","Sampi":"Ϡ","Sho":"Ϸ","Shima":"Ϭ","Shei":"Ϣ","Stigma":"Ϛ","Sigma":"Σ","Subset":"⋐","Supset":"⋑","Smiley":"☺","Psi":"Ψ","Phi":"Φ","Pi":"Π","Pi0":"Π₀","P0":"Π₀","Pi_0":"Π₀","P_0":"Π₀","bfA":"𝐀","bfB":"𝐁","bfC":"𝐂","bfD":"𝐃","bfE":"𝐄","bfF":"𝐅","bfG":"𝐆","bfH":"𝐇","bfI":"𝐈","bfJ":"𝐉","bfK":"𝐊","bfL":"𝐋","bfM":"𝐌","bfN":"𝐍","bfO":"𝐎","bfP":"𝐏","bfQ":"𝐐","bfR":"𝐑","bfS":"𝐒","bfT":"𝐓","bfU":"𝐔","bfV":"𝐕","bfW":"𝐖","bfX":"𝐗","bfY":"𝐘","bfZ":"𝐙","bfa":"𝐚","bfb":"𝐛","bfc":"𝐜","bfd":"𝐝","bfe":"𝐞","bff":"𝐟","bfg":"𝐠","bfh":"𝐡","bfi":"𝐢","bfj":"𝐣","bfk":"𝐤","bfl":"𝐥","bfm":"𝐦","bfn":"𝐧","bfo":"𝐨","bfp":"𝐩","bfq":"𝐪","bfr":"𝐫","bfs":"𝐬","bft":"𝐭","bfu":"𝐮","bfv":"𝐯","bfw":"𝐰","bfx":"𝐱","bfy":"𝐲","bfz":"𝐳","MiA":"𝐴","MiB":"𝐵","MiC":"𝐶","MiD":"𝐷","MiE":"𝐸","MiF":"𝐹","MiG":"𝐺","MiH":"𝐻","MiI":"𝐼","MiJ":"𝐽","MiK":"𝐾","MiL":"𝐿","MiM":"𝑀","MiN":"𝑁","MiO":"𝑂","MiP":"𝑃","MiQ":"𝑄","MiR":"𝑅","MiS":"𝑆","MiT":"𝑇","MiU":"𝑈","MiV":"𝑉","MiW":"𝑊","MiX":"𝑋","MiY":"𝑌","MiZ":"𝑍","Mia":"𝑎","Mib":"𝑏","Mic":"𝑐","Mid":"𝑑","Mie":"𝑒","Mif":"𝑓","Mig":"𝑔","Mii":"𝑖","Mij":"𝑗","Mik":"𝑘","Mil":"𝑙","Mim":"𝑚","Min":"𝑛","Mio":"𝑜","Mip":"𝑝","Miq":"𝑞","Mir":"𝑟","Mis":"𝑠","Mit":"𝑡","Miu":"𝑢","Miv":"𝑣","Miw":"𝑤","Mix":"𝑥","Miy":"𝑦","Miz":"𝑧","MIA":"𝑨","MIB":"𝑩","MIC":"𝑪","MID":"𝑫","MIE":"𝑬","MIF":"𝑭","MIG":"𝑮","MIH":"𝑯","MII":"𝑰","MIJ":"𝑱","MIK":"𝑲","MIL":"𝑳","MIM":"𝑴","MIN":"𝑵","MIO":"𝑶","MIP":"𝑷","MIQ":"𝑸","MIR":"𝑹","MIS":"𝑺","MIT":"𝑻","MIU":"𝑼","MIV":"𝑽","MIW":"𝑾","MIX":"𝑿","MIY":"𝒀","MIZ":"𝒁","MIa":"𝒂","MIb":"𝒃","MIc":"𝒄","MId":"𝒅","MIe":"𝒆","MIf":"𝒇","MIg":"𝒈","MIh":"𝒉","MIi":"𝒊","MIj":"𝒋","MIk":"𝒌","MIl":"𝒍","MIm":"𝒎","MIn":"𝒏","MIo":"𝒐","MIp":"𝒑","MIq":"𝒒","MIr":"𝒓","MIs":"𝒔","MIt":"𝒕","MIu":"𝒖","MIv":"𝒗","MIw":"𝒘","MIx":"𝒙","MIy":"𝒚","MIz":"𝒛","McA":"𝒜","McB":"ℬ","McC":"𝒞","McD":"𝒟","McE":"ℰ","McF":"ℱ","McG":"𝒢","McH":"ℋ","McI":"ℐ","McJ":"𝒥","McK":"𝒦","McL":"ℒ","McM":"ℳ","McN":"𝒩","McO":"𝒪","McP":"𝒫","McQ":"𝒬","McR":"ℛ","McS":"𝒮","McT":"𝒯","McU":"𝒰","McV":"𝒱","McW":"𝒲","McX":"𝒳","McY":"𝒴","McZ":"𝒵","Mca":"𝒶","Mcb":"𝒷","Mcc":"𝒸","Mcd":"𝒹","Mce":"ℯ","Mcf":"𝒻","Mcg":"ℊ","Mch":"𝒽","Mci":"𝒾","Mcj":"𝒿","Mck":"𝓀","Mcl":"𝓁","Mcm":"𝓂","Mcn":"𝓃","Mco":"ℴ","Mcp":"𝓅","Mcq":"𝓆","Mcr":"𝓇","Mcs":"𝓈","Mct":"𝓉","Mcu":"𝓊","Mcv":"𝓋","Mcw":"𝓌","Mcx":"𝓍","Mcy":"𝓎","Mcz":"𝓏","MCA":"𝓐","MCB":"𝓑","MCC":"𝓒","MCD":"𝓓","MCE":"𝓔","MCF":"𝓕","MCG":"𝓖","MCH":"𝓗","MCI":"𝓘","MCJ":"𝓙","MCK":"𝓚","MCL":"𝓛","MCM":"𝓜","MCN":"𝓝","MCO":"𝓞","MCP":"𝓟","MCQ":"𝓠","MCR":"𝓡","MCS":"𝓢","MCT":"𝓣","MCU":"𝓤","MCV":"𝓥","MCW":"𝓦","MCX":"𝓧","MCY":"𝓨","MCZ":"𝓩","MCa":"𝓪","MCb":"𝓫","MCc":"𝓬","MCd":"𝓭","MCe":"𝓮","MCf":"𝓯","MCg":"𝓰","MCh":"𝓱","MCi":"𝓲","MCj":"𝓳","MCk":"𝓴","MCl":"𝓵","MCm":"𝓶","MCn":"𝓷","MCo":"𝓸","MCp":"𝓹","MCq":"𝓺","MCr":"𝓻","MCs":"𝓼","MCt":"𝓽","MCu":"𝓾","MCv":"𝓿","MCw":"𝔀","MCx":"𝔁","MCy":"𝔂","MCz":"𝔃","MfA":"𝔄","MfB":"𝔅","MfC":"ℭ","MfD":"𝔇","MfE":"𝔈","MfF":"𝔉","MfG":"𝔊","MfH":"ℌ","MfI":"ℑ","MfJ":"𝔍","MfK":"𝔎","MfL":"𝔏","MfM":"𝔐","MfN":"𝔑","MfO":"𝔒","MfP":"𝔓","MfQ":"𝔔","MfR":"ℜ","MfS":"𝔖","MfT":"𝔗","MfU":"𝔘","MfV":"𝔙","MfW":"𝔚","MfX":"𝔛","MfY":"𝔜","MfZ":"ℨ","Mfa":"𝔞","Mfb":"𝔟","Mfc":"𝔠","Mfd":"𝔡","Mfe":"𝔢","Mff":"𝔣","Mfg":"𝔤","Mfh":"𝔥","Mfi":"𝔦","Mfj":"𝔧","Mfk":"𝔨","Mfl":"𝔩","Mfm":"𝔪","Mfn":"𝔫","Mfo":"𝔬","Mfp":"𝔭","Mfq":"𝔮","Mfr":"𝔯","Mfs":"𝔰","Mft":"𝔱","Mfu":"𝔲","Mfv":"𝔳","Mfw":"𝔴","Mfx":"𝔵","Mfy":"𝔶","Mfz":"𝔷","yen":"¥","varrho":"ϱ","varkappa":"ϰ","varkai":"ϗ","varnothing":"∅","varpi":"ϖ","varphi":"ϕ","varprime":"′","varpropto":"∝","vartheta":"ϑ","vartriangleleft":"⊲","vartriangleright":"⊳","varbeta":"ϐ","varsigma":"ς","veebar":"⊻","vee":"∨","ve":"ě","vE":"Ě","vdash":"⊢","vdots":"⋮","vd":"ď","vDash":"⊨","vD":"Ď","vc":"č","vC":"Č","koppa":"ϟ","kip":"₭","ki":"į","kI":"Į","kelvin":"K","kappa":"κ","khei":"ϧ","warning":"⚠","won":"₩","wedge":"∧","wp":"℘","wr":"≀","Dei":"Ϯ","Delta":"Δ","Digamma":"Ϝ","Diamond":"◇","Downarrow":"⇓","DH":"Ð","zeta":"ζ","Eta":"Η","Epsilon":"Ε","Beta":"Β","Box":"□","Bumpeq":"≎","bbA":"𝔸","bbB":"𝔹","bbC":"ℂ","bbD":"𝔻","bbE":"𝔼","bbF":"𝔽","bbG":"𝔾","bbH":"ℍ","bbI":"𝕀","bbJ":"𝕁","bbK":"𝕂","bbL":"𝕃","bbM":"𝕄","bbN":"ℕ","bbO":"𝕆","bbP":"ℙ","bbQ":"ℚ","bbR":"ℝ","bbS":"𝕊","bbT":"𝕋","bbU":"𝕌","bbV":"𝕍","bbW":"𝕎","bbX":"𝕏","bbY":"𝕐","bbZ":"ℤ","bba":"𝕒","bbb":"𝕓","bbc":"𝕔","bbd":"𝕕","bbe":"𝕖","bbf":"𝕗","bbg":"𝕘","bbh":"𝕙","bbi":"𝕚","bbj":"𝕛","bbk":"𝕜","bbl":"𝕝","bbm":"𝕞","bbn":"𝕟","bbo":"𝕠","bbp":"𝕡","bbq":"𝕢","bbr":"𝕣","bbs":"𝕤","bbt":"𝕥","bbu":"𝕦","bbv":"𝕧","bbw":"𝕨","bbx":"𝕩","bby":"𝕪","bbz":"𝕫","Rge0":"ℝ≥0","R>=0":"ℝ≥0","nnreal":"ℝ≥0","ennreal":"ℝ≥0∞","enat":"ℕ∞","Zsqrt":"ℤ√","zsqrtd":"ℤ√","liel":"⁅","bracketl":"⁅","lier":"⁆","[-":"⁅","-]":"⁆","lsimplex":"⦋","rsimplex":"⦌","bracketr":"⁆","nhds":"𝓝","nbhds":"𝓝","X":"⨯","vectorproduct":"⨯","crossproduct":"⨯","xs":"×ˢ","coprod":"⨿","sigmaobj":"∐","xf":"×ᶠ","exf":"∃ᶠ","Yot":"Ϳ","goal":"⊢","Vdash":"⊩","Vert":"‖","Vvdash":"⊪","tiny":"⧾","miny":"⧿","heq":"≍","r!":"¡"})
  const ABBREV_PRE = new Set(), ABBREV_LONGER = new Set()
  for (const k in ABBREV) for (let i = 1; i <= k.length; i++) { ABBREV_PRE.add(k.slice(0, i)); if (i < k.length) ABBREV_LONGER.add(k.slice(0, i)) }
  // (as in VS Code: an abbreviation is replaced once the next character no longer continues it, or at once when no longer
  // one starts with it; `final`: the line is sent, an abbreviation at its end counts too. `$CURSOR` in a value: the caret
  // goes there, marked by U+E000 while typing)
  const unabbrev = (text, final) => text.replace(/\\([^\s\\]*)/g, (m, t, at) => {
    const put = v => v.replace('$CURSOR', final ? '' : '\uE000')
    let k = 0
    while (k < t.length && ABBREV_PRE.has(t.slice(0, k + 1))) k++
    if (k < t.length) return ABBREV[t.slice(0, k)] !== undefined ? put(ABBREV[t.slice(0, k)]) + t.slice(k) : m
    if (ABBREV[t] === undefined) return m
    return final || at + m.length < text.length || !ABBREV_LONGER.has(t) ? put(ABBREV[t]) : m
  })

  // What players do, for the statistics of the game (server/stats.py): which level they open, how long
  // they play it, what they solve, which lines Lean does not take, when they ask for tips. No name and
  // no address: a random id made anew with each page and kept nowhere (nothing is stored for it in the
  // browser, so no window asks for consent; the user), sent with each event to the bridge (POST /event),
  // which writes it to a file. Not from a browser driven by a program (the tests).
  const PLAYER = (() => {
    if (navigator.webdriver) return null
    return [...crypto.getRandomValues(new Uint8Array(12))].map(b => b.toString(16).padStart(2, '0')).join('')
  })()
  function track(ev, root, more = {}) {
    if (!PLAYER || !BACKEND) return
    const level = [...document.querySelectorAll('.pg-level')].indexOf(root) + 1
    const world = /([^/]+)\/?$/.exec(location.pathname)?.[1] ?? ''
    const body = JSON.stringify({ id: PLAYER, ev, world, level, lang: LANG, ...more })
    // (as text: no question of CORS before it; sent also when the page is closed)
    try { navigator.sendBeacon(BACKEND.replace(/\/$/, '') + '/event', new Blob([body], { type: 'text/plain' })) } catch {}
  }

  // Lean on the server: the answer of the bridge (an error of Lean too), or an exception when it cannot
  // be reached. Lean restarts now and then, e.g. when the game is deployed: for some seconds the answer
  // is no JSON, or none, or the server is busy; then ask again, for about 20 seconds. A request the
  // server refuses for good (too large) is not asked again, and one without an answer ends in time.
  async function leanPost(path, body) {
    let last = ''
    const t0 = Date.now()
    for (let k = 0; k < 10 && Date.now() - t0 < 60000; k++) {
      if (k) await new Promise(res => setTimeout(res, 2000))
      const ac = new AbortController(), timer = setTimeout(() => ac.abort(), 110000)
      try {
        const r = await fetch(BACKEND.replace(/\/$/, '') + path, { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify(body), signal: ac.signal })
        let j = null
        try { j = JSON.parse(await r.text()) } catch {}
        // (a context the server no longer knows: the page is older than the game on the server)
        if (j?.error?.kind === 'context') j.error.message = tr('The game was updated on the server: please reload the page (↻ Reload on the map).')
        if (j && j.error?.kind !== 'busy') return j
        last = j ? j.error.message : `HTTP ${r.status}`
        if (!j && r.status >= 400 && r.status < 500 && r.status !== 429) break
      } catch (e) {
        if (ac.signal.aborted) { last = tr('no answer in time'); break }
        last = e?.message ?? String(e)
      } finally { clearTimeout(timer) }
    }
    throw new Error(last)
  }
  // The left sides of the sums (op '+') or products (op '*') of a goal, as arguments of add_comm or
  // mul_comm: from each ` + ` to the left, over brackets, up to a sign that binds weaker (for +: also
  // over * and /), an open bracket or the start; with brackets around it where it has a space or ↑.
  function lefts(t, op) {
    // (+ and * go to the left: a + b + c is (a + b) + c, so the left side of the second + is a + b)
    const stops = ['=', '≠', '≤', '<', '≥', '>', '↔', '∧', '∨', '→', '=>', ',', ':', '⊢', ...(op === '*' ? ['+', '-'] : [])]
    const out = []
    for (let k = t.indexOf(` ${op} `); k >= 0; k = t.indexOf(` ${op} `, k + 1)) {
      let j = k, depth = 0
      while (j > 0) {
        const c = t[j - 1]
        if (')]}'.includes(c)) depth++
        else if ('([{'.includes(c)) { if (!depth) break; depth-- }
        else if (!depth && (c === '\n' || c === ',' || stops.some(w => t.slice(0, j).endsWith(` ${w} `)))) break
        j--
      }
      const a = t.slice(j, k).trim()
      // (not a cast ↑n: Lean does not know into which type, and add_comm ↑n finds nothing)
      if (!a || /^[∑∏∀∃λ↑]|^fun\b/.test(a)) continue
      // (in brackets as a whole: the bracket that opens it closes at its end, not (a + b) * (c + d))
      const whole = (() => { if (a[0] !== '(') return false; let d = 0; for (let q = 0; q < a.length; q++) { if (a[q] === '(') d++; if (a[q] === ')' && --d === 0) return q === a.length - 1 } return false })()
      out.push(/\s/.test(a) && !whole ? `(${a})` : a)
    }
    return out
  }
  // The name of a level, under which its progress is kept: the first lemma it proves, else a short
  // hash of what it asks (its statement, its quiz, its board). A second level of that name in a world
  // gets a number.
  const levelId = r => {
    const text = r.dataset.proof || r.dataset.statements || ['target', 'goal', 'table', 'inputs', 'gates', 'board'].map(k => r.dataset[k] ?? '').join('|')
    let h = 5381
    for (let i = 0; i < text.length; i++) h = ((h * 33) ^ text.charCodeAt(i)) >>> 0
    return (r.dataset.lemma ?? '').split(',')[0].trim() || '~' + h.toString(36)
  }
  const levelIds = roots => { const seen = {}; return roots.map(r => { const id = levelId(r), n = seen[id] = (seen[id] ?? 0) + 1; return n > 1 ? `${id}~${n}` : id }) }
  // (the last migration, 2026-12-20: what is kept under the number of a level moves to its name, once per world)
  const moveKeys = (path, ids) => {
    try {
      const flag = `pg:named:${path}`, head = `pg:${path}:`
      if (localStorage.getItem(flag)) return
      for (const k of Object.keys(localStorage)) {
        const m = k.startsWith(head) && /^(\d+)((?::.*)?)$/.exec(k.slice(head.length))
        if (!m) continue
        if (ids[+m[1]] != null) localStorage.setItem(head + ids[+m[1]] + m[2], localStorage.getItem(k))
        localStorage.removeItem(k)
      }
      localStorage.setItem(flag, '1')
    } catch {}
  }
  const keyOf = root => `pg:${location.pathname}:${root.dataset.id}`
  class LeanOnly {
    constructor(root, index) { this.root = root; this.index = index; this.board = root.querySelector('.pg-board'); this.key = keyOf(root) }
    get solved() { return true }
    get done() { return !!this.proof?.done }
    get canUndo() { return false }
    status() { return '' }
    render() {}
    undo() {}
    reset() {}
  }

  // A choice (`::::quiz`): which of the statements does the tactic prove? The player taps them and
  // checks; Lean (the bridge) decides each statement. Wrong: only that something is wrong. Right: what
  // Lean says about each statement. (Without Lean: the answer the level gives.)
  class Quiz {
    constructor(root, index, onSolved) {
      this.root = root; this.index = index; this.onSolved = onSolved
      const d = root.dataset
      this.tactic = d.tactic; this.statements = JSON.parse(d.statements || '[]'); this.context = d.context ?? ''
      // (the tactic as Lean gets it: the game's simp with the rules of this level's inventory)
      const names = a => { try { return new Set(JSON.parse(d[a] ?? '[]')) } catch { return new Set() } }
      this.lean = simpToLean(this.tactic, simpRulesOf(names('inventory'), names('new'), d.world))
      // (t₁; t₂: two lines for Lean, which takes one tactic per line)
        .replace(/(?<!<)\s*;\s*(?!>)/g, '\n')
      this.answer = new Set((d.answer || '').split(',').map(s => Number(s.trim()) - 1).filter(i => i >= 0))
      this.board = root.querySelector('.pg-board')
      this.key = keyOf(root)
      this.picked = new Set(); this.verdicts = null; this.msg = ''; this.busy = false; this.wrong = false
      try { for (const i of JSON.parse(localStorage.getItem(this.key + ':picked') ?? '[]')) this.picked.add(i) } catch {}
      this.render()
    }
    // (a quiz solved before: what Lean says about its statements is asked when the level is shown, not
    // for every quiz of the world when the page loads)
    onShow() {
      if (!this.solved || this.verdicts || this.asking) return
      this.asking = true
      this.ask().then(() => this.render(), () => {}).finally(() => { this.asking = false })
    }
    get solved() { try { return localStorage.getItem(this.key) === '1' } catch { return false } }
    get done() { return this.solved && !!this.verdicts && this.same() }
    get canUndo() { return false }
    get canReset() { return this.picked.size > 0 || !!this.msg }
    status() { return this.msg }
    undo() {}
    reset() { this.picked.clear(); this.msg = ''; this.wrong = false; this.save(); this.render() }
    save() { try { localStorage.setItem(this.key + ':picked', JSON.stringify([...this.picked])) } catch {} }
    same() { return this.statements.every((_, i) => this.picked.has(i) === this.verdicts[i].ok) }
    // Lean on a statement with a proof. Only what Lean says about them is a verdict: a server that is
    // busy, too slow or restarting is no "Lean does not prove this" (an exception; the quiz then says
    // that Lean cannot be reached, and Check asks again).
    async prove(s, proof) {
      for (let k = 0; ; k++) {
        const st = await leanPost('/start', { context: this.context, statement: leanStatement(s) })
        if (st.error?.kind === 'statement') return st
        if (st.error) throw new Error(st.error.message)
        const r = await leanPost('/check', { session: st.session, proof })
        // (the session gone, as Lean was restarted in between: once more)
        if (r.error?.kind === 'session' && k < 2) continue
        if (r.error) throw new Error(r.error.message)
        return r
      }
    }
    // what Lean says about each statement: proved by the tactic, or the first error
    async ask() {
      if (this.verdicts) return
      if (!BACKEND) { this.verdicts = this.statements.map((_, i) => ({ ok: this.answer.has(i), text: '' })); return }
      this.verdicts = await Promise.all(this.statements.map(async s => {
        const r = await this.prove(s, this.lean)
        if (r.error) return { ok: false, text: r.error.message }
        const bad = r.steps.flatMap(x => x.diags.filter(g => g.severity === 1).map(g => g.message.text))
        if (!bad.length && r.completed) return { ok: true, text: '' }
        // (t₁ <;> t₂ that fails: the goals t₂ does not close, with t₁ <;> try (t₂))
        const k = this.lean.lastIndexOf('<;>'), kt = this.tactic.lastIndexOf('<;>')
        if (k >= 0) {
          const r2 = await this.prove(s, `${this.lean.slice(0, k)}<;> try (${this.lean.slice(k + 3).trim()})`)
          const gs = r2.error ? [] : r2.steps[r2.steps.length - 1].goals.map(g => g.goal.text.split('\n').filter(l => !/^case /.test(l)).join('\n'))
          if (gs.length) return { ok: false, text: tr('{t} does not close:', { t: this.tactic.slice(kt + 3).trim() }) + '\n' + gs.join('\n\n') }
        }
        return { ok: false, text: bad[0] ?? tr('Goals remain.') }
      }))
    }
    async check() {
      this.busy = true; this.msg = tr('Lean is thinking …'); this.render()
      try { await this.ask() } catch (e) { this.verdicts = null; this.busy = false; this.msg = tr('Lean cannot be reached: {e}', { e: e?.message ?? String(e) }); this.render(); return }
      this.busy = false
      if (this.same()) {
        this.msg = tr('Right: this is what Lean says.')
        try { localStorage.setItem(this.key, '1') } catch {}
        this.render(); this.onSolved?.()
      } else { this.msg = tr('Not quite: at least one choice is wrong.'); this.wrong = true; this.render(); track('wrong', this.root) }
    }
    render() {
      const box = el('div', 'pg-quiz-box'), list = el('div', 'pg-quiz-list')
      const shown = this.done
      this.statements.forEach((s, i) => {
        const b = el('button', 'pg-quiz-item' + (this.picked.has(i) ? ' pg-quiz-on' : ''))
        b.type = 'button'; b.disabled = this.busy || shown; b.setAttribute('aria-pressed', String(this.picked.has(i)))
        const km = /[)\]] : /.exec(s), k = km ? km.index : -1, binders = k < 0 ? '' : s.slice(0, k + 1), stmt = (k < 0 ? s : s.slice(k + 4)).replace(/^:\s*/, '')
        b.title = binders
        b.append(el('span', 'pg-quiz-mark', this.picked.has(i) ? '☑' : '☐'), el('code', 'pg-quiz-stmt', stmt))
        b.addEventListener('click', () => { if (this.picked.has(i)) this.picked.delete(i); else this.picked.add(i); this.msg = ''; this.wrong = false; this.save(); this.render() })
        const row = el('div', 'pg-quiz-row'); row.append(b)
        if (shown) {
          const v = this.verdicts[i]
          const say = el('div', 'pg-quiz-say' + (v.ok ? ' pg-quiz-ok' : ''), v.ok ? tr('✓ Lean: proved by {t}', { t: this.tactic }) : tr('✗ Lean: not proved'))
          // (a known message of Lean as a sentence of the game, else the first lines of Lean's own)
          if (v.text) { const a = advice(v.text); say.append(a ? el('div', 'pg-quiz-err', a) : el('pre', 'pg-quiz-err', leanText(v.text).split('\n').slice(0, 6).join('\n'))) }
          row.append(say)
        }
        list.append(row)
      })
      // (the names in the tactic, `exact mass_total _`: on hover what they say, as in the inventory; on a
      // phone a tap or a long press shows it below the question)
      const code = el('code', '')
      for (const part of this.tactic.split(/([A-Za-z_][\w.']*)/)) {
        const item = part && INVENTORY.find(i => i.name === part)
        if (!item) { code.append(part); continue }
        const full = LEAN_SIGS[item.name] || item.sig || item.name
        const text = (LANG === 'de' ? item.de : item.en) ?? ''
        const s = el('span', 'pg-quiz-name' + (this.peek === item.name ? ' pg-on' : ''), part)
        s.addEventListener('pointerenter', e => { if (e.pointerType === 'mouse') hoverShow(s, full, text) })
        s.addEventListener('pointerleave', hoverHide)
        s.addEventListener('contextmenu', e => e.preventDefault())
        s.addEventListener('click', e => { if (e.pointerType === 'mouse') return; this.peek = this.peek === item.name ? null : item.name; this.render() })
        let timer = null
        const stop = () => { clearTimeout(timer); timer = null }
        s.addEventListener('pointerdown', e => { if (e.pointerType === 'mouse') return; stop(); timer = setTimeout(() => { timer = null; this.peek = item.name; this.render() }, 450) })
        for (const ev of ['pointerup', 'pointercancel']) s.addEventListener(ev, stop)
        this.peekOf ??= {}; this.peekOf[item.name] = [full, text]
        code.append(s)
      }
      const q = el('div', 'pg-quiz-q'); q.append(tr('Tap every statement that '), code, tr(' proves.'))
      if (this.peek && this.peekOf?.[this.peek]) {
        const pk = el('div', 'pg-chip-peek pg-quiz-peek')
        pk.append(el('code', 'pg-inv-sig', this.peekOf[this.peek][0]), el('div', '', this.peekOf[this.peek][1]))
        const x = el('button', 'pg-chip-x', '✕'); x.type = 'button'; x.setAttribute('aria-label', tr('Close')); x.addEventListener('click', () => { this.peek = null; this.render() })
        pk.append(x); q.append(pk)
      }
      const go = el('button', 'pg-quiz-check', tr('Check')); go.type = 'button'; go.disabled = this.busy || shown
      go.addEventListener('click', () => this.check())
      box.append(q, list, go)
      // (once answered: why, `::::hint (anchor := "solved")` in the level)
      if (shown) for (const h of this.root.querySelectorAll(':scope > .pg-text > .pg-hint[data-at="solved"]')) {
        const why = el('div', 'pg-quiz-why'); why.append(...[...h.children].map(c => c.cloneNode(true))); box.append(why)
      }
      // (a wrong choice: a red warning right at the button, until the choice changes)
      if (this.wrong && !shown) box.append(el('div', 'pg-quiz-warn', '✗ ' + tr('Not quite: at least one choice is wrong.')))
      this.board.replaceChildren(box)
      this.onRendered?.()
    }
  }
  Object.assign(DE, { 'Goals remain.': 'Es bleiben Ziele.', '{t} does not close:': '{t} schließt nicht:', 'Right: this is what Lean says.': 'Richtig: Das sagt Lean.',
    'Not quite: at least one choice is wrong.': 'Noch nicht: Mindestens eine Wahl stimmt nicht.',
    '✓ Lean: proved by {t}': '✓ Lean: bewiesen mit {t}', '✗ Lean: not proved': '✗ Lean: nicht bewiesen',
    'Tap every statement that ': 'Tippe jede Aussage an, die ', ' proves.': ' beweist.', Check: 'Prüfen' })

  // A board where the player fills in masses (`::::leanonly (board := "maps")` or `"bind"`), drawn as a
  // circuit: `coin p` at the top, wires to four fixed blocks, and under each block an output with its
  // distribution. Only the mass at `true` is filled in, the one at `false` follows. After a map
  // (`maps`), the mass at true is one of p, 1 − p, 1, 0; after a coin chosen by the first draw
  // (`bind`, `T: coin a | F: coin b`), it is `p · a + (1 − p) · b`, the two ways to true, and the
  // player fills in a and b. A tap on a field offers p, 1 − p, 1 and 0, as a theorem offers rw, apply, …
  const FILL_VALUES = ['p', '1-p', '1', '0']
  const fillText = v => ({ '1-p': '1 − p', 'p^2': 'p²', '2p-p^2': '2p − p²', 'p-p^2': 'p − p²' }[v] ?? v)
  const FILL_BOARDS = {
    // (in Discrete, before the trials: the distribution is any P, its masses P true and P false)
    maps: { kind: 'map', trial: 'p', mu: true, cols: [{ map: 'id', answer: ['p'] }, { map: 'not', answer: ['1-p'] }, { map: 'true', answer: ['1'] }, { map: 'false', answer: ['0'] }] },
    // (the coin thrown second: at T when the first draw is true, at F else; each output is connected
    // with its result, the mass at true of the second trial, from the cards below)
    bind: { kind: 'bind', trial: 'p', cards: ['2p-p^2', '1-p', 'p', 'p^2'],
      cols: [[['1', '0'], 'p'], [['p', '0'], 'p^2'], [['1', 'p'], '2p-p^2'], [['1-p', '1-p'], '1-p']].map(([k, a]) => ({ kern: k, answer: [a] })) },
  }
  Object.assign(DE, { 'Tap a field of an output to fill in its mass at true.': 'Tippe ein Feld eines Ausgangs an, um seine Masse bei true einzutragen.',
    'Task: fill in the mass at true after each map.': 'Aufgabe: Trag nach jeder Abbildung die Masse bei true ein.',
    'Task: connect each experiment with the probability that its second trial shows true.': 'Aufgabe: Verbinde jedes Experiment mit der Wahrscheinlichkeit, dass sein zweiter Versuch true zeigt.',
    'Connect each output with its result: tap the output, then the result.': 'Verbinde jeden Ausgang mit seinem Ergebnis: Tippe den Ausgang an, dann das Ergebnis.',
    'Now tap its result below.': 'Jetzt sein Ergebnis unten antippen.', 'Now tap the output it belongs to.': 'Jetzt den Ausgang antippen, zu dem es gehört.',
    'Output {k}: {c}': 'Ausgang {k}: {c}', 'Result {t}': 'Ergebnis {t}',
    'Right: every mass is where the map sends it.': 'Richtig: Jede Masse ist dort, wohin die Abbildung sie schickt.',
    'Right: two ways to true, each weighted with the first draw.': 'Richtig: Zwei Wege zu true, jeder gewichtet mit dem ersten Zug.',
    'Not quite: at least one mass is wrong.': 'Noch nicht: Mindestens eine Masse stimmt nicht.' })
  class Fill {
    constructor(root, index, onSolved) {
      this.root = root; this.index = index; this.onSolved = onSolved
      this.spec = FILL_BOARDS[root.dataset.board] ?? FILL_BOARDS.maps
      this.board = root.querySelector('.pg-board')
      this.key = keyOf(root)
      // (the values chosen: per output, one per field)
      this.picks = this.empty()
      try { const p = JSON.parse(localStorage.getItem(this.key + ':fill') ?? 'null'); if (Array.isArray(p) && p.length === this.picks.length && p.every((c, k) => Array.isArray(c) && c.length === this.picks[k].length && c.every(v => v === null || (this.spec.cards ?? FILL_VALUES).includes(v)))) this.picks = p } catch {}
      // (solved before, but nothing to show, as after a change of the board: its solution)
      if (this.solved && !this.picks.some(c => c.some(Boolean))) this.picks = this.spec.cols.map(c => [...c.answer])
      this.wrong = false; this.open = null; this.sel = null
      this.render()
    }
    // (bind: an output and a card connected; a card goes with one output only)
    tapOut(k) {
      if (this.sel?.card !== undefined) return this.connect(k, this.spec.cards[this.sel.card])
      this.sel = this.sel?.out === k ? null : { out: k }; this.render()
    }
    tapCard(i) {
      if (this.sel?.out !== undefined) return this.connect(this.sel.out, this.spec.cards[i])
      this.sel = this.sel?.card === i ? null : { card: i }; this.render()
    }
    connect(k, v) {
      this.sel = null
      this.picks.forEach((c, k2) => { if (k2 !== k && c[0] === v) c[0] = null })
      this.put(k, 0, v)
    }
    empty() { return this.spec.cols.map(c => c.answer.map(() => null)) }
    // a value as shown: p, 1 − p, 1, 0, or for a board on any P its masses P true, P false
    txt(v) { return this.spec.mu ? ({ p: 'P true', '1-p': 'P false', '1 − p': 'P false' }[v] ?? v) : fillText(v) }
    get solved() { try { return localStorage.getItem(this.key) === '1' } catch { return false } }
    // (what is on the board now: as for a circuit, it can be played again after it was solved)
    get right() { return this.spec.cols.every((col, k) => col.answer.every((a, j) => this.picks[k][j] === a)) }
    get done() { return this.right }
    get canUndo() { return false }
    get canReset() { return this.picks.some(c => c.some(Boolean)) }
    status() {
      if (this.right) return this.rightText()
      if (this.wrong) return tr('Not quite: at least one mass is wrong.')
      if (this.spec.kind !== 'bind') return tr('Tap a field of an output to fill in its mass at true.')
      return tr(this.sel?.out !== undefined ? 'Now tap its result below.' : this.sel?.card !== undefined ? 'Now tap the output it belongs to.' : 'Connect each output with its result: tap the output, then the result.')
    }
    rightText() { return this.spec.kind === 'bind' ? tr('Right: two ways to true, each weighted with the first draw.') : tr('Right: every mass is where the map sends it.') }
    undo() {}
    reset() { this.picks = this.empty(); this.wrong = false; this.open = null; this.sel = null; this.save(); this.render() }
    save() { try { localStorage.setItem(this.key + ':fill', JSON.stringify(this.picks)) } catch {} }
    // the mass at true of output k (null while a field is empty): the value, or p · a + (1 − p) · b
    mass(k) {
      const v = this.picks[k]
      if (v.some(x => x === null)) return null
      return parsePoly1(v[0])
    }
    put(c, i, v) {
      this.picks[c][i] = v; this.open = null; this.wrong = false; this.save()
      if (this.picks.every(p => p.every(Boolean))) {
        if (this.right) {
          try { localStorage.setItem(this.key, '1') } catch {}
          this.render(); this.onRendered?.(); this.onSolved?.(); return
        }
        this.wrong = true
        track('wrong', this.root)
      }
      this.render()
    }
    // a field to fill in: dashed while empty; a tap opens the choice
    field(k, j, x, y, w, h) {
      const v = this.picks[k][j], f = svg('g', { class: 'pg-fill-field' + (this.open?.[0] === k && this.open?.[1] === j ? ' pg-fill-open' : ''), 'data-col': k, 'data-i': j, 'data-answer': this.spec.cols[k].answer[j], 'data-value': v ?? '' })
      f.append(svg('rect', { class: 'pg-cslot' + (v ? ' pg-cslot-full' : ''), x, y, width: w, height: h, rx: 6 }))
      f.append(svg('text', { class: v ? 'pg-tmass pg-fill-v' + (this.spec.mu ? ' pg-fill-mu' : '') + (this.right ? ' pg-tmass-ok' : '') : 'pg-cfield pg-cfield-empty', x: x + w / 2, y: y + h / 2 + 5, 'text-anchor': 'middle' }, v ? this.txt(v) : '?'))
      const tap = () => { this.open = this.open?.[0] === k && this.open?.[1] === j ? null : [k, j]; this.render() }
      f.addEventListener('click', ev => { ev.stopPropagation(); tap() })
      keyed(f, `fill:${k}:${j}`, tr('Field {t}: {c}', { t: `${k + 1}.${j + 1}`, c: v ? this.txt(v) : '?' }), tap)
      return f
    }
    // the second coin: T and F, each with its coin, as the coin of a later stage in a circuit
    kernBlock(kern, x, y, w, h) {
      const g = svg('g', { class: 'pg-cinput pg-cwait pg-fill-kern' }), top = y - h / 2
      const cx = i => x + (i ? w / 4 : -w / 4), yf = top + 24, fw = w / 2 - 8, fh = h - 30
      g.append(svg('rect', { class: 'pg-cbody', x: x - w / 2, y: top, width: w, height: h, rx: 10 }))
      g.append(svg('path', { class: 'pg-cbr pg-cbr-c', d: `M ${x} ${top} V ${top + 9}` }))
      ;[0, 1].forEach(i => {
        g.append(svg('path', { class: 'pg-cbr pg-cbr-c', d: `M ${x} ${top + 9} H ${cx(i)} V ${yf} M ${cx(i) - 4} ${yf - 5} L ${cx(i)} ${yf} L ${cx(i) + 4} ${yf - 5}` }))
        g.append(svg('text', { class: 'pg-cbr-label', x: cx(i) + (i ? 9 : -9), y: top + 20, 'text-anchor': 'middle' }, i ? 'F' : 'T'))
        // (the coin with its bars; below its name as on the blocks of the circuits, small (in Discrete: P,
        // P.map not, dirac true, dirac false); elsewhere its mass at true)
        const d = distGlyph(kern[i], cx(i) - fw / 2, yf, fw, fh); d.querySelector('text')?.remove()
        g.append(svg('rect', { class: 'pg-cslot pg-cslot-full', x: cx(i) - fw / 2, y: yf, width: fw, height: fh, rx: 6 }), d)
        g.append(svg('text', { class: 'pg-cfield' + (MU_PAGE ? ' pg-cfield-name' : ''), x: cx(i), y: yf + fh - 3, 'text-anchor': 'middle' }, MU_PAGE ? distName(kern[i]) : fillText(kern[i])))
      })
      g.append(svg('circle', { class: 'pg-cport', cx: x, cy: top, r: 9 }), svg('circle', { class: 'pg-cport', cx: x, cy: top + h, r: 7 }))
      return g
    }
    render() {
      const bind = this.spec.kind === 'bind', n = this.spec.cols.length, W = CW, xs = this.spec.cols.map((_, k) => W * (2 * k + 1) / (2 * n))
      const gy = 196, gw = bind ? 116 : 100, gh = bind ? 88 : 76, oy = 292, ow = 114, rh = 24, hist = 64
      const oh = bind ? 170 : 132, cy = oy + oh + 46, ch = 36, chw = 96, H = bind ? cy + ch + 16 : oy + oh + 18
      const s = svg('svg', { viewBox: `0 0 ${W} ${H}`, class: 'pg-svg pg-csvg pg-fill-svg' + (this.right ? ' pg-done' : '') })
      s.append(svg('rect', { class: 'pg-cbg', x: 0, y: 0, width: W, height: H }))
      // the coin on top: its block with the two bars, as an input of a circuit
      const top = { x: W / 2, y: 48 }, out0 = { x: top.x, y: top.y + 30 }
      // the wires: from the coin to each block, from each block to its output
      xs.forEach(x => {
        s.append(svg('path', { class: 'pg-cwire', d: wirePath(out0, { x, y: gy - gh / 2 }) }))
        s.append(svg('path', { class: 'pg-cwire', d: wirePath({ x, y: gy + gh / 2 }, { x, y: oy }) }))
      })
      const coinG = svg('g', { class: 'pg-cinput' })
      const glyph = distGlyph(this.spec.trial, top.x - 34, top.y - 23, 68, 46)
      // (any P: its bars, drawn for an example, and its name)
      if (this.spec.mu) { glyph.querySelector('text')?.remove(); glyph.append(svg('text', { class: 'pg-cfield', x: top.x, y: top.y + 20, 'text-anchor': 'middle' }, 'P')) }
      coinG.append(svg('rect', { class: 'pg-cslot pg-cslot-full pg-cinput-block', x: top.x - 34, y: top.y - 23, width: 68, height: 46, rx: 6 }), glyph)
      coinG.append(svg('line', { class: 'pg-cinput-stem', x1: top.x, y1: top.y + 23, x2: top.x, y2: out0.y }))
      coinG.append(svg('circle', { class: 'pg-cport', cx: out0.x, cy: out0.y, r: 7 }))
      s.append(coinG)
      this.spec.cols.forEach((col, k) => {
        const x = xs[k]
        if (bind) s.append(this.kernBlock(col.kern, x, gy, gw, gh))
        else {
          // the map: a block with its picture and its name
          const g = svg('g', { class: 'pg-cblock pg-cblock-fixed pg-fill-map' })
          g.append(svg('rect', { x: x - gw / 2, y: gy - gh / 2, width: gw, height: gh, rx: 12 }))
          g.append(svg('rect', { class: 'pg-cslot pg-cslot-full', x: x - 25, y: gy - gh / 2 + 8, width: 50, height: 34, rx: 6 }), mapGlyph(col.map, x - 25, gy - gh / 2 + 8, 50, 34))
          g.append(svg('text', { class: 'pg-clabel', x, y: gy + gh / 2 - 10, 'text-anchor': 'middle' }, tr(MAPS[col.map].label)))
          g.append(svg('circle', { class: 'pg-cport', cx: x, cy: gy - gh / 2, r: 9 }), svg('circle', { class: 'pg-cport', cx: x, cy: gy + gh / 2, r: 7 }))
          s.append(g)
        }
        // its output: the histogram of the masses (for the p of the picture), the masses, the fields
        const og = svg('g', { class: 'pg-coutput' }), x0 = x - ow / 2, cw = (ow - 8) / 2, cx = j => x0 + 4 + cw / 2 + j * cw
        og.append(svg('rect', { class: 'pg-cbox', x: x0, y: oy, width: ow, height: oh, rx: 14 }))
        const base = oy + 8 + hist, hh = hist - 6, bw = Math.min(26, cw - 14), m = this.mass(k)
        og.append(svg('line', { class: 'pg-chist-axis', x1: x0 + 6, y1: base, x2: x0 + ow - 6, y2: base }))
        const ms = m ? [ONE.sub(m), m] : [null, null]
        ;['false', 'true'].forEach((b, j) => {
          if (ms[j]) { const v = Math.max(0, Math.min(1, ms[j].value(P))); og.append(svg('rect', { class: 'pg-chist-out pg-chist-' + b, x: cx(j) - bw / 2, y: base - v * hh, width: bw, height: Math.max(0.5, v * hh) })) }
          og.append(svg('text', { class: 'pg-tmass', x: cx(j), y: base + rh / 2 + 4, 'text-anchor': 'middle' }, b))
        })
        const fy = base + rh + 2
        // (the mass at false follows from the one at true; after bind, the one at true is computed too)
        if (!bind) {
          og.append(svg('text', { class: 'pg-tmass pg-fill-auto' + (this.spec.mu ? ' pg-fill-mu' : '') + (this.right ? ' pg-tmass-ok' : ''), x: cx(0), y: fy + rh / 2 + 7, 'text-anchor': 'middle' }, ms[0] ? this.txt(showPoly(ms[0])) : '·'))
          og.append(this.field(k, 0, cx(1) - cw / 2 + 2, fy, cw - 4, rh + 4))
        } else {
          // (the mass at true, filled in, in a row of its own, as 2p − p² is wide; below it the mass at false)
          const lx = x0 + 8, fx = x0 + 44, fw = ow - 50, y2 = fy + rh + 12
          og.append(svg('text', { class: 'pg-fill-eq', x: lx, y: fy + rh / 2 + 6 }, 'true'))
          // (what is connected, not tapped here: the whole output is tapped)
          const v = this.picks[k][0]
          og.append(svg('rect', { class: 'pg-cslot' + (v ? ' pg-cslot-full' : ''), x: fx, y: fy, width: fw, height: rh + 4, rx: 6 }))
          og.append(svg('text', { class: v ? 'pg-tmass pg-fill-v' + (this.right ? ' pg-tmass-ok' : '') : 'pg-cfield pg-cfield-empty', x: fx + fw / 2, y: fy + rh / 2 + 7, 'text-anchor': 'middle' }, v ? this.txt(v) : '?'))
          og.append(svg('text', { class: 'pg-fill-eq', x: lx, y: y2 + rh / 2 + 6 }, 'false'))
          og.append(svg('circle', { class: 'pg-cport' + (this.sel?.out === k ? ' pg-cport-sel' : this.sel?.card !== undefined ? ' pg-cport-cand' : ''), cx: x, cy: oy + oh, r: 8 }))
          og.style.cursor = 'pointer'; og.dataset.answer = this.spec.cols[k].answer[0]
          og.addEventListener('click', ev => { ev.stopPropagation(); this.tapOut(k) })
          keyed(og, `out:${k}`, tr('Output {k}: {c}', { k: k + 1, c: v ? this.txt(v) : '?' }), () => this.tapOut(k), () => { this.picks[k][0] = null; this.wrong = false; this.save(); this.render() })
          og.append(svg('text', { class: 'pg-tmass pg-fill-auto' + (this.right ? ' pg-tmass-ok' : ''), x: fx + fw / 2, y: y2 + rh / 2 + 6, 'text-anchor': 'middle' }, ms[0] ? showPoly(ms[0]) : '·'))
        }
        og.append(svg('circle', { class: 'pg-cport', cx: x, cy: oy, r: 9 }))
        s.append(og)
      })
      // bind: the results below, each to be connected with its output, and the wires drawn so far
      if (bind) this.spec.cards.forEach((v, i) => {
        const x = xs[i], k = this.picks.findIndex(c => c[0] === v)
        if (k >= 0) s.append(svg('path', { class: 'pg-cwire', d: wirePath({ x: xs[k], y: oy + oh }, { x, y: cy }) }))
        const g = svg('g', { class: 'pg-cblock pg-fill-card' + (this.sel?.card === i ? ' pg-fill-card-sel' : ''), 'data-value': v })
        g.append(svg('rect', { x: x - chw / 2, y: cy, width: chw, height: ch, rx: 10 }))
        g.append(svg('text', { class: 'pg-tmass pg-fill-v', x, y: cy + ch / 2 + 6, 'text-anchor': 'middle' }, this.txt(v)))
        g.append(svg('circle', { class: 'pg-cport' + (this.sel?.card === i ? ' pg-cport-sel' : this.sel?.out !== undefined ? ' pg-cport-cand' : ''), cx: x, cy, r: 8 }))
        g.style.cursor = 'pointer'
        g.addEventListener('click', ev => { ev.stopPropagation(); this.tapCard(i) })
        keyed(g, `card:${i}`, tr('Result {t}', { t: this.txt(v) }), () => this.tapCard(i))
        s.append(g)
      })
      s.addEventListener('click', () => { if (this.open || this.sel) { this.open = null; this.sel = null; this.render() } })
      const task = el('div', 'pg-task'); task.append(el('b', '', tr(bind ? 'Task: connect each experiment with the probability that its second trial shows true.' : 'Task: fill in the mass at true after each map.')))
      const wrap = el('div', 'pg-fill-wrap'); wrap.append(s)
      showBoard(this, [task, wrap, ...(this.wrong ? [el('div', 'pg-quiz-warn', '✗ ' + tr('Not quite: at least one mass is wrong.'))] : [])])
      // (the whole board in sight, as a circuit: no wider than its height allows, on a phone too)
      const fitFill = () => {
        // (the room: from the top of the board to the bottom of the level as shown, less a warning below)
        if (!s.isConnected || this.root.hidden || !this.root.clientHeight) return
        const warn = this.board.querySelector('.pg-quiz-warn')?.offsetHeight ?? 0
        const room = this.root.getBoundingClientRect().bottom - s.getBoundingClientRect().top - warn - 14
        if (room > 0) { s.style.maxWidth = `${Math.max(200, Math.floor(room * W / H))}px`; s.style.marginInline = 'auto'; s.style.display = 'block' }
      }
      this.fitFill = fitFill; requestAnimationFrame(fitFill)
      if (!this.fitObs && 'ResizeObserver' in window) { this.fitObs = new ResizeObserver(() => this.fitFill?.()); this.fitObs.observe(this.board) }
      // the choice at the field tapped: p, 1 − p, 1, 0, as the choice of rw, apply, ⋯ at a theorem
      if (this.open) {
        const [k, j] = this.open, pop = el('span', 'pg-chip-pop pg-fill-pop')
        for (const v of this.spec.values ?? FILL_VALUES) {
          const c = el('button', 'pg-chip pg-chip-choice', this.txt(v)); c.type = 'button'; c.dataset.value = v
          onTap(c, ev => { ev.stopPropagation(); this.put(k, j, v) })
          pop.append(c)
        }
        const x = el('button', 'pg-chip-x', '✕'); x.type = 'button'; x.setAttribute('aria-label', tr('Close')); x.addEventListener('click', ev => { ev.stopPropagation(); this.open = null; this.render() })
        pop.append(x); wrap.append(pop)
        const field = s.querySelector(`.pg-fill-field[data-col="${k}"][data-i="${j}"]`)
        requestAnimationFrame(() => {
          const r = field.getBoundingClientRect(), wr = wrap.getBoundingClientRect(), pw = pop.offsetWidth
          pop.style.left = Math.max(0, Math.min(wr.width - pw, r.left + r.width / 2 - wr.left - pw / 2)) + 'px'
          pop.style.top = (r.top - wr.top - pop.offsetHeight - 6) + 'px'
          pop.style.visibility = 'visible'
        })
      }
    }
  }

  class Circuit {
    constructor(root, index, onSolved) {
      this.root = root; this.index = index; this.onSolved = onSolved
      const d = root.dataset
      // (`size := "big"`: a larger board, for many gates)
      this.big = d.size === 'big'; this.CW = this.big ? 760 : CW; this.CH = this.big ? 700 : CH
      // (`height := "420"`: the height of the board of this level, the width stays)
      if (Number(d.height) > 0) this.CH = Math.max(300, Number(d.height))
      const ins = d.inputs.split(/\s+/).filter(Boolean)
      this.names = ins
      this.gates = d.gates.split(',').map(g => g.trim()).filter(g => GATES[g])
      // the target: a value per row, `0`/`1` for false/true, or numbers after `nat` (`nat 0112`)
      this.natOut = /^nat\s/.test(d.table ?? '')
      this.table = (d.table ?? '').replace(/^nat\s+/, '').replace(/\s+/g, '')
      this.goal = d.goal ?? ''
      // (`shape`: the circuit as the statement of the level has it, `x || !x`)
      this.shape = d.shape ?? ''
      // (what lies on the board from the start and cannot be removed: `a=not; x>a.0`, gates and wires as in `play`)
      this.fixedGates = []; this.fixedWires = []
      for (const t of (d.start ?? '').split(';').map(t => t.trim()).filter(Boolean)) {
        // (`a=toNat@120,160`: where it lies; else one below the other in the middle)
        let m = /^(\w+)=(\w+)(?:@(\d+),(\d+))?$/.exec(t)
        if (m && GATES[m[2]]) { const k = this.fixedGates.length; this.fixedGates.push({ id: m[1], kind: m[2], x: m[3] ? Number(m[3]) : this.CW / 2, y: m[4] ? Number(m[4]) : 160 + 100 * k, fixed: true }); continue }
        m = /^(\w+)>(\w+)(?:\.(\d+))?$/.exec(t)
        if (m) this.fixedWires.push({ from: m[1], to: m[2], i: Number(m[3] ?? 0), fixed: true })
      }
      this.coins = (d.coins ?? '').split(/\s+/).filter(Boolean)
      this.random = this.coins.length > 0
      // a coin thrown after others, which coin depending on a wire (bind): `q|r` is
      // `if c then coin q else coin r`, with `c` what the player wires into it (`0`, `1`: pure false, true)
      // (`?|?`: the fields are open, the player puts a distribution into each)
      this.ctl0 = this.random ? this.coins.map(c => (c.includes('|') ? c.split('|') : null)) : ins.map(() => null)
      this.binds = this.ctl0.some(Boolean)
      this.openFields = this.ctl0.some(c => c?.includes('?'))
      this.target = this.random ? parseDist(d.target) : null
      this.board = root.querySelector('.pg-board')
      this.key = keyOf(root)
      this.row = null; this.sel = null; this.selWire = null; this.selBlock = null
      this.history = []
      this.load()
      this.render()
    }
    get solved() { try { return localStorage.getItem(this.key) === '1' } catch { return false } }

    // ---- the circuit: the fixed blocks (inputs, output) and the gates and wires of the player
    // the coins of a waiting coin: as the level says, or as the player chose (null: still open)
    get ctl() { return this.ctl0.map((c, k) => c && c.map((v, i) => (v === '?' ? (this.picks?.[k]?.[i] ?? null) : v))) }
    // what lies beside the board: the gates, and with open fields the distributions for them
    get paletteKinds() { return this.openFields ? [...this.gates, ...DISTS.map(d => 'dist:' + d)] : this.gates }
    load() {
      let saved = null
      try { saved = JSON.parse(localStorage.getItem(this.key + ':circuit') ?? 'null') } catch {}
      this.gatesOn = saved?.gates ?? []   // { id, kind, x, y }
      this.wires = saved?.wires ?? []     // { from: id, to: id, i }
      this.putFixed()
      this.seq = saved?.seq ?? 1
      this.picks = saved?.picks ?? {}     // the coins in the open fields of waiting coins: { k: [T, F] }
      // (what was saved before the level changed: gates of kinds it has not, wires to what is not there)
      this.gatesOn = this.gatesOn.filter(g => GATES[g.kind] && !this.names.includes(g.id) && g.id !== 'out')
      this.wires = this.wires.filter(w => (this.names.includes(w.from) || this.block(w.from)) && (w.to === 'out' || this.block(w.to) || this.ctl[this.names.indexOf(w.to)]) && w.i < this.inputsOf(w.to))
    }
    // the fixed gates and wires: there, whatever was saved
    putFixed() {
      for (const f of this.fixedGates) if (!this.block(f.id)) this.gatesOn.unshift({ ...f })
      for (const f of this.fixedWires) if (!this.wires.some(w => w.from === f.from && w.to === f.to && w.i === f.i)) { this.wires = this.wires.filter(w => !(w.to === f.to && w.i === f.i)); this.wires.unshift({ ...f }) }
    }
    save() { try { localStorage.setItem(this.key + ':circuit', JSON.stringify({ gates: this.gatesOn, wires: this.wires, seq: this.seq, picks: this.picks })) } catch {} }
    inputAt(k) {
      // (a coin thrown after others, which coin depending on a wire: below the coin it waits on, when that is a coin of the top row and has a column of its
      // own, as in `p ?|? p ?|?`; else in the middle, one below the other)
      if (this.ctl0?.[k] && this.random) {
        const tops = this.names.filter((_, j) => !this.ctl0[j]), from = this.wires?.find(w => w.to === this.names[k])?.from
        if (tops.length > 1 && tops.includes(from)) {
          const below = this.names.slice(0, k).filter((x, j) => this.ctl0[j] && this.wires.find(w => w.to === x)?.from === from).length
          return { x: this.inputAt(this.names.indexOf(from)).x, y: 185 + 140 * below }
        }
        // (a fixed gate before the first waiting coin, `a=not; x>a.0; a>y.0`: the coins one row lower)
        const gated = this.fixedWires.some(w => this.fixedGates.some(g => g.id === w.from) && this.ctl0[this.names.indexOf(w.to)])
        return { x: this.CW / 2, y: 185 + (gated ? 90 : 0) + 140 * this.ctl0.slice(0, k).filter(Boolean).length }
      }
      const top = this.names.map((_, j) => j).filter(j => !this.ctl?.[j]), r = top.indexOf(k)
      return { x: this.CW * (r + 1) / (top.length + 1), y: 48 }
    }
    // the output box: with a truth table as target, the target drawn in it (a column per row)
    outBox() {
      if (this.random) {
        // the target on the board: a column for each value, its mass in the target and in the output
        const t = this.target, keys = axis(t.space, [...t.mass.keys()])
        const longest = Math.max(...keys.map(k => String(t.mass.get(k) ?? ZERO).length), 3)
        const cols = keys.length, cw = Math.max(46, Math.min(Math.floor((this.CW - 104) / cols), longest * 8 + 14)), rh = 24
        // (a long mass that would need a small font: in lines, one summand a line, as in Counting with
        // three coins of their own; the rows of the target and the output grow with it)
        const lines = Math.floor((cw - 4) / (longest * 0.62)) >= 11 ? 1 : Math.max(...keys.map(k => massLines(String(t.mass.get(k) ?? ZERO)).length))
        const rhT = rh + (lines - 1) * MASS_LH
        // (above the masses a small histogram: the target dashed, the output filled, for the p of the picture)
        const hist = 64, h = 12 + hist + rh + 2 * rhT + 8, w = 84 + cols * cw + 12
        return { x: this.CW / 2, top: this.CH - 12 - h, w, h, cw, rh, rhT, lines, keys, hist }
      }
      // (few rows: bigger coins)
      const n = this.names.length, cols = this.rows.length, cw = cols <= 4 ? 32 : 22, rh = cols <= 4 ? 28 : 20
      const h = 14 + n * rh + 10 + 2 * (rh + 4) + 6, w = 84 + cols * cw + 12
      return { x: this.CW / 2, top: this.CH - 12 - h, w, h, cw, rh }
    }
    // a coin that waits, drawn as the bind gate: the fields T and F hold the coins (`coin p`, `pure true`),
    // the wire on top chooses the field (in the row shown the other one fades); no input at the side:
    // the coin in the field chosen is thrown. Its output, below, is the coin `y`.
    waitingCoin(x, k, a, vals, addPort) {
      const g = svg('g', { class: 'pg-cinput pg-cwait' }), top = a.y - CTLH / 2, w = this.wireTo(x, 0)
      const on = vals && w ? vals[w.from] : null
      const off = i => on !== null && on !== undefined && (on ? 1 : 0) === i
      const cx = i => a.x + (i ? 40 : -40), yf = top + 26, fw = 70, fh = 52
      g.append(svg('rect', { class: 'pg-cbody', x: a.x - CTLW / 2, y: top, width: CTLW, height: CTLH, rx: 10 }))
      g.append(svg('path', { class: 'pg-cbr pg-cbr-c', d: `M ${a.x} ${top} V ${top + 10}` }))
      ;[0, 1].forEach(i => {
        const c = this.ctl[k][i], open = this.ctl0[k][i] === '?'
        g.append(svg('path', { class: 'pg-cbr pg-cbr-c' + (off(i) ? ' pg-cbr-off' : ''), d: `M ${a.x} ${top + 10} H ${cx(i)} V ${yf} M ${cx(i) - 4} ${yf - 5} L ${cx(i)} ${yf} L ${cx(i) + 4} ${yf - 5}` }))
        g.append(svg('text', { class: 'pg-cbr-label' + (off(i) ? ' pg-cbr-off' : ''), x: cx(i) + (i ? 10 : -10), y: top + 22, 'text-anchor': 'middle' }, i ? 'F' : 'T'))
        const f = svg('g', { class: 'pg-cwfield' + (off(i) ? ' pg-cbr-off' : '') + (open ? ' pg-cwfield-open' : '') })
        f.append(svg('rect', { class: 'pg-cslot' + (c ? ' pg-cslot-full' : ''), x: cx(i) - fw / 2, y: yf, width: fw, height: fh, rx: 6 }), distGlyph(c, cx(i) - fw / 2, yf, fw, fh))
        if (open) {
          f.addEventListener('click', ev => { if (this.sel) return; ev.stopPropagation(); this.cycleField(k, i) })
          keyed(f, `field:${k}:${i}`, tr('Field {t} of {x}', { t: i ? 'F' : 'T', x }), () => { if (!this.sel) this.cycleField(k, i) })
        }
        g.append(f)
      })
      // (its name below, and in the row shown its value)
      const v = vals?.[x] ?? null
      g.append(svg('text', { class: 'pg-cname', x: a.x + CTLW / 2 - 6, y: a.y + CTLH / 2 - 6, 'text-anchor': 'end' }, v === null || v === undefined ? x : `${x} = ${v ? 'T' : 'F'}`))
      addPort(g, x, 'out')
      addPort(g, x, 'in', 0)
      g.addEventListener('click', ev => { if (!ev.target.closest('.pg-cport')) this.tapOut(x) })
      return g
    }
    block(id) { return this.gatesOn.find(g => g.id === id) }
    // where a port is: outputs below a block, inputs above it
    port(id, kind, i = 0) {
      const k = this.names.indexOf(id)
      if (k >= 0 && this.random && this.ctl[k]) { const a = this.inputAt(k); return kind === 'in' ? { x: a.x, y: a.y - CTLH / 2 } : { x: a.x, y: a.y + CTLH / 2 } }
      if (k >= 0) { const a = this.inputAt(k); return kind === 'in' ? { x: a.x, y: a.y - 30 } : { x: a.x, y: a.y + 30 } }
      if (id === 'out') { const b = this.outBox(); return { x: b.x, y: b.top } }
      const g = this.block(id), n = GATES[g.kind].n
      const H = GH2
      return kind === 'out' ? { x: g.x, y: g.y + H / 2 } : { x: g.x - GW / 2 + GW * (i + 1) / (n + 1), y: g.y - H / 2 }
    }
    inputsOf(id) { const k = this.names.indexOf(id); return id === 'out' ? 1 : k >= 0 ? (this.ctl[k] ? 1 : 0) : GATES[this.block(id).kind].n }
    typeOut(id) { return this.names.includes(id) ? 'bool' : gateOut(this.block(id).kind) }
    typeIn(id, i) { return id === 'out' ? null : this.names.includes(id) ? 'bool' : gateIn(this.block(id).kind, i) }
    // the coins a block depends on
    deps(id, seen = new Set()) {
      if (seen.has(id)) return seen; seen.add(id)
      for (const w of this.wires) if (w.to === id) this.deps(w.from, seen)
      return seen
    }
    fits(from, to, i) { const t = this.typeIn(to, i); return t === null || t === this.typeOut(from) }
    wireTo(id, i) { return this.wires.find(w => w.to === id && w.i === i) }
    // whether `to` reaches `from` along the wires (a wire from `from` to `to` would close a circle)
    reaches(from, to) {
      const seen = new Set(), stack = [to]
      while (stack.length) { const b = stack.pop(); if (b === from) return true; if (seen.has(b)) continue; seen.add(b); for (const w of this.wires) if (w.from === b) stack.push(w.to) }
      return false
    }
    change(f) {
      this.history.push(JSON.stringify({ gates: this.gatesOn, wires: this.wires, seq: this.seq, picks: this.picks }))
      f(); this.save(); this.sel = null; this.selWire = null; this.selBlock = null
      this.render(); this.check()
    }
    undo() { const h = this.history.pop(); if (!h) return; const o = JSON.parse(h); this.gatesOn = o.gates; this.wires = o.wires; this.seq = o.seq; this.picks = o.picks ?? {}; this.save(); this.render(); this.check() }
    // (something on the board beyond what the level starts with: also after a reload, with no history)
    get canReset() { return this.gatesOn.length > this.fixedGates.length || this.wires.length > this.fixedWires.length || Object.values(this.picks ?? {}).some(p => p.some(Boolean)) }
    // (the level from scratch: what is stored of it goes too, also that it was solved)
    reset() {
      if (!this.canReset) return
      this.change(() => { this.gatesOn = []; this.wires = []; this.seq = 1; this.picks = {}; this.putFixed() })
      try { localStorage.removeItem(this.key) } catch {}
      this.render(); this.onSolved?.(false)
    }
    get canUndo() { return this.history.length > 0 }
    // a gate: where it is dropped, or in the first free place
    addGate(kind, at) {
      if (kind.startsWith('dist:')) return this.putDist(kind.slice(5), at)
      if (!at) {
        const spots = []
        // (one below the other first: a chain of gates runs straight down)
        for (const x of this.big ? [this.CW / 2, this.CW / 2 - 220, this.CW / 2 + 220] : [this.CW / 2, this.CW / 2 - 135, this.CW / 2 + 135]) for (const y of this.binds ? [265, 345, 420, 500, 580] : this.big ? [170, 280, 385, 490] : [160, 260, 360]) spots.push({ x, y })
        // (not on a coin that waits, nor right below it: its output stays free)
        const boxes = this.random ? this.names.map((_, k) => k).filter(k => this.ctl0[k]).map(k => this.inputAt(k)) : []
        const clear = s => !boxes.some(b => Math.abs(b.x - s.x) < (CTLW + GW) / 2 + 10 && s.y - GH2 / 2 < b.y + CTLH / 2 + 40 && s.y + GH2 / 2 > b.y - CTLH / 2 - 10)
        at = spots.filter(s => s.y + GH2 / 2 + 30 <= this.outBox().top && clear(s)).find(s => !this.gatesOn.some(g => Math.abs(g.x - s.x) < GW && Math.abs(g.y - s.y) < GH2 + 20)) ?? { x: this.CW / 2, y: this.CH / 2 }
      }
      const c = this.clamp(at)
      this.change(() => { this.gatesOn.push({ id: `g${this.seq++}`, kind, x: c.x, y: c.y }) })
    }
    // a distribution into an open field of a waiting coin: where it is dropped, or a tap: the first empty one
    putDist(c, at) {
      const ks = this.names.map((_, k) => k).filter(k => this.ctl0[k]?.includes('?'))
      let k = null, i = 0
      if (at) {
        k = ks.find(j => { const a = this.inputAt(j); return Math.abs(at.x - a.x) <= CTLW / 2 + 10 && Math.abs(at.y - a.y) <= CTLH / 2 + 10 }) ?? null
        if (k !== null) i = at.x > this.inputAt(k).x ? 1 : 0
      } else {
        for (const j of ks) { const e = [0, 1].find(f => this.ctl0[j][f] === '?' && !this.picks?.[j]?.[f]); if (e !== undefined) { k = j; i = e; break } }
      }
      if (k === null || this.ctl0[k][i] !== '?') { this.flash(tr('Drag the trial into a field, T or F.')); return }
      this.change(() => { const p = [...(this.picks[k] ?? [null, null])]; p[i] = c; this.picks = { ...this.picks, [k]: p } })
    }
    cycleField(k, i) {
      this.change(() => { const p = [...(this.picks[k] ?? [null, null])]; p[i] = DISTS[(DISTS.indexOf(p[i]) + 1) % DISTS.length]; this.picks = { ...this.picks, [k]: p } })
    }
    clamp(a) { const H = GH2; return { x: Math.max(GW / 2 + 6, Math.min(this.CW - GW / 2 - 6, a.x)), y: Math.max(90 + H / 2, Math.min(this.outBox().top - H / 2 - 30, a.y)) } }
    connect(from, to, i) {
      const kc = this.names.indexOf(to)
      if (kc >= 0 && [...this.deps(from)].some(d => this.names.indexOf(d) >= kc)) { this.flash(tr('The trial {y} can only depend on the trials drawn before it.', { y: to })); this.sel = null; this.render(); return }
      if (from === to || this.reaches(from, to)) { this.flash(tr('That would go round in a circle.')); this.sel = null; this.render(); return }
      if (!this.fits(from, to, i)) {
        this.flash(tr(this.typeOut(from) === 'nat' ? 'A number does not fit into an input for a trial.' : 'A trial does not fit into an input for a number (first toNat).'))
        this.sel = null; this.render(); return
      }
      // (an output with a wire of the level feeds that wire only: the level's start is not gone round)
      if (this.wires.some(w => w.fixed && w.from === from)) { this.flash(tr('{x} is wired by the level; it stays so.', { x: from })); this.sel = null; this.render(); return }
      if (this.wireTo(to, i)?.fixed) { this.flash(tr('This wire belongs to the level; it stays.')); this.sel = null; this.render(); return }
      this.change(() => { this.wires = this.wires.filter(w => !(w.to === to && w.i === i)); this.wires.push({ from, to, i }) })
    }
    tapOut(id) {
      this.selWire = null; this.selBlock = null
      if (this.sel?.kind === 'in') return this.connect(id, this.sel.id, this.sel.i)
      this.sel = this.sel?.kind === 'out' && this.sel.id === id ? null : { kind: 'out', id }
      this.render()
    }
    tapIn(id, i) {
      this.selWire = null; this.selBlock = null
      if (this.sel?.kind === 'out') return this.connect(this.sel.id, id, i)
      this.sel = this.sel?.kind === 'in' && this.sel.id === id && this.sel.i === i ? null : { kind: 'in', id, i }
      this.render()
    }
    // a tapped gate: completes a chosen port with its own (its first free input), else offers ✕
    tapGate(id) {
      // a second tap on it: ✕ (to remove it)
      if (this.sel?.kind === 'out' && this.sel.id === id) { this.sel = null; this.selBlock = this.block(id).fixed ? null : id; this.selWire = null; return this.render() }
      if (this.sel?.kind === 'out') { const n = this.inputsOf(id); const i = [...Array(n).keys()].find(i => !this.wireTo(id, i)) ?? 0; if (n) return this.connect(this.sel.id, id, i) }
      if (this.sel?.kind === 'in') return this.connect(id, this.sel.id, this.sel.i)
      if (this.selBlock === id) { this.selBlock = null; return this.render() }
      // a first tap chooses its output, for a wire from it
      this.sel = { kind: 'out', id }; this.selBlock = null; this.selWire = null
      this.render()
    }

    // ---- what the circuit computes
    // (an input named `true` or `false` is that constant: one value, the rows with the other fall away)
    // (the rows with `true` first, as the fields of a gate: T left, F right; the tables of the levels are
    // written with `false` first, and want reads them so)
    get rows() {
      const n = this.names.length, all = Array.from({ length: 2 ** n }, (_, r) => this.names.map((_, k) => !((r >> (n - 1 - k)) & 1)))
      return all.filter(r => this.names.every((nm, k) => (nm !== 'true' && nm !== 'false') || r[k] === (nm === 'true')))
    }
    // the value of each block in a row (null where an input is open)
    values(row) {
      const memo = {}
      const val = id => {
        if (id in memo) return memo[id]
        memo[id] = null  // (no circles: the wires make none)
        const k = this.names.indexOf(id)
        if (k >= 0) return (memo[id] = row[k])
        const n = this.inputsOf(id), ins = [...Array(n).keys()].map(i => { const w = this.wireTo(id, i); return w ? val(w.from) : null })
        if (ins.some(v => v === null)) return (memo[id] = null)
        return (memo[id] = id === 'out' ? ins[0] : GATES[this.block(id).kind].f(ins))
      }
      for (const g of this.gatesOn) val(g.id)
      for (const w of this.wires) if (this.names.includes(w.to)) val(w.from)
      val('out')
      return memo
    }
    outputs() { return this.rows.map(r => this.values(r).out) }
    // the mass of a row: the product of the masses of its inputs
    // (a coin that depends on a wire: its coin by the value on that wire in the row; null while it is open)
    mass(row) {
      const vals = this.binds ? this.values(row) : null
      let m = ONE
      for (let k = 0; k < row.length; k++) {
        let q
        if (this.ctl[k]) { const w = this.wireTo(this.names[k], 0), c = w ? vals[w.from] : null; if (c === null || c === undefined) return null; const a = this.ctl[k][c ? 0 : 1]; if (a === null) return null; q = parsePoly(a) }
        else q = parsePoly(this.coins[k] ?? 'p')
        m = m.mul(row[k] ? q : complement(q))
      }
      return m
    }
    dist() {
      const outs = this.outputs()
      if (outs.some(o => o === null) || this.rows.some(r => this.mass(r) === null)) return null
      const nat = this.typeOut(this.wireTo('out', 0).from) === 'nat', mass = new Map(nat ? [] : [['true', ZERO], ['false', ZERO]])
      this.rows.forEach((r, k) => { const v = String(outs[k]); mass.set(v, (mass.get(v) ?? ZERO).add(this.mass(r))) })
      return { space: nat ? 'nat' : 'bool', mass }
    }
    want(k) {
      const c = this.table[this.table.length - 1 - k]; return c === '-' ? null : this.natOut ? Number(c) : c === '1'
    }
    // (`-` in the table: a row that does not count)
    rowOk(k, outs) { const want = this.want(k); return want === null || outs[k] === want }
    // (the circuit of the statement: brackets around a single !x do not count)
    // (up to the order of the inputs of and, or: the board stays as the player wired it, a user report 2026-12-21)
    get shapeOk() { return !this.shape || this.commuted() }
    get done() {
      const outs = this.outputs()
      if (outs.some(o => o === null)) return false
      // (every circuit with the right table or distribution solves the board, `!!x && !x` too; the
      // statement in Lean stays the level's, and the status names it when the circuit is another)
      if (this.random) { const d = this.dist(); return !!d && sameDist(d, this.target) }
      return outs.every((o, k) => this.rowOk(k, outs))
    }
    // the circuit as Lean writes it
    leanExpr(id = 'out') {
      if (this.names.includes(id)) return id
      const n = this.inputsOf(id), ins = [...Array(n).keys()].map(i => { const w = this.wireTo(id, i); return w ? this.leanExpr(w.from) : '?' })
      return id === 'out' ? ins[0] : GATES[this.block(id).kind].lean(ins)
    }
    // the statement of a circuit: the level's own, `(x : Bool) : (x || !x) = true`, with the circuit built
    // on the side that is not the goal (the goal may stand left, `(x || y) = !(!x && !y)`); else circuit = goal
    statement() {
      const xs = this.names.join(' '), e = this.leanExpr()
      const own = this.sides(this.root.dataset.proof ?? ''), bare = x => {
        // (without whitespace, and without outer brackets that enclose all of it)
        x = x.replace(/\s+/g, ' ').trim()
        while (x[0] === '(') { let d = 0, k = 0; for (; k < x.length; k++) { if (x[k] === '(') d++; else if (x[k] === ')' && --d === 0) break } if (k !== x.length - 1) break; x = x.slice(1, -1).trim() }
        return x
      }
      if (own && this.goal) {
        const [b, l, r] = own, g = bare(this.goal)
        if (bare(r) === g) return `${b}: (${e}) = ${r}`
        if (bare(l) === g) return `${b}: ${l} = (${e})`
      }
      return `(${xs} : Bool) : (${e}) = (${this.goal})`
    }
    // binders, left side, right side of a statement `binders : l = r` (null with gaps or no top-level =)
    sides(p) {
      if (/⟦/.test(p)) return null
      let d = 0, colon = -1, eq = -1
      for (let i = 0; i < p.length; i++) {
        const c = p[i]
        if ('([{'.includes(c)) d++
        else if (')]}'.includes(c)) d--
        else if (d === 0 && c === ':' && colon < 0 && p[i + 1] !== '=') colon = i
        else if (d === 0 && c === '=' && colon >= 0 && eq < 0 && !'<>=!:'.includes(p[i - 1]) && p[i + 1] !== '=') eq = i
      }
      return colon < 0 || eq < 0 ? null : [p.slice(0, colon), p.slice(colon + 1, eq).trim(), p.slice(eq + 1).trim()]
    }
    status() {
      // (the board solved, its proof in Lean still to do: the status says what comes next)
      if (this.done) return (this.proof && !this.proof.proved ? tr('Board solved: now prove it in Lean.') : tr('goals accomplished 🎉')) + (this.shapeOk ? '' : ' ' + tr('In Lean: {s}.', { s: this.shape }))
      if (this.sel?.kind === 'out') return tr('Now tap where it goes: a gate, or Output.')
      if (this.sel?.kind === 'in') return tr('Now tap where it comes from: a trial above, or a gate.')
      const loose = this.names.find((x, k) => this.ctl[k] && !this.wireTo(x, 0))
      const unfilled = this.names.find((x, k) => this.ctl[k]?.some(v => v === null))
      if (unfilled && !loose) return tr('Fill {y}: drag a trial into the field T and one into F (or tap a field).', { y: unfilled })
      if (loose) return tr('Wire the trial {y}: which trial it is depends on a wire into it, from a trial above or a gate.', { y: loose })
      // (a level without gates: a wire only)
      if (!this.gates.length && !this.wires.length) return tr('Tap {x}, then the Output.', { x: this.names[0] })
      // (an empty board: nothing to say; how to take a gate is known from the hints of the first levels)
      if (!this.gatesOn.length && !this.wires.length) return ''
      const open = this.gatesOn.find(g => [...Array(GATES[g.kind].n).keys()].some(i => !this.wireTo(g.id, i)))
      if (open) return tr('Wire {g}: tap a trial above (or a gate), then {g}. Wires run from a dot ● down to a circle ○.', { g: tr(GATES[open.kind].label) })
      if (!this.wireTo('out', 0)) return ''
      const outs = this.outputs()
      if (outs.some(o => o === null)) return tr('An input of a gate is still open.')
      if (this.random) {
        const d = this.dist(), t = this.target
        if (!d) return tr('An input of a gate is still open.')
        if (d.space !== t.space) return tr('The distribution lives on {a}, the target on {b}.', { a: spaceName(d.space), b: spaceName(t.space) })
        const k = axis(t.space, [...d.mass.keys(), ...t.mass.keys()]).find(k => !(d.mass.get(k) ?? ZERO).eq(t.mass.get(k) ?? ZERO)) ?? 'true'
        return tr('At {k}: P = {m}, the target has {t}.', { k, m: String((d.mass.get(k) ?? ZERO).plain()), t: String(t.mass.get(k) ?? ZERO) })
      }
      const k = outs.filter((o, r) => this.rowOk(r, outs)).length
      return tr('{k} of {n} rows are right.', { k, n: outs.length })
    }
    check() {
      if (!this.done) return
      const first = !this.solved
      try { localStorage.setItem(this.key, '1') } catch {}
      this.render()
      this.onSolved?.(first)
    }
    // (the circuit of the statement up to the order of the inputs of and, or, `!x && x` for `x && !x`:
    // their wires are swapped for the comparison and swapped back; brackets around a single !x do not count)
    commuted() {
      const n = s => s.replace(/\s+/g, ' ').replace(/\((!\w+)\)/g, '$1'), want = n(this.shape)
      if (n(this.leanExpr()) === want) return true
      const sym = this.gatesOn.filter(g => ['and', 'or'].includes(g.kind))
      if (!sym.length || sym.length > 8) return false
      const flip = m => sym.forEach((g, j) => { if (m >> j & 1) this.wires.forEach(w => { if (w.to === g.id && w.i < 2) w.i = 1 - w.i }) })
      for (let m = 1; m < 1 << sym.length; m++) {
        flip(m); const same = n(this.leanExpr()) === want; flip(m)
        if (same) return true
      }
      return false
    }
    // (kept for the redraw that follows a refused wire: it builds a new info line; review 2026-12-19)
    flash(text, again = false) { if (!again) this.flashed = { text, at: Date.now() }; if (!this.info) return; this.info.textContent = text; this.info.classList.add('pg-warn'); setTimeout(() => this.info.classList.remove('pg-warn'), 1500) }

    // ---- dragging
    toSvg(e) { const pt = this.svg.createSVGPoint(); pt.x = e.clientX; pt.y = e.clientY; return pt.matrixTransform(this.svg.getScreenCTM().inverse()) }
    overBoard(e) { const r = this.svg.getBoundingClientRect(); return e.clientX >= r.left && e.clientX <= r.right && e.clientY >= r.top && e.clientY <= r.bottom }
    // a gate of the side: a tap puts it on the board, a drag puts it where it is dropped (a finger
    // holds it a moment first, so that the list can still scroll)
    makePaletteDraggable(item, kind) {
      let dragging = false
      item.addEventListener('touchmove', e => { if (dragging) e.preventDefault() }, { passive: false })
      item.addEventListener('pointerdown', ev => {
        if (ev.button > 0) return
        try { item.setPointerCapture(ev.pointerId) } catch {}
        const start = { x: ev.clientX, y: ev.clientY }
        let ghost = null, hold = null
        dragging = ev.pointerType !== 'touch'
        if (!dragging) hold = setTimeout(() => { dragging = true; item.classList.add('pg-held') }, 300)
        const move = e => {
          if (!dragging) return
          if (!ghost && Math.hypot(e.clientX - start.x, e.clientY - start.y) < 6) return
          if (!ghost) { ghost = el('div', 'pg-ghost pg-ghost-gate'); ghost.append(gateIcon(kind)); document.body.append(ghost); item.closest('.pg-popover')?.classList.add('pg-pop-dragging') }
          ghost.style.left = `${e.clientX - 59}px`; ghost.style.top = `${e.clientY - 40}px`
          this.svg.classList.toggle('pg-drop', this.overBoard(e))
        }
        const up = e => {
          item.removeEventListener('pointermove', move); item.removeEventListener('pointerup', up); item.removeEventListener('pointercancel', up)
          clearTimeout(hold); dragging = false; item.classList.remove('pg-held'); this.svg.classList.remove('pg-drop')
          // (the click that the browser sends after it may hit the new button of the side: it is ignored)
          this.paletteUp = Date.now()
          if (item.closest('.pg-popover')) this.picked?.()
          if (!ghost) { if (e.type === 'pointerup') this.addGate(kind); return }
          ghost.remove()
          if (e.type === 'pointerup' && this.overBoard(e)) this.addGate(kind, this.toSvg(e))
        }
        item.addEventListener('pointermove', move); item.addEventListener('pointerup', up); item.addEventListener('pointercancel', up)
      })
      // (a click without pointer events, e.g. from the keyboard)
      item.addEventListener('click', () => { if (Date.now() - (this.paletteUp ?? 0) > 800) { this.addGate(kind); if (item.closest('.pg-popover')) this.picked?.() } })
    }
    // a gate on the board: dragged to move it, or onto the bin to remove it; a tap chooses it
    makeGateDraggable(g, gate) {
      g.addEventListener('touchstart', e => { if (!e.target.closest('.pg-cport, .pg-cx')) e.preventDefault() }, { passive: false })
      g.addEventListener('pointerdown', ev => {
        if (ev.target.closest('.pg-cport, .pg-cx') || ev.button > 0) return
        try { g.setPointerCapture(ev.pointerId) } catch {}
        const start = this.toSvg(ev), bin = trashCan(), still = ev.pointerType === 'touch' ? 10 : 6
        let moved = false, d = { x: 0, y: 0 }
        const move = e => {
          if (this.pinched) { if (moved) { moved = false; g.removeAttribute('transform'); bin.classList.remove('pg-bin-shown', 'pg-bin-hot'); this.render() } return }
          const now = this.toSvg(e); d = { x: now.x - start.x, y: now.y - start.y }
          if (!moved && Math.hypot(d.x, d.y) < still) return
          moved = true
          // the bin, as in the IPM: in the corner of the part of the board that is seen
          if (!bin.classList.contains('pg-bin-shown')) {
            const r = this.svg.getBoundingClientRect(), bar = document.querySelector('.pg-toolbar')?.getBoundingClientRect()
            const bottom = Math.min(r.bottom, window.innerHeight, bar ? bar.top - 40 : Infinity)
            bin.style.left = `${Math.min(r.right, window.innerWidth) - 74}px`; bin.style.top = `${Math.max(r.top, bottom - 74)}px`
            bin.classList.add('pg-bin-shown')
          }
          const b = bin.getBoundingClientRect()
          bin.classList.toggle('pg-bin-hot', Math.hypot(e.clientX - (b.left + b.width / 2), e.clientY - (b.top + b.height / 2)) < 48)
          g.setAttribute('transform', `translate(${d.x},${d.y})`)
          // the wires of the gate go with it
          for (const p of this.svg.querySelectorAll(`.pg-cwire[data-from="${gate.id}"], .pg-cwire[data-to="${gate.id}"]`)) {
            const w = this.wires[Number(p.dataset.k)], a = this.port(w.from, 'out'), b = this.port(w.to, 'in', w.i)
            const a2 = w.from === gate.id ? { x: a.x + d.x, y: a.y + d.y } : a, b2 = w.to === gate.id ? { ...b, x: b.x + d.x, y: b.y + d.y } : b
            p.setAttribute('d', wirePath(a2, b2))
          }
        }
        const up = e => {
          g.removeEventListener('pointermove', move); g.removeEventListener('pointerup', up); g.removeEventListener('pointercancel', up)
          if (this.pinched) return
          if (!moved) { if (e.type === 'pointerup') this.tapGate(gate.id); return }
          const hot = bin.classList.contains('pg-bin-hot') && e.type === 'pointerup' && !gate.fixed
          bin.classList.remove('pg-bin-shown', 'pg-bin-hot')
          if (hot) return this.change(() => { this.gatesOn = this.gatesOn.filter(x => x.id !== gate.id); this.wires = this.wires.filter(w => w.from !== gate.id && w.to !== gate.id) })
          const c = this.clamp({ x: gate.x + d.x, y: gate.y + d.y })
          this.change(() => { const x = this.block(gate.id); x.x = c.x; x.y = c.y })
        }
        g.addEventListener('pointermove', move); g.addEventListener('pointerup', up); g.addEventListener('pointercancel', up)
      })
    }
    // a port: tapped (choose it, or complete the one chosen), or dragged to another port
    makePort(c, id, kind, i) {
      c.addEventListener('touchstart', e => e.preventDefault(), { passive: false })
      c.addEventListener('pointerdown', ev => {
        if (ev.button > 0) return
        ev.stopPropagation()
        try { c.setPointerCapture(ev.pointerId) } catch {}
        const a = this.port(id, kind, i), start = { x: ev.clientX, y: ev.clientY }, still = ev.pointerType === 'touch' ? 12 : 6
        let line = null
        const move = e => {
          if (this.pinched) { line?.remove(); line = null; return }
          if (!line && Math.hypot(e.clientX - start.x, e.clientY - start.y) < still) return
          if (!line) { line = svg('path', { class: 'pg-cwire pg-cwire-new' }); this.svg.append(line) }
          const b = this.toSvg(e)
          line.setAttribute('d', kind === 'out' ? wirePath(a, b) : wirePath(b, a))
        }
        const up = e => {
          c.removeEventListener('pointermove', move); c.removeEventListener('pointerup', up); c.removeEventListener('pointercancel', up)
          if (this.pinched) { line?.remove(); return }
          if (!line) { if (e.type === 'pointerup') (kind === 'out' ? this.tapOut(id) : this.tapIn(id, i)); return }
          line.remove()
          if (e.type !== 'pointerup') return
          // (the port under the finger, or else the nearest one of the other kind within reach)
          let t = document.elementFromPoint(e.clientX, e.clientY)?.closest('.pg-cport')
          if (!t || t.dataset.kind === kind) {
            const reach = ev.pointerType === 'touch' ? 34 : 18, dist = x => { const r = x.getBoundingClientRect(); return Math.hypot(r.left + r.width / 2 - e.clientX, r.top + r.height / 2 - e.clientY) }
            t = [...this.svg.querySelectorAll('.pg-cport:not(.pg-cport-hit)')].filter(x => x.dataset.kind && x.dataset.kind !== kind && dist(x) < reach).sort((x, y) => dist(x) - dist(y))[0]
          }
          if (!t || t.dataset.kind === kind) return
          if (kind === 'out') this.connect(id, t.dataset.block, Number(t.dataset.i))
          else this.connect(t.dataset.block, id, i)
        }
        c.addEventListener('pointermove', move); c.addEventListener('pointerup', up); c.addEventListener('pointercancel', up)
      })
    }

    // ---- drawing
    render() {
      const done = this.done, shown = this.row !== null, row = this.rows[this.row ?? 0], vals = shown ? this.values(row) : {}
      const s = svg('svg', { viewBox: `0 0 ${this.CW} ${this.CH}`, class: 'pg-svg pg-csvg' + (done ? ' pg-done' : '') })
      this.svg = s
      const bg = svg('rect', { class: 'pg-cbg', x: 0, y: 0, width: this.CW, height: this.CH })
      bg.addEventListener('click', () => { if (this.sel || this.selWire !== null || this.selBlock) { this.sel = null; this.selWire = null; this.selBlock = null; this.render() } })
      s.append(bg)
      s.setAttribute('role', 'group'); s.setAttribute('aria-label', tr('Board'))
      // (the parts by name, for the keyboard and for screen readers)
      const nameOf = id => id === 'out' ? tr('Output') : this.names.includes(id) ? id : `${tr(GATES[this.block(id).kind].label)} ${id}`
      // the wires, with the coin each carries in the row shown
      this.wires.forEach((w, k) => {
        const a = this.port(w.from, 'out'), b = this.port(w.to, 'in', w.i), d = wirePath(a, b)
        const g = svg('g', { class: 'pg-cwire-g' + (this.selWire === k ? ' pg-cwire-sel' : '') })
        const hit = svg('path', { class: 'pg-cwire-hit', d }), path = svg('path', { class: 'pg-cwire' + (this.typeOut(w.from) === 'nat' ? ' pg-cwire-nat' : ''), d, 'data-from': w.from, 'data-to': w.to, 'data-k': k })
        g.append(hit, path)
        const tapWire = () => { this.selWire = this.selWire === k || w.fixed ? null : k; this.sel = null; this.selBlock = null; this.render() }
        g.addEventListener('click', tapWire)
        keyed(g, `wire:${w.from}:${w.to}:${w.i}`, tr('Wire from {x} to {y}', { x: nameOf(w.from), y: nameOf(w.to) }), tapWire, w.fixed ? null : () => this.change(() => { this.wires.splice(k, 1) }))
        if (this.selWire === k) {
          const m = { x: (a.x + b.x) / 2 + 22, y: (a.y + b.y) / 2 }
          const x = svg('g', { class: 'pg-cx' })
          x.append(svg('circle', { cx: m.x, cy: m.y, r: 13 }), svg('text', { x: m.x, y: m.y + 5, 'text-anchor': 'middle' }, '✕'))
          x.addEventListener('click', ev => { ev.stopPropagation(); this.change(() => { this.wires.splice(k, 1) }) })
          g.append(x)
        }
        s.append(g)
      })
      const portClass = (id, kind, i) => {
        const sel = this.sel, open = kind === 'in' && !this.wireTo(id, i)
        const chosen = sel && sel.kind === kind && sel.id === id && (kind === 'out' || sel.i === i)
        const fit = sel && sel.kind !== kind && (kind === 'in' ? this.fits(sel.id, id, i) : this.fits(id, sel.id, sel.i))
        const cand = sel && sel.kind !== kind && sel.id !== id && fit
        const nat = kind === 'out' ? this.typeOut(id) === 'nat' : this.typeIn(id, i) === 'nat'
        return 'pg-cport' + (nat ? ' pg-cport-nat' : '') + (open ? ' pg-cport-open' : '') + (chosen ? ' pg-cport-sel' : '') + (cand && (kind === 'out' || open) ? ' pg-cport-cand' : '')
      }
      const addPort = (g, id, kind, i = 0) => {
        const q = this.port(id, kind, i)
        const c = svg('circle', { class: portClass(id, kind, i), cx: q.x, cy: q.y, r: kind === 'out' ? 7 : 9, 'data-block': id, 'data-kind': kind, 'data-i': i })
        // (around it a larger circle that is not seen: a finger hits a port of 7 units, on a phone some
        // 11 pixels wide, only now and then, the user; 18 units still keep the two inputs of a gate apart)
        const hit = svg('circle', { class: 'pg-cport pg-cport-hit', cx: q.x, cy: q.y, r: TOUCH() ? 18 : 12, 'data-block': id, 'data-kind': kind, 'data-i': i })
        this.makePort(hit, id, kind, i); g.append(hit)
        this.makePort(c, id, kind, i)
        keyed(c, `port:${id}:${kind}:${i}`, kind === 'out' ? tr('Output of {x}', { x: nameOf(id) }) : id === 'out' ? tr('Output') : tr('Input {i} of {x}', { i: i + 1, x: nameOf(id) }), () => kind === 'out' ? this.tapOut(id) : this.tapIn(id, i))
        if (this.sel && this.sel.kind === kind && this.sel.id === id && (kind === 'out' || this.sel.i === i)) c.setAttribute('aria-pressed', 'true')
        g.append(c)
      }
      // the inputs: a coin each, with its value in the row shown
      this.names.forEach((x, k) => {
        const a = this.inputAt(k), g = svg('g', { class: 'pg-cinput' })
        if (this.random && this.ctl[k]) { s.append(this.waitingCoin(x, k, a, shown ? vals : null, addPort)); return }
        // (a coin on top: the small block of its distribution, with its histogram; its name on the left;
        // in the row shown its value beside it)
        if (this.random) {
          g.append(svg('rect', { class: 'pg-cslot pg-cslot-full pg-cinput-block', x: a.x - 34, y: a.y - 23, width: 68, height: 46, rx: 6 }), distGlyph(this.coins[k], a.x - 34, a.y - 23, 68, 46))
          g.append(svg('text', { class: 'pg-cname', x: a.x - 40, y: a.y + 5, 'text-anchor': 'end' }, `${x} ←`))
          if (shown) { const v = row[k], chip = svg('g', { class: 'pg-gchip pg-gchip-' + v }); chip.append(svg('circle', { cx: a.x + 46, cy: a.y + 12, r: 10 }), svg('text', { class: 'pg-gchip-big', x: a.x + 46, y: a.y + 16, 'text-anchor': 'middle' }, v ? 'T' : 'F')); g.append(chip) }
          g.append(svg('line', { class: 'pg-cinput-stem', x1: a.x, y1: a.y + 23, x2: a.x, y2: a.y + 30 }))
          addPort(g, x, 'out')
          g.addEventListener('click', ev => { if (!ev.target.closest('.pg-cport')) this.tapOut(x) })
          s.append(g); return
        }
        g.append(svg('text', { class: 'pg-cname', x: a.x, y: a.y - 19, 'text-anchor': 'middle' }, x))
        // (as in the table below: a circle of the same size with ?, and in the row shown its value, T or F)
        g.append(svg('circle', { class: 'pg-cinput-hit', cx: a.x, cy: a.y, r: 22 }))
        const r = this.outBox().rh <= 20 ? 9 : 12, v = shown ? row[k] : x === 'true' ? true : x === 'false' ? false : null
        const chip = svg('g', { class: 'pg-gchip pg-cinput-chip ' + (v === null ? 'pg-cinput-empty' : 'pg-gchip-' + v) })
        chip.append(svg('circle', { cx: a.x, cy: a.y, r }))
        chip.append(svg('text', { class: r > 9 ? 'pg-gchip-big' : '', x: a.x, y: a.y + (r > 9 ? 4.5 : 3.5), 'text-anchor': 'middle' }, v === null ? '?' : v ? 'T' : 'F'))
        g.append(chip)
        g.append(svg('line', { class: 'pg-cinput-stem', x1: a.x, y1: a.y + r, x2: a.x, y2: a.y + 30 }))
        addPort(g, x, 'out')
        g.addEventListener('click', ev => { if (!ev.target.closest('.pg-cport')) this.tapOut(x) })
        s.append(g)
      })
      // the gates
      for (const gate of this.gatesOn) {
        const G = GATES[gate.kind], g = svg('g', { class: 'pg-cblock' + (this.selBlock === gate.id ? ' pg-cblock-sel' : '') + (gate.fixed ? ' pg-cblock-fixed' : ''), 'data-id': gate.id, 'data-kind': gate.kind })
        const H = GH2
        g.append(svg('rect', { x: gate.x - GW / 2, y: gate.y - H / 2, width: GW, height: H, rx: 12 }))
        const pic = gatePicture(gate.kind); pic.setAttribute('transform', `translate(${gate.x - 14},${gate.y - 2})`); g.append(pic)
        for (let i = 0; i < G.n; i++) addPort(g, gate.id, 'in', i)
        addPort(g, gate.id, 'out')
        // the coin at its output, in the row shown
        const v = vals[gate.id]
        if (v !== null && v !== undefined) { const c = coin(v, 13); pose(c, gate.x + GW / 2 - 24, gate.y, 1, v); c.classList.add('pg-cval'); g.append(c) }
        if (this.selBlock === gate.id) {
          const x = svg('g', { class: 'pg-cx' })
          x.append(svg('circle', { cx: gate.x + GW / 2 + 4, cy: gate.y - H / 2 - 4, r: 13 }), svg('text', { x: gate.x + GW / 2 + 4, y: gate.y - H / 2 + 1, 'text-anchor': 'middle' }, '✕'))
          x.addEventListener('pointerdown', ev => ev.stopPropagation())
          x.addEventListener('click', ev => { ev.stopPropagation(); this.change(() => { this.gatesOn = this.gatesOn.filter(y => y.id !== gate.id); this.wires = this.wires.filter(w => w.from !== gate.id && w.to !== gate.id) }) })
          g.append(x)
        }
        this.makeGateDraggable(g, gate)
        keyed(g, `gate:${gate.id}`, nameOf(gate.id), () => this.tapGate(gate.id),
          gate.fixed ? null : () => this.change(() => { this.gatesOn = this.gatesOn.filter(y => y.id !== gate.id); this.wires = this.wires.filter(w => w.from !== gate.id && w.to !== gate.id) }),
          (dx, dy) => this.change(() => { const x = this.block(gate.id), c = this.clamp({ x: x.x + 20 * dx, y: x.y + 20 * dy }); x.x = c.x; x.y = c.y }))
        s.append(g)
      }
      // the output
      const og = svg('g', { class: 'pg-coutput' })
      if (this.random) {
        const b = this.outBox(), x0 = b.x - b.w / 2, t = this.target, d = this.dist(), { cw, rh } = b
        og.append(svg('rect', { class: 'pg-cbox', x: x0, y: b.top, width: b.w, height: b.h, rx: 14 }))
        const { rhT } = b, top1 = b.top + 12 + b.hist + rh
        const cx = k => x0 + 84 + cw / 2 + k * cw, y = i => (i === 0 ? b.top + 12 + b.hist + rh / 2 : top1 + rhT / 2 + (i - 1) * rhT) + 4
        const text = (x, yy, s, cls, anchor = 'middle') => og.append(svg('text', { class: cls, x, y: yy, 'text-anchor': anchor }, s))
        // the histogram
        const base = b.top + 8 + b.hist, hh = b.hist - 6, bw = Math.min(26, cw - 14)
        og.append(svg('line', { class: 'pg-chist-axis', x1: x0 + 80, y1: base, x2: x0 + b.w - 8, y2: base }))
        const val = m => { try { const v = m?.value(P); return Number.isFinite(v) ? Math.max(0, Math.min(1, v)) : null } catch { return null } }
        b.keys.forEach((k, j) => {
          const tv = val((t.mass.get(k) ?? ZERO).plain()), dmk = d && d.space === t.space ? (d.mass.get(k) ?? ZERO) : null, dv = dmk ? val(dmk.plain()) : null
          if (dv !== null) og.append(svg('rect', { class: 'pg-chist-out' + (k === 'true' || k === 'false' ? ' pg-chist-' + k : ''), x: cx(j) - bw / 2, y: base - dv * hh, width: bw, height: dv * hh }))
          if (tv !== null) og.append(svg('rect', { class: 'pg-chist-target', x: cx(j) - bw / 2, y: base - tv * hh, width: bw, height: tv * hh }))
        })
        text(x0 + 10, y(0), tr('value'), 'pg-tlabel', 'start')
        text(x0 + 10, y(1), tr('Target'), 'pg-tlabel pg-tlabel-target', 'start')
        text(x0 + 10, y(2), tr('Output'), 'pg-tlabel', 'start')
        og.append(svg('line', { class: 'pg-gsep', x1: x0 + 8, y1: b.top + 12 + b.hist + rh + 2, x2: x0 + b.w - 8, y2: b.top + 12 + b.hist + rh + 2 }))
        // (long masses in narrow columns: a smaller font)
        const piece = s => (b.lines > 1 ? massLines(s) : [s])
        const longest = Math.max(...b.keys.flatMap(k => piece(String(t.mass.get(k) ?? ZERO)).map(x => x.length)))
        const fs = Math.max(7, Math.min(12, Math.floor((cw - 4) / (longest * 0.62))))
        const textM = (x, yy, s, cls) => {
          const ls = piece(s), te = svg('text', { class: cls, x, y: yy - (ls.length - 1) * MASS_LH / 2, 'text-anchor': 'middle' })
          ls.forEach((l, i) => te.append(svg('tspan', { x, dy: i ? MASS_LH : 0 }, l)))
          te.style.fontSize = fs + 'px'; og.append(te)
        }
        b.keys.forEach((k, j) => {
          const tm = t.mass.get(k) ?? ZERO
          text(cx(j), y(0), String(k), 'pg-tmass')
          textM(cx(j), y(1), String(tm), 'pg-tmass pg-tmass-target')
          const dm = d && d.space === t.space ? (d.mass.get(k) ?? ZERO) : null
          textM(cx(j), y(2), dm ? String(dm.plain()) : '·', 'pg-tmass ' + (dm ? (dm.eq(tm) ? 'pg-tmass-ok' : 'pg-tmass-bad') : ''))
        })
        if (shown && vals.out !== null && vals.out !== undefined) { const j = b.keys.indexOf(String(vals.out)); if (j >= 0) og.insertBefore(svg('rect', { class: 'pg-gused-col', x: cx(j) - cw / 2, y: b.top + 6, width: cw, height: b.h - 12, rx: 7 }), og.children[1]) }
      } else {
        // the target, as a map: a column for each row (the values of the inputs above the line),
        // the target below, and what the circuit gives
        const b = this.outBox(), x0 = b.x - b.w / 2, outs = this.outputs(), n = this.names.length
        og.append(svg('rect', { class: 'pg-cbox', x: x0, y: b.top, width: b.w, height: b.h, rx: 14 }))
        const { cw, rh } = b, r = rh <= 20 ? 9 : 12
        const cx = k => x0 + 84 + cw / 2 + k * cw, yIn = i => b.top + 14 + rh / 2 + i * rh, ySep = b.top + 14 + n * rh + 5, yT = ySep + rh / 2 + 8, yO = yT + rh + 4
        if (shown) og.append(svg('rect', { class: 'pg-gused-col', x: cx(this.row) - cw / 2, y: b.top + 6, width: cw, height: b.h - 12, rx: 7 }))
        const label = (y, t, cls = '') => og.append(svg('text', { class: 'pg-tlabel ' + cls, x: x0 + 10, y: y + 4 }, t))
        const chip = (x, y, v, cls = '') => {
          const c = svg('g', { class: 'pg-gchip pg-gchip-' + (v === null ? 'none' : typeof v === 'number' ? 'num' : v) + ' ' + cls })
          c.append(svg('circle', { cx: x, cy: y, r: v === null ? 4 : r }))
          if (v !== null) c.append(svg('text', { class: r > 9 ? 'pg-gchip-big' : '', x, y: y + (r > 9 ? 4.5 : 3.5), 'text-anchor': 'middle' }, typeof v === 'number' ? String(v) : v ? 'T' : 'F'))
          og.append(c)
        }
        // (a row not in the target: a dash)
        const dash = (x, y, cls = '') => og.append(svg('text', { class: 'pg-gdash ' + cls, x, y: y + 5, 'text-anchor': 'middle' }, '–'))
        this.names.forEach((nm, i) => { label(yIn(i), nm); this.rows.forEach((r, k) => chip(cx(k), yIn(i), r[i])) })
        og.append(svg('line', { class: 'pg-gsep', x1: x0 + 8, y1: ySep, x2: x0 + b.w - 8, y2: ySep }))
        label(yT, tr('Target'), 'pg-tlabel-target')
        this.rows.forEach((r, k) => { const w = this.want(k); if (w === null) dash(cx(k), yT, 'pg-gdash-target'); else chip(cx(k), yT, w) })
        label(yO, tr('Output'))
        this.rows.forEach((r, k) => chip(cx(k), yO, outs[k], outs[k] === null ? '' : this.rowOk(k, outs) ? 'pg-gchip-ok' : 'pg-gchip-bad'))
        // (tap a column: its values on the board; again: hidden)
        this.rows.forEach((r, k) => {
          const hit = svg('rect', { class: 'pg-ccol-hit', x: cx(k) - cw / 2, y: b.top + 6, width: cw, height: b.h - 12 })
          // (while the output has no wire, a tap on the box chooses its input, for a wire to it, in either order)
          hit.addEventListener('click', ev => { if (this.sel || !this.wireTo('out', 0)) return; ev.stopPropagation(); this.row = this.row === k ? null : k; this.render() })
          keyed(hit, `col:${k}`, tr('Row {k} on the board', { k: k + 1 }), () => { if (this.sel || !this.wireTo('out', 0)) return; this.row = this.row === k ? null : k; this.render() })
          og.append(hit)
        })
      }
      addPort(og, 'out', 'in', 0)
      og.addEventListener('click', ev => { if (!ev.target.closest('.pg-cport')) this.tapIn('out', 0) })
      s.append(og)

      // (no table of rows and masses beside it, the user; the slider for p is in the tool bar)
      const rowEl = el('div', 'pg-row pg-crow')
      const zoomed = this.zoomBox(s)
      if (this.random) rowEl.append(zoomed)
      else { const col = el('div', 'pg-cboard-col'); col.append(zoomed); rowEl.append(col) }
      this.fitting = { s: zoomed, box: this.random ? zoomed : rowEl.firstChild, bar: null }

      const moves = el('div', 'pg-moves')
      for (const kind of this.paletteKinds) {
        const b = el('button', 'pg-move pg-gate-item')
        b.append(gateIcon(kind)); b.title = kind.startsWith('dist:') ? distName(kind.slice(5)) : tr(GATES[kind].label)
        b.type = 'button'; b.dataset.move = kind; b.dataset.fk = `move:${kind}`; b.setAttribute('aria-label', b.title)
        this.makePaletteDraggable(b, kind)
        moves.append(b)
      }
      this.info = el('div', 'pg-info', '')
      if (this.flashed && Date.now() - this.flashed.at < 1500) this.flash(this.flashed.text, true)
      // (with coins: what the target is, a distribution; without: the hint at the game piece says it)
      const task = el('div', 'pg-task')
      if (this.random) task.append(el('b', '', tr('Task: build a circuit whose output has the distribution of the target.')))
      const parts = [...(this.random ? [task] : []), rowEl, this.info, el('div', 'pg-moves-head', tr('Gates')), moves]
      // the proof is about the circuit built (without coins)
      if (done && !this.random && this.proof && !this.shape) this.proof.setStatement(this.statement())
      showBoard(this, parts)
      // (zoomed in: where the board was scrolled to stays)
      if (this.zoomWrap && this.zoomAt) { this.zoomWrap.scrollLeft = this.zoomAt.x; this.zoomWrap.scrollTop = this.zoomAt.y }
      this.fit()
    }
    // The board in a frame that can be zoomed, as a picture on a phone: two fingers spread it (or ＋
    // and −), one finger moves it in the frame. The frame keeps its size, so nothing around it moves.
    zoomBox(s) {
      const box = el('div', 'pg-czoom-box'), wrap = el('div', 'pg-czoom')
      this.zoom ??= 1
      wrap.style.aspectRatio = `${this.CW} / ${this.CH}`
      wrap.style.setProperty('--pg-zoom', String(this.zoom))
      wrap.classList.toggle('pg-zoomed', this.zoom > 1)
      wrap.append(s); this.zoomWrap = wrap
      wrap.addEventListener('scroll', () => { this.zoomAt = { x: wrap.scrollLeft, y: wrap.scrollTop } })
      // to the zoom z, the point (cx, cy) of the frame (on the screen) staying where it is
      const set = (z, cx, cy) => {
        z = Math.min(4, Math.max(1, z))
        const r = wrap.getBoundingClientRect()
        cx ??= r.left + r.width / 2; cy ??= r.top + r.height / 2
        const ux = (cx - r.left + wrap.scrollLeft) / this.zoom, uy = (cy - r.top + wrap.scrollTop) / this.zoom
        this.zoom = Math.abs(z - 1) < 0.04 ? 1 : z
        wrap.style.setProperty('--pg-zoom', String(this.zoom)); wrap.classList.toggle('pg-zoomed', this.zoom > 1)
        wrap.scrollLeft = ux * this.zoom - (cx - r.left); wrap.scrollTop = uy * this.zoom - (cy - r.top)
        this.zoomAt = { x: wrap.scrollLeft, y: wrap.scrollTop }
        out.disabled = this.zoom <= 1; one.hidden = this.zoom <= 1
      }
      let pin = null
      const two = e => { const [a, b] = e.touches; return { d: Math.hypot(a.clientX - b.clientX, a.clientY - b.clientY), x: (a.clientX + b.clientX) / 2, y: (a.clientY + b.clientY) / 2 } }
      wrap.addEventListener('touchstart', e => {
        if (e.touches.length !== 2) return
        e.preventDefault(); this.pinching = true
        pin = { ...two(e), z: this.zoom }
      }, { capture: true, passive: false })
      wrap.addEventListener('touchmove', e => {
        if (!pin || e.touches.length !== 2) return
        e.preventDefault()
        const t = two(e)
        set(pin.z * t.d / pin.d, t.x, t.y)
        // (and moved, as the two fingers move)
        wrap.scrollLeft -= t.x - pin.x; wrap.scrollTop -= t.y - pin.y; pin.x = t.x; pin.y = t.y
        this.zoomAt = { x: wrap.scrollLeft, y: wrap.scrollTop }
      }, { capture: true, passive: false })
      const end = e => { if (e.touches.length < 2 && pin) { pin = null; this.pinchedAt = Date.now(); setTimeout(() => { this.pinching = false }, 0) } }
      wrap.addEventListener('touchend', end, { capture: true }); wrap.addEventListener('touchcancel', end, { capture: true })
      const btns = el('div', 'pg-zoom-btns')
      const inn = el('button', 'pg-zoom-btn', '＋'), out = el('button', 'pg-zoom-btn', '−'), one = el('button', 'pg-zoom-btn pg-zoom-one', '1×')
      for (const [b, t] of [[inn, tr('Zoom in')], [out, tr('Zoom out')], [one, tr('Whole board')]]) { b.type = 'button'; b.title = t; b.setAttribute('aria-label', t) }
      inn.addEventListener('click', () => set(this.zoom * 1.5)); out.addEventListener('click', () => set(this.zoom / 1.5))
      one.addEventListener('click', () => set(1))
      out.disabled = this.zoom <= 1; one.hidden = this.zoom <= 1
      btns.append(inn, out, one)
      box.append(wrap, btns)
      return box
    }
    // (a finger of two that spread the board: no drag, no tap)
    get pinched() { return this.pinching || Date.now() - (this.pinchedAt ?? 0) < 350 }
    // the board as large as fits: its top (the coins) and its bottom (the target) both on the screen,
    // whatever its size; again when the space changes
    fit() {
      const f = this.fitting
      if (!f?.s.isConnected) return
      let sc = f.s.parentElement
      while (sc && !/auto|scroll/.test(getComputedStyle(sc).overflowY)) sc = sc.parentElement
      if (!sc) return
      if (!this.fitObs) { this.fitObs = new ResizeObserver(() => this.fit()); this.fitObs.observe(sc) }
      if (!sc.clientHeight) return
      const top = f.s.getBoundingClientRect().top - sc.getBoundingClientRect().top + sc.scrollTop
      const avail = sc.clientHeight - top - (f.bar ? f.bar.offsetHeight + 8 : 0) - 10
      // (at most as large as drawn: larger, the pieces were too large, the user)
      const cap = this.CW
      const w = Math.max(180, Math.min(cap, Math.floor(avail * this.CW / this.CH)))
      f.box.style.maxWidth = `${w}px`
      // On a phone the frame goes from edge to edge of the screen, but the board in it is at first only
      // as large as its top and its bottom both show (the user: else one does not know what to do);
      // zoomed in, it fills the frame's whole width.
      const wrap = f.s.querySelector('.pg-czoom')
      if (PHONE() && wrap) {
        const W = f.s.clientWidth || this.CW
        const h = Math.max(120, Math.min(avail, W * this.CH / this.CW))
        wrap.style.aspectRatio = 'auto'; wrap.style.height = `${Math.floor(h)}px`
        wrap.style.setProperty('--pg-boardw', `${Math.min(W, Math.floor(h * this.CW / this.CH))}px`)
        f.s.style.setProperty('--pg-fitw', '100%')
      } else {
        if (wrap) { wrap.style.aspectRatio = `${this.CW} / ${this.CH}`; wrap.style.height = ''; wrap.style.removeProperty('--pg-boardw') }
        f.s.style.setProperty('--pg-fitw', `${w}px`)
      }
    }
  }
  // a wire, from an output (above) to an input (below)
  const wirePath = (a, b) => {
    const dy = Math.max(30, Math.abs(b.y - a.y) / 2)
    return `M${a.x},${a.y} C${a.x},${a.y + dy} ${b.x},${b.y - dy} ${b.x},${b.y}`
  }

  // ---------------------------------------------------------------- the proof

  // The second part of a level, as in the Natural Number Game: once the board is solved, its statement
  // is to be proved in Lean, one tactic after another (`/start` and `/check` of the bridge, in the
  // context Lean/Rules.lean). The inventory holds the tactics and rules introduced so far (by the
  // number of the level, `"2.3"`) and the lemmas proved in earlier levels; a line that uses anything
  // else is refused before Lean sees it.

  // The box of a chip under the mouse: one for the page, over everything, below the chip (above it
  // when there is no room below); gone when the mouse leaves the chip or the inventory is drawn anew.
  // The game's simp: `simp [h]` goes to Lean as `simp only [the game's simp rules, h]`, so that it uses
  // exactly the rules marked simp in the inventory (Lean's own simp set would prove the monad laws and
  // more by itself). Its rules: those of the inventory (SIMP_ITEMS, once in it: what the player proved
  // or was given), and the unfolding of notation (SIMP_ALWAYS); never a rule new in the level, which is
  // to be used by hand first.
  // (the training worlds: their levels show all that the world brought so far, not only what the
  // solution uses)
  const TRAINING_WORLDS = new Set(['ProbGame.Worlds.02-ENNReal', 'ProbGame.Worlds.04-UnitInterval'])
  const TRAINING_STRICT = new Set(['ProbGame.Worlds.02-ENNReal'])
  // the worlds where a proof is normalised after each line (Proof.toLean)
  // (in Hypergeometric, after `intro`, Lean's `(fun s => (s.toLeft, s.toRight)) s` reads `(s.toLeft, s.toRight)`,
  // and its `.1` `s.toLeft`: `dsimp only` reduces them)
  const NORM_WORLDS = new Map([['ProbGame.Worlds.10-Hypergeometric', 'try dsimp only']])
  // (theorems that a world always shows, once earned, whatever its solutions use: in Discrete and Bernoulli,
  // bool_ext, as it is so often about two distributions being equal, the user)
  // (Binomial: the monad laws in every level, once earned, the user)
  const MONAD_LAWS = ['dirac_bind', 'bind_dirac', 'bind_bind', 'map_dirac', 'bind_dirac_eq_map', 'map_bind', 'bind_map']
  const WORLD_ALWAYS = { 'ProbGame.Worlds.03-Discrete': new Set(['bool_ext']), 'ProbGame.Worlds.05-Bernoulli': new Set(['bool_ext']),
    'ProbGame.Worlds.08-Binomial': new Set(MONAD_LAWS) }
  // (rules of the game's simp in one world only: Hypergeometric, its bookkeeping of lists; Binomial has
  // the same list rules for rw; a name with ↓ is a simproc of Lean, always there; these are in simp even
  // in the level that brings them: the user 2026-12-14, simp for the bookkeeping)
  const SIMP_WORLD = { 'ProbGame.Worlds.10-Hypergeometric': ['List.length_nil', 'List.length_cons', 'List.map_nil', 'List.map_cons', 'List.count_nil', 'count_true_cons', 'count_false_cons', 'List.not_mem_nil', 'and_false', 'Finset.filter_false', 'Finset.filter_singleton', 'Finset.card_empty', 'Finset.card_singleton', 'Finset.mem_singleton', 'Finset.mem_filter', 'nodupLists_zero', 'Nat.descFactorial_zero', 'List.nodup_nil', 'List.nodup_cons', 'List.mem_cons', 'beq_iff_eq', 'mem_urn', 'Nat.add_right_cancel_iff', '↓reduceIte'] }
  const SIMP_ITEMS = ['Ber_true', 'Ber_false', 'dirac_true', 'dirac_false', 'add_symm_eq_one', 'tsub_self', 'Bool.not_true', 'Bool.not_false', 'Bool.not_not', 'Bool.and_self',
    'Bool.true_beq', 'Bool.false_beq', 'beq_true', 'beq_false', 'beq_self_eq_true', 'Bool.cond_true', 'Bool.cond_false', 'Bool.cond_self', 'bind_dirac', 'dirac_bind', 'Bool.and_not_self',
    'Bool.or_not_self', 'ENNReal.one_ne_top', 'Bool.toNat_true', 'Bool.toNat_false', 'pow_zero', 'Nat.choose_zero_right',
    'Nat.cast_one', 'Ber_bind_apply', 'dirac_self', 'dirac_zero_succ',
    'zero_add', 'add_zero', 'mul_one', 'one_mul', 'mul_zero', 'zero_mul', 'Bool.true_and', 'Bool.false_and', 'Bool.true_or', 'Bool.false_or',
    'tsub_zero', 'mass_zero']
  // (and_self, and_true, true_and: a review of 2026-12-11 had `True ∧ True` left over after simp, with
  // neither constructor nor trivial at hand; Lean's simp closes it)
  const SIMP_ALWAYS = ['Function.comp_apply', 'id_eq', 'and_self', 'and_true', 'true_and']
  const SIMP = new Set([...SIMP_ITEMS, ...SIMP_ALWAYS])
  // the head of a level's lemma: `@[simp] theorem` for a lemma that later goes into the game's simp
  // the tactic a part of a line starts with: one of the inventory's
  let TACTIC_RE = null
  const TACTIC_HEAD = () => TACTIC_RE ??= new RegExp(`^(${INVENTORY.filter(i => i.kind === 'tactic' && i.name !== '<;>').map(i => i.name)
    .sort((x, y) => y.length - x.length).map(n => n.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')).join('|')})(?=\\s|\\[|$)`)
  // (the switch ↑: of the tool bar: Lean writes the type at every arrow, (↑p : ℝ≥0∞) or (↑p : ℝ); the
  // statement goes to Lean with the option, and the goals come back with it. From [0, 1] on, where the
  // numbers of I become masses (back since 2026-12-08, the user))
  // (the files of the worlds as they are now: since 2026-12-11 Uniform and Hypergeometric had lost it by
  // their new names; also where hovering over a goal is on, 2026-12-16, the user: only where it is needed)
  const TYPES_WORLDS = new Set(['ProbGame.Worlds.04-UnitInterval', 'ProbGame.Worlds.05-Bernoulli',
    'ProbGame.Worlds.08-Binomial', 'ProbGame.Worlds.09-Uniform', 'ProbGame.Worlds.10-Hypergeometric'])
  const typesHere = () => TYPES_WORLDS.has(document.querySelector('.pg-level')?.dataset.world)
  const typesOn = () => { if (!typesHere()) return false; try { return localStorage.getItem('pg:types') === '1' } catch { return false } }
  const leanStatement = s => `${typesOn() ? 'set_option pp.coercions.types true in\n' : ''}example ${s}`
  // (with the option, a variable p : I reads p : (↑I : Type); back to ↑I)
  // (and a mass as the statements write it: `Ber p {true}`, `f true {x}`, not Lean's `(Ber p) {true}`; the
  // brackets stay around a move or a block, `(P.map f) {true}`)
  // (since 2026-12-11 also `hypergeometric t f (k + m) {k}`, `urnSeq t f n {l}`, `uniformOn ↑S ↑T`: a name with words,
  // arrows and bracketed terms as its arguments)
  // (the instances of a type, as [Fintype α] or inst✝ : DecidableEq α, are not shown: only Lean needs
  // them, the user, 2026-12-12; the statement keeps them for Lean)
  // (since 2026-12-16 every instance in a statement has a name, `[hP : IsProbabilityMeasure P]`, `[decα : DecidableEq α]`,
  // so that no inst✝ appears, the user; those of a type stay hidden, named or not, those of a distribution show)
  const TYPE_CLASSES = 'Fintype|DecidableEq|MeasurableSpace|DiscreteMeasurableSpace|MeasurableSingletonClass|DecidablePred'
  const HIDDEN_INST = new RegExp(`\\s*\\[(?:[^\\s:\\[\\]]+ : )?(?:${TYPE_CLASSES}) [^\\[\\]]*\\]`, 'g')
  const TYPE_INST_LINE = new RegExp(`^[^\\s:]+(?: [^\\s:]+)* : (?:${TYPE_CLASSES}) .*\\n`, 'gm')
  // (a do_draw block broken over lines: Lean indents it from where it stands, inside `(…).map f` two
  // more than as the left side of =; here its lines always start two after its bracket, the user;
  // only spaces are taken away, so that the hovers still match, see hoverPre)
  const doIndent = g => {
    const ls = g.split('\n'), ind = s => /^ */.exec(s)[0].length
    for (let i = 0; i + 1 < ls.length; i++) {
      const m = /^(.*?)(\(?)do_draw\s*$/.exec(ls[i])
      if (!m) continue
      const want = m[1].length + 2, have = ind(ls[i + 1]), d = have - want
      if (d <= 0) continue
      // (the block: up to its closing bracket, or, without one, as long as the lines are indented as it)
      let depth = 1
      for (let j = i + 1; j < ls.length; j++) {
        if (m[2] ? depth <= 0 : ind(ls[j]) < have || !ls[j].trim()) break
        ls[j] = ls[j].slice(Math.min(d, ind(ls[j])))
        if (m[2]) for (const ch of ls[j]) depth += ch === '(' ? 1 : ch === ')' ? -1 : 0
      }
    }
    // (`….map` at the end of a line and its `fun` on the next: one line, where it fits, so that the fun
    // does not look like a line of the block above)
    for (let i = 0; i + 1 < ls.length; i++)
      if (/\.\w+$/.test(ls[i]) && /^\s*fun /.test(ls[i + 1]) && ls[i].length + 1 + ls[i + 1].trim().length <= 72)
        ls.splice(i, 2, `${ls[i]} ${ls[i + 1].trim()}`)
    return ls.join('\n')
  }
  const cleanGoal = g => doIndent(g.replace(/^inst✝\S* : .*\n/gm, '').replace(TYPE_INST_LINE, '').replace(/\(↑(\w+) : Type\)/g, '↑$1').replace(/\(([a-zA-Z]\w*(?: (?:↑?\w+|↑?\([^()]*\)))+)\) (\{|↑)/g, '$1 $2'))
  // (the pictures of the worlds' intros: beside the text on a large screen, above it on a phone)
  const ARROW = '<defs><marker id="pg-ah" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" fill="#2b3b58"/></marker></defs>'
  const WORLD_ART = {
    'ENNReal': `<svg viewBox="0 0 360 260" role="img" aria-label="[0, ∞]">${ARROW}
      <line x1="30" y1="120" x2="262" y2="120" stroke="#1f2b42" stroke-width="3"/>
      <line x1="270" y1="120" x2="300" y2="120" stroke="#1f2b42" stroke-width="3" stroke-dasharray="3 6"/>
      ${[0, 1, 2, 3].map(k => `<line x1="${40 + 70 * k}" y1="112" x2="${40 + 70 * k}" y2="128" stroke="#1f2b42" stroke-width="2"/><text x="${40 + 70 * k}" y="150" text-anchor="middle" class="pg-art-num">${k}</text>`).join('')}
      <circle cx="330" cy="120" r="9" fill="#3f5378"/><text x="330" y="100" text-anchor="middle" class="pg-art-num">∞</text>
      <path d="M110,100 C95,60 55,60 42,100" fill="none" stroke="#c0392b" stroke-width="2.5" marker-end="url(#pg-ah)"/>
      <line x1="30" y1="96" x2="30" y2="134" stroke="#c0392b" stroke-width="4"/>
      <text x="76" y="50" text-anchor="middle" class="pg-art-label">1 − 2 = 0</text>
      <path d="M180,160 C220,225 300,225 328,136" fill="none" stroke="#2b3b58" stroke-width="2.5" marker-end="url(#pg-ah)"/>
      <text x="252" y="232" text-anchor="middle" class="pg-art-label">∞ + a = ∞</text>
    </svg>`,
    'Unit-Interval': `<svg viewBox="0 0 360 260" role="img" aria-label="p and σ p in [0, 1]">${ARROW}
      <line x1="40" y1="130" x2="320" y2="130" stroke="#1f2b42" stroke-width="4"/>
      <line x1="40" y1="118" x2="40" y2="142" stroke="#1f2b42" stroke-width="3"/><line x1="320" y1="118" x2="320" y2="142" stroke="#1f2b42" stroke-width="3"/>
      <text x="40" y="166" text-anchor="middle" class="pg-art-num">0</text><text x="320" y="166" text-anchor="middle" class="pg-art-num">1</text>
      <line x1="180" y1="70" x2="180" y2="190" stroke="#5c6b88" stroke-width="1.5" stroke-dasharray="4 5"/>
      <circle cx="124" cy="130" r="8" fill="#2e6fb8"/><text x="124" y="166" text-anchor="middle" class="pg-art-label">p</text>
      <circle cx="236" cy="130" r="8" fill="#3f5378"/><text x="236" y="166" text-anchor="middle" class="pg-art-label">σ p</text>
      <path d="M130,112 C150,70 210,70 230,112" fill="none" stroke="#2b3b58" stroke-width="2.5" marker-end="url(#pg-ah)"/>
      <text x="180" y="62" text-anchor="middle" class="pg-art-label">σ</text>
      <path d="M40,200 L40,210 L124,210 L124,200" fill="none" stroke="#2e6fb8" stroke-width="2"/><text x="82" y="234" text-anchor="middle" class="pg-art-num">p</text>
      <path d="M236,200 L236,210 L320,210 L320,200" fill="none" stroke="#2e6fb8" stroke-width="2"/><text x="278" y="234" text-anchor="middle" class="pg-art-num">p</text>
      <path d="M40,190 L40,180" fill="none"/>
    </svg>`,
  }
  // (portraits from Wikimedia Commons, 300 px, in img/ of the site: the person, a sentence, the credit)
  const C = 'https://commons.wikimedia.org/wiki/File:'
  const PD = { en: 'public domain', de: 'gemeinfrei' }
  const PORTRAITS = {
    'Bool': { img: 'boole.jpg', name: 'George Boole', life: '1815–1864',
      en: { at: 'Born in Lincoln, from 1849 professor in Cork, died near Cork.' },
      de: { at: 'Geboren in Lincoln, ab 1849 Professor in Cork, gestorben bei Cork.' },
      by: 'engraving, c. 1865', lic: PD, src: C + 'George_Boole.jpg' },
    'Discrete': { img: 'kolmogorov.jpg', name: 'Andrey Kolmogorov', life: '1903–1987',
      en: { at: 'Born in Tambov, professor in Moscow, died in Moscow.', world: 'His axioms of 1933: a distribution is a measure with total mass 1. A Measure with [IsProbabilityMeasure P] is exactly that.' },
      de: { at: 'Geboren in Tambow, Professor in Moskau, gestorben in Moskau.', world: 'Seine Axiome von 1933: Eine Verteilung ist ein Maß mit Gesamtmasse 1. Ein Measure mit [IsProbabilityMeasure P] ist genau das.' },
      by: 'Konrad Jacobs, Oberwolfach', lic: { en: 'CC BY-SA 2.0 de', de: 'CC BY-SA 2.0 de' }, src: C + 'Andrej_Nikolajewitsch_Kolmogorov.jpg' },
    'Bernoulli': { img: 'bernoulli.jpg', name: 'Jakob Bernoulli', life: '1655–1705',
      en: { at: 'Born and died in Basel, professor of mathematics in Basel; travels to France, the Netherlands and England.', world: 'Ber p is a Bernoulli trial: true with probability p. In his Ars Conjectandi (1713) he proved that, when a Bernoulli trial is repeated successively and independently a large number of times, the share of true comes close to p.' },
      de: { at: 'Geboren und gestorben in Basel, Professor der Mathematik in Basel; Reisen nach Frankreich, in die Niederlande und nach England.', world: 'Ber p ist ein Bernoulli-Versuch: true mit Wahrscheinlichkeit p. In seiner Ars Conjectandi (1713) bewies er, dass der Anteil der true nahe an p kommt, wenn man einen Bernoulli-Versuch sehr oft unabhängig hintereinander wiederholt.' },
      by: 'Niklaus Bernoulli, 1687', lic: PD, src: C + 'Jakob_Bernoulli.jpg' },
    'Binomial': { img: 'pascal.jpg', sig: 'pascal-signature.png', sigSrc: C + 'Blaise_Pascal_signature.svg', name: 'Blaise Pascal', life: '1623–1662',
      en: { at: 'Born in Clermont in Auvergne, lived in Rouen and Paris, died in Paris.', world: 'His Traité du triangle arithmétique (1654) is the triangle of this world, and with Fermat he founded the calculus of chances in the same year.' },
      de: { at: 'Geboren in Clermont in der Auvergne, lebte in Rouen und Paris, gestorben in Paris.', world: 'Sein Traité du triangle arithmétique (1654) ist das Dreieck dieser Welt, und mit Fermat begründete er im selben Jahr die Wahrscheinlichkeitsrechnung.' },
      by: 'after François Quesnel', lic: PD, src: C + 'Blaise_Pascal_Versailles.JPG' },
    'Uniform': { img: 'laplace.jpg', sig: 'laplace-signature.png', sigSrc: C + 'Pierre-Simon_Laplace_signature.svg', name: 'Pierre-Simon Laplace', life: '1749–1827',
      en: { at: 'Born in Beaumont-en-Auge in Normandy, professor at the École militaire in Paris, died in Paris.', world: 'In his Théorie analytique des probabilités (1812), the probability of an event is the number of favourable cases divided by the number of all cases, when all are equally possible. That is uniformOn: #(S ∩ T) / #S.' },
      de: { at: 'Geboren in Beaumont-en-Auge in der Normandie, Professor an der École militaire in Paris, gestorben in Paris.', world: 'In seiner Théorie analytique des probabilités (1812) ist die Wahrscheinlichkeit eines Ereignisses die Zahl der günstigen Fälle geteilt durch die Zahl aller Fälle, wenn alle gleich möglich sind: das Laplace-Experiment. Das ist uniformOn: #(S ∩ T) / #S.' },
      by: 'Paulin Guérin, 1838', lic: PD, src: C + 'Pierre-Simon_Laplace.jpg' },
    'Hypergeometric': { img: 'huygens.jpg', sig: 'huygens-signature.png', sigSrc: C + 'Unterschrift_Christiaan_Huygens_niederländischer_Astronom,_Mathematiker_und_Physiker.svg', name: 'Christiaan Huygens', life: '1629–1695',
      en: { at: 'Born in The Hague, member of the Académie des sciences in Paris from 1666 to 1681, died in The Hague.', world: 'His De ratiociniis in ludo aleae (1657) is the first book on probability. One of the problems at its end: from 4 white and 8 black counters, draw 7 blindfold; what is the chance of exactly 3 white ones? That is a hypergeometric distribution.' },
      de: { at: 'Geboren in Den Haag, von 1666 bis 1681 Mitglied der Académie des sciences in Paris, gestorben in Den Haag.', world: 'Sein De ratiociniis in ludo aleae (1657) ist das erste Buch über Wahrscheinlichkeit. Eine der Aufgaben an seinem Ende: Aus 4 weißen und 8 schwarzen Steinen zieht man mit verbundenen Augen 7; wie groß ist die Chance auf genau 3 weiße? Das ist eine hypergeometrische Verteilung.' },
      by: 'Caspar Netscher, 1671', lic: PD, src: C + 'Caspar_Netscher_-_Christiaan_Huygens,_the_astronomer,_1671.jpg' },
  }
  const worldSlug = () => location.pathname.split('/').filter(Boolean).pop() ?? ''
  const imgBase = () => location.pathname.replace(/index\.html$/, '').replace(/[^/]+\/$/, '') + 'img/'
  const portraitNode = p => {
    const t = p[LANG] ?? p.en, f = el('figure', 'pg-portrait'), img = el('img'), cap = el('figcaption'), cred = el('div', 'pg-portrait-credit')
    img.src = imgBase() + p.img; img.alt = p.name; img.loading = 'lazy'
    const link = (href, text) => { const a = el('a', null, text); a.href = href; a.target = '_blank'; a.rel = 'noopener'; return a }
    cap.append(el('div', 'pg-portrait-name', `${p.name} (${p.life})`), el('div', 'pg-portrait-at', t.at))
    if (t.world) cap.append(el('div', 'pg-portrait-text', t.world))
    if (p.sig) { const s = el('img', 'pg-portrait-sig'); s.src = imgBase() + p.sig; s.alt = `${tr('Signature')}: ${p.name}`; s.loading = 'lazy'; cap.append(s) }
    cred.append(link(p.src, `${tr('Picture')}: ${tr(p.by)}, ${p.lic[LANG] ?? p.lic.en}, Wikimedia Commons`))
    if (p.sig) cred.append(' · ', link(p.sigSrc, `${tr('Signature')}: ${PD[LANG] ?? PD.en}, Wikimedia Commons`))
    cap.append(cred); f.append(img, cap)
    return f
  }
  // (the intro: its text, and the portrait and the picture of the world when there are)
  const introNodes = nodes => {
    const a = WORLD_ART[worldSlug()], p = PORTRAITS[worldSlug()]
    if (!a && !p) return nodes
    const box = el('div', 'pg-intro'), text = el('div', 'pg-intro-text'), pic = el('div', 'pg-intro-art')
    text.append(...nodes)
    if (p) pic.append(portraitNode(p))
    if (a) pic.insertAdjacentHTML('beforeend', a)
    box.append(pic, text)
    return [box]
  }
  // (a level that proves two lemmas at once, A ∧ B: their names in a comment over `example`, so that the
  // player sees where Ber_true and Ber_false come from, the user)
  const theoremHead = lemma => lemma.includes(',') ? `-- ${lemma.split(',').map(x => x.trim()).join(', ')}\nexample` : `${SIMP.has(lemma) ? '@[simp] ' : ''}theorem ${lemma}`
  // the rules of the game's simp with the inventory `inv`, without those new in the level (`newHere`)
  const simpRulesOf = (inv, newHere, world) => [...SIMP_ALWAYS, ...SIMP_ITEMS.filter(n => inv.has(n)), ].filter(n => !newHere.has(n)).concat((SIMP_WORLD[world] ?? []).filter(n => n.startsWith('↓') || inv.has(n)))
  // a line as Lean gets it: the game's simp as simp only with its rules
  // (and the game's push_cast closes a goal that became x = x, as simp does; Mathlib's leaves it open)
  // (and the game's constructor as apply And.intro: Lean's constructor also closes a = a, by Eq.refl, as rfl
  // would, even in a level without rfl; the game's splits A ∧ B, and nothing else)
  const simpToLean = (line, rules) => line.split('<;>').map(p => p.replace(/^(\s*)simp(?:\s*\[(.*)\])?(\s+at\s.*?)?\s*$/, (_, sp, args, at) => `${sp}simp only [${[...rules, ...(args ? [args] : []), 'Nat.reduceAdd', 'Nat.reduceBEq'].join(', ')}]${at ?? ''} `).replace(/^(\s*)constructor\s*$/, '$1(first | apply And.intro | apply Iff.intro) ').replace(/^(\s*)push_cast\s*$/, '$1push_cast [eq_self_iff_true] ')).join('<;>')
  let HOVER = null
  function hoverShow(chip, sig, text) {
    hoverHide()
    // (a choice bubble is open: it stays on top, no statement box over it, the user 2026-12-19)
    if ([...document.querySelectorAll('.pg-chip-pop')].some(p => p.isConnected && p.offsetParent)) return
    HOVER = document.createElement('div'); HOVER.className = 'pg-chip-peek pg-chip-hover'
    const c = document.createElement('code'); c.className = 'pg-inv-sig'; c.textContent = sig
    const d = document.createElement('div'); d.textContent = text ?? ''
    HOVER.append(c, d); HOVER.chip = chip; document.body.append(HOVER)
    const r = chip.getBoundingClientRect(), w = HOVER.offsetWidth, h = HOVER.offsetHeight
    HOVER.style.left = Math.max(8, Math.min(r.left, innerWidth - w - 8)) + 'px'
    HOVER.style.top = (r.bottom + 6 + h < innerHeight ? r.bottom + 6 : Math.max(8, r.top - 6 - h)) + 'px'
  }
  function hoverHide() { HOVER?.remove(); HOVER = null }
  // LEAN_SIGS begin (written by tests/sigs.py)
  const LEAN_SIGS = {
    "prob_iff": "theorem prob_iff {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] (P : Measure α) : IsProbabilityMeasure P ↔ ∑ a, P {a} = 1",
    "prob_Ber": "theorem prob_Ber (p : I) : IsProbabilityMeasure (Ber p)",
    "prob_bind": "theorem prob_bind (P : Measure Bool) (κ : Bool → Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure (κ true)] [IsProbabilityMeasure (κ false)] : IsProbabilityMeasure (do_draw let x ← P; κ x)",
    "mass_total": "theorem mass_total (P : Measure Bool) [IsProbabilityMeasure P] : P {true} + P {false} = 1",
    "le_self_add": "theorem le_self_add {α : Type u} [Add α] [LE α] [CanonicallyOrderedAdd α] {a b : α} : a ≤ a + b",
    "mass_le_one": "theorem mass_le_one (P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : P {b} ≤ 1",
    "ne_top_of_le_ne_top": "theorem ne_top_of_le_ne_top {α : Type u} [PartialOrder α] [OrderTop α] {a b : α} (hb : b ≠ ⊤) (hab : a ≤ b) : a ≠ ⊤",
    "ENNReal.one_ne_top": "theorem ENNReal.one_ne_top : 1 ≠ ∞",
    "mass_ne_top": "theorem mass_ne_top {P : Measure Bool} [IsProbabilityMeasure P] {b : Bool} : P {b} ≠ ∞",
    "tsub_zero": "theorem tsub_zero {α : Type u_1} [PartialOrder α] [AddCommMonoid α] [Sub α] [OrderedSub α] (a : α) : a - 0 = a",
    "tsub_self": "theorem tsub_self {α : Type u_1} [AddCommMonoid α] [PartialOrder α] [CanonicallyOrderedAdd α] [Sub α] [OrderedSub α] (a : α) : a - a = 0",
    "add_top": "theorem add_top {α : Type u_2} [LinearOrderedAddCommMonoidWithTop α] (a : α) : a + ⊤ = ⊤",
    "top_add": "theorem top_add {α : Type u_2} [LinearOrderedAddCommMonoidWithTop α] (a : α) : ⊤ + a = ⊤",
    "ENNReal.add_sub_cancel_left": "theorem ENNReal.add_sub_cancel_left {a b : ℝ≥0∞} (ha : a ≠ ∞) : a + b - a = b",
    "bind_apply": "theorem bind_apply {α β : Type} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β] (P : Measure α) (κ : α → Measure β) (b : β) : (do_draw let a ← P; κ a) {b} = ∑ a, P {a} * (κ a) {b}",
    "bind_true": "theorem bind_true (P : Measure Bool) (κ : Bool → Measure Bool) : (do_draw let x ← P; κ x) {true} = P {true} * (κ true) {true} + P {false} * (κ false) {true}",
    "mul_one": "theorem mul_one {M : Type u_2} [MulOneClass M] (a : M) : a * 1 = a",
    "mul_zero": "theorem mul_zero {M₀ : Type u} [self : MulZeroClass M₀] (a : M₀) : a * 0 = 0",
    "add_comm": "theorem add_comm {G : Type u_1} [AddCommMagma G] (a b : G) : a + b = b + a",
    "mass_not": "theorem mass_not (P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : P {b} = 1 - P {!b}",
    "bool_ext": "theorem bool_ext (P Q : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : P {true} = Q {true}) : P = Q",
    "Ber_true": "theorem Ber_true (p : I) : (Ber p) {true} = (↑p : ℝ≥0∞)",
    "Ber_def": "theorem Ber_def (p : I) : Ber p = (↑p : ℝ≥0∞) • dirac true + (↑(σ p) : ℝ≥0∞) • dirac false",
    "Ber_false": "theorem Ber_false (p : I) : (Ber p) {false} = (↑(σ p) : ℝ≥0∞)",
    "map_not_true": "theorem map_not_true (P : Measure Bool) : (P.map not) {true} = P {false}",
    "map_apply": "theorem map_apply {α β : Type} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β] [DecidableEq β] (f : α → β) (P : Measure α) (b : β) : (P.map f) {b} = ∑ a with f a = b, P {a}",
    "sum_with": "theorem sum_with {α β : Type} [Fintype α] [DecidableEq β] (f : α → β) (b : β) g : ∑ a with f a = b, g a = ∑ a, bif f a == b then g a else 0",
    "map_bool": "theorem map_bool (f : Bool → Bool) (P : Measure Bool) (b : Bool) : (P.map f) {b} = (bif f true == b then P {true} else 0) + bif f false == b then P {false} else 0",
    "Fintype.sum_bool": "theorem Fintype.sum_bool {α : Type u_1} [AddCommMonoid α] (f : Bool → α) : ∑ b, f b = f true + f false",
    "Bool.true_beq": "theorem Bool.true_beq (b : Bool) : (true == b) = b",
    "beq_false": "theorem beq_false (b : Bool) : (b == false) = !b",
    "beq_true": "theorem beq_true (b : Bool) : (b == true) = b",
    "Bool.not_true": "theorem Bool.not_true : (!true) = false",
    "Bool.not_false": "theorem Bool.not_false : (!false) = true",
    "Bool.cond_true": "theorem Bool.cond_true {α : Sort u} {a b : α} : (bif true then a else b) = a",
    "Bool.true_and": "theorem Bool.true_and (b : Bool) : (true && b) = b",
    "Bool.false_and": "theorem Bool.false_and (b : Bool) : (false && b) = false",
    "Bool.true_or": "theorem Bool.true_or (b : Bool) : (true || b) = true",
    "Bool.false_or": "theorem Bool.false_or (b : Bool) : (false || b) = b",
    "Bool.not_and": "theorem Bool.not_and (x y : Bool) : (!(x && y)) = (!x || !y)",
    "Bool.cond_self": "theorem Bool.cond_self {α : Sort u_1} (c : Bool) (t : α) : (bif c then t else t) = t",
    "Bool.cond_false": "theorem Bool.cond_false {α : Sort u} {a b : α} : (bif false then a else b) = b",
    "zero_add": "theorem zero_add {M : Type u_2} [AddZeroClass M] (a : M) : 0 + a = a",
    "Ber_total": "theorem Ber_total (p : I) : (Ber p) {true} + (Ber p) {false} = 1",
    "dirac_apply": "theorem dirac_apply {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α] (a b : α) : (dirac a) {b} = bif a == b then 1 else 0",
    "ne_top_of_le_one": "theorem ne_top_of_le_one (a : ℝ≥0∞) (h : a ≤ 1) : a ≠ ∞",
    "add_symm_eq_one": "theorem add_symm_eq_one (p : I) : (↑p : ℝ≥0∞) + (↑(σ p) : ℝ≥0∞) = 1",
    "eq_Ber": "theorem eq_Ber (P : Measure Bool) [IsProbabilityMeasure P] (p : I) (h : P {true} = (↑p : ℝ≥0∞)) : P = Ber p",
    "mass_one": "theorem mass_one : (↑1 : ℝ≥0∞) = 1",
    "dirac_true": "theorem dirac_true (b : Bool) : (dirac b) {true} = bif b then 1 else 0",
    "dirac_false": "theorem dirac_false (b : Bool) : (dirac b) {false} = bif b then 0 else 1",
    "map_const": "theorem map_const (P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : (P.map fun x => b) = dirac b",
    "map_dirac": "theorem map_dirac {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] (a : α) (f : α → β) : (dirac a).map f = dirac (f a)",
    "map_id": "theorem map_id {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] (P : Measure α) : (P.map fun x => x) = P",
    "Bool.false_beq": "theorem Bool.false_beq (b : Bool) : (false == b) = !b",
    "map_map": "theorem map_map {α β γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [DiscreteMeasurableSpace β] (P : Measure α) (f : α → β) (g : β → γ) : (P.map f).map g = P.map fun x => g (f x)",
    "Bool.cond_not": "theorem Bool.cond_not {α : Sort u_1} (b : Bool) (t e : α) : (bif !b then t else e) = bif b then e else t",
    "bind_map": "theorem bind_map {α β γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [DiscreteMeasurableSpace β] (P : Measure α) (f : α → β) (κ : β → Measure γ) : (do_draw let x ← P.map f; κ x) = do_draw let x ← P; κ (f x)",
    "add_mul": "theorem add_mul {R : Type v} [Mul R] [Add R] [RightDistribClass R] (a b c : R) : (a + b) * c = a * c + b * c",
    "mul_add": "theorem mul_add {R : Type v} [Mul R] [Add R] [LeftDistribClass R] (a b c : R) : a * (b + c) = a * b + a * c",
    "eq_symm_of_add": "theorem eq_symm_of_add (a : ℝ≥0∞) (p : I) (h : a + (↑p : ℝ≥0∞) = 1) : a = (↑(σ p) : ℝ≥0∞)",
    "map_bind": "theorem map_bind {α β γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [DiscreteMeasurableSpace β] (P : Measure α) (κ : α → Measure β) (f : β → γ) : (do_draw let x ← P; κ x).map f = do_draw let x ← P; (κ x).map f",
    "Ber_unused": "theorem Ber_unused {β : Type} [MeasurableSpace β] (p : I) (Q : Measure β) : (do_draw let __x ← Ber p; Q) = Q",
    "binomial_zero": "theorem binomial_zero (p : I) : binomial p 0 = dirac 0",
    "binomial_one": "theorem binomial_one (p : I) : binomial p 1 = (Ber p).map Bool.toNat",
    "binomial_succ": "theorem binomial_succ (p : I) (n : ℕ) : binomial p (n + 1) = do_draw let X ← Ber p; let Y ← binomial p n; dirac (X.toNat + Y)",
    "bind_bind": "theorem bind_bind {α β γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [DiscreteMeasurableSpace β] (P : Measure α) (κ : α → Measure β) (η : β → Measure γ) : (do_draw let y ← (do_draw let x ← P; κ x); η y) = do_draw let x ← P; let y ← κ x; η y",
    "dirac_bind": "theorem dirac_bind {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] (a : α) (κ : α → Measure β) : (do_draw let x ← dirac a; κ x) = κ a",
    "add_zero": "theorem add_zero {M : Type u_2} [AddZeroClass M] (a : M) : a + 0 = a",
    "add_assoc": "theorem add_assoc {G : Type u_1} [AddSemigroup G] (a b c : G) : a + b + c = a + (b + c)",
    "bind_dirac_eq_map": "theorem bind_dirac_eq_map {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] (P : Measure α) (f : α → β) : (do_draw let x ← P; dirac (f x)) = P.map f",
    "bind_dirac": "theorem bind_dirac {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] (P : Measure α) : (do_draw let x ← P; dirac x) = P",
    "Bool.and_self": "theorem Bool.and_self (b : Bool) : (b && b) = b",
    "Bool.not_not": "theorem Bool.not_not (b : Bool) : (!!b) = b",
    "Bool.apply_apply_apply": "theorem Bool.apply_apply_apply (f : Bool → Bool) (x : Bool) : f (f (f x)) = f x",
    "mass_zero": "theorem mass_zero : (↑0 : ℝ≥0∞) = 0",
    "mass_mul": "theorem mass_mul (p q : I) : (↑(p * q) : ℝ≥0∞) = (↑p : ℝ≥0∞) * (↑q : ℝ≥0∞)",
    "Ber_bind_apply": "theorem Ber_bind_apply {β : Type} [MeasurableSpace β] [MeasurableSingletonClass β] (p : I) (κ : Bool → Measure β) (x : β) : (do_draw let b ← Ber p; κ b) {x} = (↑p : ℝ≥0∞) * (κ true) {x} + (↑(σ p) : ℝ≥0∞) * (κ false) {x}",
    "beq_self_eq_true": "theorem beq_self_eq_true {α : Type u_1} [BEq α] [ReflBEq α] (a : α) : (a == a) = true",
    "dirac_self": "theorem dirac_self {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α] (a : α) : (dirac a) {a} = 1",
    "dirac_zero_succ": "theorem dirac_zero_succ (k : ℕ) : (dirac 0) {k + 1} = 0",
    "map_one_add_apply_succ": "theorem map_one_add_apply_succ {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] (P : Measure α) (f : α → ℕ) (k : ℕ) : (P.map fun x => 1 + f x) {k + 1} = (P.map f) {k}",
    "iidSequence_map_count_succ_succ": "theorem iidSequence_map_count_succ_succ (p : I) (n k : ℕ) : ((iidSequence (n + 1) (Ber p)).map fun l => l.count true : Set ℕ → ℝ≥0∞) {k + 1} = (↑p : ℝ≥0∞) * ((iidSequence n (Ber p)).map fun l => l.count true : Set ℕ → ℝ≥0∞) {k} + (↑(σ p) : ℝ≥0∞) * ((iidSequence n (Ber p)).map fun l => l.count true : Set ℕ → ℝ≥0∞) {k + 1}",
    "iidSequence_map_count_succ_zero": "theorem iidSequence_map_count_succ_zero (p : I) (n : ℕ) : ((iidSequence (n + 1) (Ber p)).map fun l => l.count true : Set ℕ → ℝ≥0∞) {0} = (↑(σ p) : ℝ≥0∞) * ((iidSequence n (Ber p)).map fun l => l.count true : Set ℕ → ℝ≥0∞) {0}",
    "Bool.toNat_true": "theorem Bool.toNat_true : true.toNat = 1",
    "Bool.toNat_false": "theorem Bool.toNat_false : false.toNat = 0",
    "add_apply": "theorem add_apply {F : Type u_1} {α : outParam (Type u_2)} {β : outParam (Type u_3)} {inst✝ : FunLike F α β} {inst✝¹ : Add β} {inst✝² : Add F} [self : IsAddApply F] (f g : F) (x : α) : (f + g : α → β) x = (f : α → β) x + (g : α → β) x",
    "smul_apply": "theorem smul_apply {M : Type u_1} {F : Type u_2} {α : outParam (Type u_3)} {β : outParam (Type u_4)} {inst✝ : FunLike F α β} {inst✝¹ : SMul M β} {inst✝² : SMul M F} [self : IsSMulApply M F] (f : F) (n : M) (x : α) : (n • f : α → β) x = n • (f : α → β) x",
    "map_add": "theorem map_add {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] (P Q : Measure α) (f : α → β) : (P + Q).map f = P.map f + Q.map f",
    "map_smul": "theorem map_smul {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] (c : ℝ≥0∞) (P : Measure α) (f : α → β) : (c • P).map f = c • P.map f",
    "smul_eq_mul": "theorem smul_eq_mul {α : Type u_9} [Mul α] (a b : α) : a • b = a * b",
    "pow_zero": "theorem pow_zero {M : Type u_2} [Monoid M] (a : M) : a ^ 0 = 1",
    "mul_comm": "theorem mul_comm {G : Type u_1} [CommMagma G] (a b : G) : a * b = b * a",
    "one_mul": "theorem one_mul {M : Type u_2} [MulOneClass M] (a : M) : 1 * a = a",
    "zero_mul": "theorem zero_mul {M₀ : Type u} [self : MulZeroClass M₀] (a : M₀) : 0 * a = 0",
    "add_right_comm": "theorem add_right_comm {G : Type u_3} [AddCommSemigroup G] (a b c : G) : a + b + c = a + c + b",
    "Nat.choose_zero_right": "theorem Nat.choose_zero_right (n : ℕ) : n.choose 0 = 1",
    "Nat.cast_one": "theorem Nat.cast_one {R : Type u_1} [AddMonoidWithOne R] : (↑1 : R) = 1",
    "iidSequence_zero": "theorem iidSequence_zero {α : Type} [MeasurableSpace α] (P : Measure α) : iidSequence 0 P = dirac []",
    "iidSequence_succ": "theorem iidSequence_succ {α : Type} [MeasurableSpace α] (P : Measure α) (n : ℕ) : iidSequence (n + 1) P = do_draw let y ← P; let l ← iidSequence n P; dirac (y :: l)",
    "iidSequence_succ_apply_cons": "theorem iidSequence_succ_apply_cons {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] (P : Measure α) (n : ℕ) (a : α) (l : List α) : (iidSequence (n + 1) P : Set (List α) → ℝ≥0∞) {a :: l} = P {a} * (iidSequence n P : Set (List α) → ℝ≥0∞) {l}",
    "iidSequence_zero_apply_nil": "theorem iidSequence_zero_apply_nil {α : Type} [MeasurableSpace α] (P : Measure α) : (iidSequence 0 P : Set (List α) → ℝ≥0∞) {[]} = 1",
    "count_true_cons": "theorem count_true_cons (y : Bool) (l : List Bool) : (y :: l).count true = y.toNat + l.count true",
    "count_false_cons": "theorem count_false_cons (y : Bool) (l : List Bool) : (y :: l).count false = (!y).toNat + l.count false",
    "List.length_nil": "theorem List.length_nil {α : Type u} : [].length = 0",
    "List.count_nil": "theorem List.count_nil {α : Type u_1} [BEq α] {a : α} : ([]).count a = 0",
    "List.length_cons": "theorem List.length_cons {α : Type u} {a : α} {as : List α} : (a :: as).length = as.length + 1",
    "mass_cons": "theorem mass_cons (p : I) (y : Bool) (l : List Bool) : (Ber p) {y} * ((↑p : ℝ≥0∞) ^ l.count true * (↑(σ p) : ℝ≥0∞) ^ l.count false) = (↑p : ℝ≥0∞) ^ (y :: l).count true * (↑(σ p) : ℝ≥0∞) ^ (y :: l).count false",
    "iidSequence_Ber_apply": "theorem iidSequence_Ber_apply (p : I) (l : List Bool) : (iidSequence l.length (Ber p) : Set (List Bool) → ℝ≥0∞) {l} = (↑p : ℝ≥0∞) ^ l.count true * (↑(σ p) : ℝ≥0∞) ^ l.count false",
    "binomial_eq_count": "theorem binomial_eq_count (p : I) (n : ℕ) : binomial p n = (iidSequence n (Ber p)).map fun l => l.count true",
    "Nat.cast_mul": "theorem Nat.cast_mul {α : Type u_1} [NonAssocSemiring α] (m n : ℕ) : (↑(m * n) : α) = (↑m : α) * (↑n : α)",
    "mul_left_comm": "theorem mul_left_comm {G : Type u_3} [CommSemigroup G] (a b c : G) : a * (b * c) = b * (a * c)",
    "Finset.mem_univ": "theorem Finset.mem_univ {α : Type u_1} [Fintype α] (x : α) : x ∈ univ",
    "Finset.sum_const": "theorem Finset.sum_const {ι : Type u_1} {M : Type u_4} {s : Finset ι} [AddCommMonoid M] (b : M) : ∑ _x ∈ s, b = #s • b",
    "Finset.coe_singleton": "theorem Finset.coe_singleton {α : Type u_1} (a : α) : (↑{a} : Set α) = {a}",
    "uniformOn_def": "theorem uniformOn_def {α : Type} [MeasurableSpace α] (s : Set α) : uniformOn s = (Measure.count s)⁻¹ • Measure.count.restrict s",
    "Measure.count_apply_finset": "theorem Measure.count_apply_finset {α : Type u_1} [MeasurableSpace α] [MeasurableSingletonClass α] (s : Finset α) : Measure.count (↑s : Set α) = (↑(#s) : ℝ≥0∞)",
    "count_restrict_finset": "theorem count_restrict_finset {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [DecidableEq α] (S : Finset α) : Measure.count.restrict (↑S : Set α) = ∑ a ∈ S, dirac a",
    "uniformOn_eq_sum": "theorem uniformOn_eq_sum {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [DecidableEq α] (S : Finset α) : uniformOn (↑S : Set α) = (↑(#S) : ℝ≥0∞)⁻¹ • ∑ a ∈ S, dirac a",
    "Measure.dirac_apply": "theorem Measure.dirac_apply {α : Type u_1} [MeasurableSpace α] [MeasurableSingletonClass α] (a : α) (s : Set α) : (dirac a) s = s.indicator 1 a",
    "Set.indicator_apply": "theorem Set.indicator_apply {α : Type u_1} {M : Type u_3} [Zero M] (s : Set α) (f : α → M) (a : α) [Decidable (a ∈ s)] : s.indicator f a = if a ∈ s then f a else 0",
    "Pi.one_apply": "theorem Pi.one_apply {ι : Type u_1} {M : ι → Type u_5} [(i : ι) → One (M i)] (i : ι) : 1 i = 1",
    "dirac_apply_finset": "theorem dirac_apply_finset {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [DecidableEq α] (a : α) (T : Finset α) : (dirac a) (↑T : Set α) = if a ∈ T then 1 else 0",
    "sum_apply": "theorem sum_apply {F : Type u_8} {α : Type u_9} {β : Type u_10} {ι : Type u_11} [FunLike F α β] [AddCommMonoid β] [AddCommMonoid F] [IsZeroApply F] [IsAddApply F] (s : Finset ι) (f : ι → F) (x : α) : (∑ i ∈ s, f i : α → β) x = ∑ i ∈ s, (f i : α → β) x",
    "Finset.sum_boole": "theorem Finset.sum_boole {ι : Type u_1} {R : Type u_4} [AddCommMonoidWithOne R] (p : ι → Prop) [DecidablePred p] (s : Finset ι) : (∑ x ∈ s, if p x then 1 else 0) = (↑(#({x ∈ s | p x})) : R)",
    "Finset.filter_mem_eq_inter": "theorem Finset.filter_mem_eq_inter {α : Type u_1} [DecidableEq α] {s t : Finset α} [(i : α) → Decidable (i ∈ t)] : {i ∈ s | i ∈ t} = s ∩ t",
    "sum_dirac_apply": "theorem sum_dirac_apply {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [DecidableEq α] (S T : Finset α) : (∑ a ∈ S, dirac a) (↑T : Set α) = (↑(#(S ∩ T)) : ℝ≥0∞)",
    "ENNReal.div_eq_inv_mul": "theorem ENNReal.div_eq_inv_mul {a b : ℝ≥0∞} : a / b = b⁻¹ * a",
    "uniformOn_apply_singleton": "theorem uniformOn_apply_singleton {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [DecidableEq α] (S : Finset α) (b : α) (hb : b ∈ S) : (uniformOn (↑S : Set α) : Set α → ℝ≥0∞) {b} = 1 / (↑(#S) : ℝ≥0∞)",
    "uniformOn_apply_finset": "theorem uniformOn_apply_finset {Ω : Type u_1} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [DecidableEq Ω] {s t : Finset Ω} : (uniformOn (↑s : Set Ω) : Set Ω → ℝ≥0∞) (↑t : Set Ω) = (↑(#(s ∩ t)) : ℝ≥0∞) / (↑(#s) : ℝ≥0∞)",
    "Finset.inter_self": "theorem Finset.inter_self {α : Type u_1} [DecidableEq α] (s : Finset α) : s ∩ s = s",
    "Finset.card_singleton": "theorem Finset.card_singleton {α : Type u_1} (a : α) : #{a} = 1",
    "Finset.card_univ": "theorem Finset.card_univ {α : Type u_1} [Fintype α] : #univ = #α",
    "Fintype.card_fin": "theorem Fintype.card_fin (n : ℕ) : #(Fin n) = n",
    "Fintype.card_sum": "theorem Fintype.card_sum {α : Type u_1} {β : Type u_2} [Fintype α] [Fintype β] : #(α ⊕ β) = #α + #β",
    "Nat.cast_ne_zero": "theorem Nat.cast_ne_zero {R : Type u_1} [AddMonoidWithOne R] [CharZero R] {n : ℕ} : (↑n : R) ≠ 0 ↔ n ≠ 0",
    "ENNReal.natCast_ne_top": "theorem ENNReal.natCast_ne_top (n : ℕ) : (↑n : ℝ≥0∞) ≠ ∞",
    "Finset.inter_filter": "theorem Finset.inter_filter {α : Type u_1} (p : α → Prop) [DecidablePred p] [DecidableEq α] (s t : Finset α) : s ∩ {a ∈ t | p a} = {a ∈ s ∩ t | p a}",
    "map_uniformOn_apply_singleton": "theorem map_uniformOn_apply_singleton {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β] [DecidableEq β] (S : Finset α) (g : α → β) (b : β) : ((uniformOn (↑S : Set α)).map g : Set β → ℝ≥0∞) {b} = (uniformOn (↑S : Set α) : Set α → ℝ≥0∞) (↑({a ∈ S | g a = b}) : Set α)",
    "map_apply_preimage": "theorem map_apply_preimage {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β] (P : Measure α) (g : α → β) (b : β) : (P.map g) {b} = P (g ⁻¹' {b})",
    "uniformOn_inter_finset": "theorem uniformOn_inter_finset {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] (S : Finset α) (T : Set α) : (uniformOn (↑S : Set α) : Set α → ℝ≥0∞) ((↑S : Set α) ∩ T) = (uniformOn (↑S : Set α) : Set α → ℝ≥0∞) T",
    "Finset.coe_filter": "theorem Finset.coe_filter {α : Type u_1} (p : α → Prop) [DecidablePred p] (s : Finset α) : (↑({a ∈ s | p a}) : Set α) = {x | x ∈ s ∧ p x}",
    "Set.preimage_singleton": "theorem Set.preimage_singleton {α : Type u_1} {β : Type u_2} (f : α → β) (y : β) : f ⁻¹' {y} = {x | f x = y}",
    "Set.inter_ofPred_eq_sep": "theorem Set.inter_ofPred_eq_sep {α : Type u} (s : Set α) (p : α → Prop) : s ∩ {a | p a} = {a | a ∈ s ∧ p a}",
    "inter_filter_self": "theorem inter_filter_self {α : Type} [DecidableEq α] (S : Finset α) (p : α → Prop) [DecidablePred p] : S ∩ {a ∈ S | p a} = {a ∈ S | p a}",
    "uniformOn_bind_dirac_apply": "theorem uniformOn_bind_dirac_apply {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [DecidableEq α] [MeasurableSpace β] [MeasurableSingletonClass β] [DecidableEq β] (S : Finset α) (g : α → β) (b : β) : (do_draw let a ← uniformOn (↑S : Set α); dirac (g a) : Set β → ℝ≥0∞) {b} = (↑(#({a ∈ S | g a = b})) : ℝ≥0∞) / (↑(#S) : ℝ≥0∞)",
    "Finset.inter_singleton_of_mem": "theorem Finset.inter_singleton_of_mem {α : Type u_1} [DecidableEq α] {a : α} {s : Finset α} (h : a ∈ s) : s ∩ {a} = {a}",
    "Finset.card_sdiff_of_subset": "theorem Finset.card_sdiff_of_subset {α : Type u_1} {s t : Finset α} [DecidableEq α] (h : s ⊆ t) : #(t \\ s) = #t - #s",
    "List.nodup_cons": "theorem List.nodup_cons {α : Type u_1} {a : α} {l : List α} : (a :: l).Nodup ↔ a ∉ l ∧ l.Nodup",
    "Nat.descFactorial_succ": "theorem Nat.descFactorial_succ (n k : ℕ) : [n]_(k + 1) = (n - k) * [n]_k",
    "Nat.descFactorial_eq_factorial_mul_choose": "theorem Nat.descFactorial_eq_factorial_mul_choose (n k : ℕ) : [n]_k = k.factorial * n.choose k",
    "Nat.factorial_ne_zero": "theorem Nat.factorial_ne_zero (n : ℕ) : n.factorial ≠ 0",
    "Finset.card_empty": "theorem Finset.card_empty {α : Type u_1} : #∅ = 0",
    "nodupLists_zero": "theorem nodupLists_zero {α : Type} [DecidableEq α] (S : Finset α) : nodupLists S 0 = {[]}",
    "disjoint_image_cons": "theorem disjoint_image_cons {α : Type} [DecidableEq α] {s t : Finset (List α)} {a b : α} (hab : a ≠ b) : Disjoint ((fun x => a :: x) '' s) ((fun x => b :: x) '' t)",
    "disjoint_filter_eq": "theorem disjoint_filter_eq {β γ : Type} [DecidableEq γ] {s t : Finset β} {g : β → γ} {c c' : γ} (h : c ≠ c') : Disjoint ({x ∈ s | g x = c}) ({x ∈ t | g x = c'})",
    "card_nodupLists_succ": "theorem card_nodupLists_succ {α : Type} [DecidableEq α] (S : Finset α) (n : ℕ) : #(nodupLists S (n + 1)) = ∑ a ∈ S, #(nodupLists (S.erase a) n)",
    "length_of_mem_nodupLists": "theorem length_of_mem_nodupLists {α : Type} [DecidableEq α] {S : Finset α} {n : ℕ} {l : List α} (h : l ∈ nodupLists S n) : l.length = n",
    "mem_of_mem_nodupLists": "theorem mem_of_mem_nodupLists {α : Type} [DecidableEq α] {S : Finset α} {n : ℕ} {l : List α} (h : l ∈ nodupLists S n) {x : α} (hx : x ∈ l) : x ∈ S",
    "nodup_of_mem_nodupLists": "theorem nodup_of_mem_nodupLists {α : Type} [DecidableEq α] {S : Finset α} {n : ℕ} {l : List α} (h : l ∈ nodupLists S n) : l.Nodup",
    "List.mem_cons": "theorem List.mem_cons {α✝ : Type u_1} {b : α✝} {l : List α✝} {a : α✝} : a ∈ b :: l ↔ a = b ∨ a ∈ l",
    "Finset.mem_of_mem_erase": "theorem Finset.mem_of_mem_erase {α : Type u_1} [DecidableEq α] {s : Finset α} {a b : α} : b ∈ s.erase a → b ∈ s",
    "Finset.notMem_erase": "theorem Finset.notMem_erase {α : Type u_1} [DecidableEq α] (a : α) (s : Finset α) : a ∉ s.erase a",
    "Finset.mem_biUnion": "theorem Finset.mem_biUnion {α : Type u_1} {β : Type u_2} {s : Finset α} {t : α → Finset β} [DecidableEq β] {b : β} : b ∈ s.biUnion t ↔ ∃ a ∈ s, b ∈ t a",
    "Finset.mem_singleton": "theorem Finset.mem_singleton {α : Type u_1} {a b : α} : b ∈ {a} ↔ b = a",
    "List.nodup_nil": "theorem List.nodup_nil {α : Type u_1} : [].Nodup",
    "Nat.add_right_cancel_iff": "theorem Nat.add_right_cancel_iff {m k n : ℕ} : m + n = k + n ↔ m = k",
    "urn_def": "theorem urn_def (t f : ℕ) : urn t f = univ",
    "nodupLists_succ": "theorem nodupLists_succ {α : Type} [DecidableEq α] (S : Finset α) (n : ℕ) : nodupLists S (n + 1) = ⋃ a ∈ S, (fun x => a :: x) '' nodupLists (S.erase a) n",
    "card_isLeft_mem_cons": "theorem card_isLeft_mem_cons {t f : ℕ} {x : Fin t ⊕ Fin f} {l : List (Fin t ⊕ Fin f)} (hx : x ∉ l) (b : Bool) : #({a ∈ urn t f | a.isLeft = b ∧ a ∈ x :: l}) = #({a ∈ urn t f | a.isLeft = b ∧ a ∈ l}) + if x.isLeft = b then 1 else 0",
    "map_isLeft_eq_cons": "theorem map_isLeft_eq_cons {t f : ℕ} (b : Bool) (c : List Bool) : {l ∈ nodupLists (urn t f) (b :: c).length | l.map isLeft = b :: c} = ⋃ l ∈ {l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}, (fun x => x :: l) '' {a ∈ urn t f | a.isLeft = b ∧ a ∉ l}",
    "filter_count_eq_biUnion": "theorem filter_count_eq_biUnion (t f n k : ℕ) : {l ∈ nodupLists (urn t f) n | (l.map isLeft).count true = k} = ⋃ c ∈ lists n k, {l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}",
    "mem_lists_iff": "theorem mem_lists_iff {n k : ℕ} {l : List Bool} : l ∈ lists n k ↔ l.length = n ∧ l.count true = k",
    "Finset.card_biUnion": "theorem Finset.card_biUnion {ι : Type u_1} {M : Type u_4} {s : Finset ι} [DecidableEq M] {t : ι → Finset M} (h : (↑s : Set ι).PairwiseDisjoint t) : #(s.biUnion t) = ∑ u ∈ s, #(t u)",
    "Finset.disjoint_left": "theorem Finset.disjoint_left {α : Type u_2} {s t : Finset α} : Disjoint s t ↔ ∀ ⦃a : α⦄, a ∈ s → a ∉ t",
    "Finset.mem_image": "theorem Finset.mem_image {α : Type u_1} {β : Type u_2} [DecidableEq β] {f : α → β} {s : Finset α} {b : β} : b ∈ f '' s ↔ ∃ a ∈ s, f a = b",
    "List.cons.injEq": "theorem List.cons.injEq {α : Type u} (head : α) (tail : List α) (head✝ : α) (tail✝ : List α) : (head :: tail = head✝ :: tail✝) = (head = head✝ ∧ tail = tail✝)",
    "Finset.card_image_of_injective": "theorem Finset.card_image_of_injective {α : Type u_1} {β : Type u_2} {f : α → β} [DecidableEq β] (s : Finset α) (H : Function.Injective f) : #(f '' s) = #s",
    "List.cons_injective": "theorem List.cons_injective {α : Type u} {a : α} : Function.Injective (List.cons a)",
    "Finset.filter_singleton": "theorem Finset.filter_singleton {α : Type u_1} (p : α → Prop) [DecidablePred p] (a : α) : {x ∈ {a} | p x} = if p a then {a} else ∅",
    "List.map_nil": "theorem List.map_nil {α : Type u} {β : Type v} {f : α → β} : ([]).map f = []",
    "ite_eq_left": "theorem ite_eq_left {c : Prop} {h : Decidable c} (hc : c) {α : Sort u} {t e : α} : (if c then t else e) = t",
    "List.not_mem_nil": "theorem List.not_mem_nil {α : Type u_1} {a : α} : a ∉ []",
    "and_false": "theorem and_false (p : Prop) : (p ∧ False) = False",
    "Finset.filter_false": "theorem Finset.filter_false {α : Type u_1} {h : DecidablePred fun x => False} (s : Finset α) : {x ∈ s | False} = ∅",
    "Finset.card_eq_zero": "theorem Finset.card_eq_zero {α : Type u_1} {s : Finset α} : #s = 0 ↔ s = ∅",
    "Finset.filter_eq_empty_iff": "theorem Finset.filter_eq_empty_iff {α : Type u_1} {p : α → Prop} [DecidablePred p] {s : Finset α} : {a ∈ s | p a} = ∅ ↔ ∀ ⦃x : α⦄, x ∈ s → ¬p x",
    "List.map_cons": "theorem List.map_cons {α : Type u} {β : Type v} {f : α → β} {a : α} {l : List α} : (a :: l).map f = f a :: l.map f",
    "List.count_cons": "theorem List.count_cons {α : Type u_1} [BEq α] {a b : α} {l : List α} : (b :: l).count a = l.count a + if (b == a) = true then 1 else 0",
    "beq_iff_eq": "theorem beq_iff_eq {α : Type u_1} [BEq α] [LawfulBEq α] {a b : α} : (a == b) = true ↔ a = b",
    "Finset.filter_filter": "theorem Finset.filter_filter {α : Type u_1} (p q : α → Prop) [DecidablePred p] [DecidablePred q] (s : Finset α) : {a ∈ {a ∈ s | p a} | q a} = {a ∈ s | p a ∧ q a}",
    "Finset.filter_not": "theorem Finset.filter_not {α : Type u_1} (p : α → Prop) [DecidablePred p] [DecidableEq α] (s : Finset α) : {a ∈ s | ¬p a} = s \\ {a ∈ s | p a}",
    "Finset.filter_subset": "theorem Finset.filter_subset {α : Type u_1} (p : α → Prop) [DecidablePred p] (s : Finset α) : {a ∈ s | p a} ⊆ s",
    "card_urn": "theorem card_urn (t f : ℕ) : #(urn t f) = t + f",
    "mem_urn": "theorem mem_urn {t f : ℕ} (a : Fin t ⊕ Fin f) : a ∈ urn t f",
    "hypergeometric_def": "theorem hypergeometric_def (t f n : ℕ) : hypergeometric t f n = do_draw let l ← uniformOn (↑(nodupLists (urn t f) n) : Set (List (Fin t ⊕ Fin f))); dirac ((l.map isLeft).count true)",
    "card_count_eq_sum_card_map_isLeft_eq": "theorem card_count_eq_sum_card_map_isLeft_eq (t f n k : ℕ) : #({l ∈ nodupLists (urn t f) n | (l.map isLeft).count true = k}) = ∑ c ∈ lists n k, #({l ∈ nodupLists (urn t f) c.length | l.map isLeft = c})",
    "sum_lists_nat": "theorem sum_lists_nat {n k : ℕ} {g : List Bool → ℕ} {x : ℕ} (h : ∀ (l : List Bool), l.length = n → l.count true = k → g l = x) : ∑ l ∈ lists n k, g l = #(lists n k) * x",
    "card_nodupLists": "theorem card_nodupLists {α : Type} [DecidableEq α] (S : Finset α) (n : ℕ) : #(nodupLists S n) = [#S]_n",
    "hypergeometric_apply": "theorem hypergeometric_apply (t f n k : ℕ) : (hypergeometric t f n) {k} = (↑(#({l ∈ nodupLists (urn t f) n | (l.map isLeft).count true = k})) : ℝ≥0∞) / (↑[t + f]_n : ℝ≥0∞)",
    "card_count_eq_choose_mul": "theorem card_count_eq_choose_mul (t f k m : ℕ) : #({l ∈ nodupLists (urn t f) (k + m) | (l.map isLeft).count true = k}) = (k + m).choose k * ([t]_k * [f]_m)",
    "descFactorial_succ_eq_mul": "theorem descFactorial_succ_eq_mul (n k : ℕ) : [n]_(k + 1) = n * [n - 1]_k",
    "Finset.card_erase_of_mem": "theorem Finset.card_erase_of_mem {α : Type u_1} {s : Finset α} {a : α} [DecidableEq α] : a ∈ s → #(s.erase a) = #s - 1",
    "Finset.mem_coe": "theorem Finset.mem_coe {α : Type u_1} {a : α} {s : Finset α} : a ∈ (↑s : Set α) ↔ a ∈ s",
    "Finset.mem_filter": "theorem Finset.mem_filter {α : Type u_1} {p : α → Prop} [DecidablePred p] {s : Finset α} {a : α} : a ∈ {a ∈ s | p a} ↔ a ∈ s ∧ p a",
    "card_isLeft_notMem": "theorem card_isLeft_notMem {t f : ℕ} (l : List (Fin t ⊕ Fin f)) (b : Bool) : #({a ∈ urn t f | a.isLeft = b ∧ a ∉ l}) = #({a ∈ urn t f | a.isLeft = b}) - #({a ∈ urn t f | a.isLeft = b ∧ a ∈ l})",
    "card_isLeft_mem": "theorem card_isLeft_mem {t f : ℕ} {l : List (Fin t ⊕ Fin f)} (hn : l.Nodup) (b : Bool) : #({a ∈ urn t f | a.isLeft = b ∧ a ∈ l}) = (l.map isLeft).count b",
    "card_map_isLeft_eq_cons_eq_sum": "theorem card_map_isLeft_eq_cons_eq_sum {t f : ℕ} (b : Bool) (c : List Bool) : #({l ∈ nodupLists (urn t f) (b :: c).length | l.map isLeft = b :: c}) = ∑ l ∈ nodupLists (urn t f) c.length with l.map isLeft = c, #({a ∈ urn t f | a.isLeft = b ∧ a ∉ l})",
    "Finset.sum_const_nat": "theorem Finset.sum_const_nat {ι : Type u_1} {s : Finset ι} {m : ℕ} {f : ι → ℕ} (h₁ : ∀ x ∈ s, f x = m) : ∑ x ∈ s, f x = #s * m",
    "Finset.sum_congr": "theorem Finset.sum_congr {ι : Type u_1} {M : Type u_4} {s₁ s₂ : Finset ι} [AddCommMonoid M] {f g : ι → M} (h : s₁ = s₂) : (∀ x ∈ s₂, f x = g x) → s₁.sum f = s₂.sum g",
    "map_isLeft_eq_nil": "theorem map_isLeft_eq_nil (t f : ℕ) : {l ∈ nodupLists (urn t f) 0 | l.map isLeft = []} = {[]}",
    "card_isLeft_true": "theorem card_isLeft_true (t f : ℕ) : #({a ∈ urn t f | a.isLeft = true}) = t",
    "card_isLeft_false": "theorem card_isLeft_false (t f : ℕ) : #({a ∈ urn t f | a.isLeft = false}) = f",
    "Nat.choose_mul_factorial_mul_factorial": "theorem Nat.choose_mul_factorial_mul_factorial {n k : ℕ} : k ≤ n → n.choose k * k.factorial * (n - k).factorial = n.factorial",
    "Nat.le_add_right": "theorem Nat.le_add_right (n k : ℕ) : n ≤ n + k",
    "ENNReal.mul_div_mul_left": "theorem ENNReal.mul_div_mul_left {c : ℝ≥0∞} (a b : ℝ≥0∞) (hc : c ≠ 0) (hc' : c ≠ ∞) : c * a / (c * b) = a / b",
    "card_isLeft_notMem_eq_sub_count": "theorem card_isLeft_notMem_eq_sub_count {t f : ℕ} {c : List Bool} {l : List (Fin t ⊕ Fin f)} (hl : l ∈ {l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}) (b : Bool) : #({a ∈ urn t f | a.isLeft = b ∧ a ∉ l}) = #({a ∈ urn t f | a.isLeft = b}) - c.count b",
    "card_map_isLeft_eq_cons": "theorem card_map_isLeft_eq_cons {t f : ℕ} (b : Bool) (c : List Bool) : #({l ∈ nodupLists (urn t f) (b :: c).length | l.map isLeft = b :: c}) = (#({a ∈ urn t f | a.isLeft = b}) - c.count b) * #({l ∈ nodupLists (urn t f) c.length | l.map isLeft = c})",
    "card_map_isLeft_eq": "theorem card_map_isLeft_eq (t f : ℕ) (c : List Bool) : #({l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}) = [t]_(c.count true) * [f]_(c.count false)",
    "hypergeometric_apply_eq_descFactorial": "theorem hypergeometric_apply_eq_descFactorial (t f k m : ℕ) : (hypergeometric t f (k + m) : Set ℕ → ℝ≥0∞) {k} = (↑((k + m).choose k * ([t]_k * [f]_m)) : ℝ≥0∞) / (↑[t + f]_(k + m) : ℝ≥0∞)",
    "add_choose_mul_factorials": "theorem add_choose_mul_factorials (k m a b : ℕ) : (k + m).choose k * (k.factorial * a * (m.factorial * b)) = (k + m).factorial * (a * b)",
    "cast_mul_div_cast_mul": "theorem cast_mul_div_cast_mul {a : ℕ} (ha : a ≠ 0) (b c : ℕ) : (↑(a * b) : ℝ≥0∞) / (↑(a * c) : ℝ≥0∞) = (↑b : ℝ≥0∞) / (↑c : ℝ≥0∞)",
    "Nat.descFactorial_zero": "theorem Nat.descFactorial_zero (n : ℕ) : [n]_0 = 1",
    "Nat.zero_descFactorial_succ": "theorem Nat.zero_descFactorial_succ (k : ℕ) : [0]_(k + 1) = 0",
    "Nat.succ_descFactorial_succ": "theorem Nat.succ_descFactorial_succ (n k : ℕ) : [n + 1]_(k + 1) = (n + 1) * [n]_k",
    "count_add": "theorem count_add (l : List Bool) : l.count true + l.count false = l.length",
    "count_false_eq": "theorem count_false_eq (l : List Bool) : l.count false = l.length - l.count true",
    "card_lists_zero_zero": "theorem card_lists_zero_zero : #(lists 0 0) = 1",
    "card_lists_zero_succ": "theorem card_lists_zero_succ (k : ℕ) : #(lists 0 (k + 1)) = 0",
    "card_lists_succ_zero": "theorem card_lists_succ_zero (n : ℕ) : #(lists (n + 1) 0) = #(lists n 0)",
    "card_lists_succ_succ": "theorem card_lists_succ_succ (n k : ℕ) : #(lists (n + 1) (k + 1)) = #(lists n k) + #(lists n (k + 1))",
    "card_lists": "theorem card_lists (n k : ℕ) : #(lists n k) = n.choose k",
    "mass_of_count": "theorem mass_of_count (p : I) (k m : ℕ) (l : List Bool) (h1 : l.length = k + m) (h2 : l.count true = k) : (iidSequence (k + m) (Ber p) : Set (List Bool) → ℝ≥0∞) {l} = (↑p : ℝ≥0∞) ^ k * (↑(σ p) : ℝ≥0∞) ^ m",
    "iidSequence_map_count_apply": "theorem iidSequence_map_count_apply (p : I) (n k : ℕ) : ((iidSequence n (Ber p)).map fun l => l.count true : Set ℕ → ℝ≥0∞) {k} = ∑ l ∈ lists n k, (iidSequence n (Ber p) : Set (List Bool) → ℝ≥0∞) {l}",
    "sum_lists_zero_zero": "theorem sum_lists_zero_zero f : ∑ l ∈ lists 0 0, f l = f []",
    "sum_lists_zero_succ": "theorem sum_lists_zero_succ f (k : ℕ) : ∑ l ∈ lists 0 (k + 1), f l = 0",
    "sum_lists_succ_zero": "theorem sum_lists_succ_zero f (n : ℕ) : ∑ l ∈ lists (n + 1) 0, f l = ∑ l ∈ lists n 0, f (false :: l)",
    "sum_lists_succ_succ": "theorem sum_lists_succ_succ f (n k : ℕ) : ∑ l ∈ lists (n + 1) (k + 1), f l = ∑ l ∈ lists n k, f (true :: l) + ∑ l ∈ lists n (k + 1), f (false :: l)",
    "Finset.mul_sum": "theorem Finset.mul_sum {ι : Type u_1} {R : Type u_4} [NonUnitalNonAssocSemiring R] (s : Finset ι) (f : ι → R) (a : R) : a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i",
    "sum_lists": "theorem sum_lists {n k : ℕ} {f : List Bool → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ (l : List Bool), l.length = n → l.count true = k → f l = c) : ∑ l ∈ lists n k, f l = (↑(#(lists n k)) : ℝ≥0∞) * c",
    "Nat.choose_zero_succ": "theorem Nat.choose_zero_succ (k : ℕ) : Nat.choose 0 k.succ = 0",
    "Nat.add_sub_cancel_left": "theorem Nat.add_sub_cancel_left (n m : ℕ) : n + m - n = m",
    "Bool.and_not_self": "theorem Bool.and_not_self (x : Bool) : (x && !x) = false",
    "Bool.or_not_self": "theorem Bool.or_not_self (x : Bool) : (x || !x) = true",
    "binomial_add": "theorem binomial_add (p : I) (n m : ℕ) : (do_draw let X ← binomial p n; let Y ← binomial p m; dirac (X + Y)) = binomial p (n + m)",
    "symm_twice": "theorem symm_twice (p : I) : σ (σ p) = p",
    "mul_assoc": "theorem mul_assoc {G : Type u_1} [Semigroup G] (a b c : G) : a * b * c = a * (b * c)",
    "one_sub_symm": "theorem one_sub_symm (p : I) : 1 - (↑(σ p) : ℝ≥0∞) = (↑p : ℝ≥0∞)",
    "mass_symm": "theorem mass_symm (p : I) : (↑(σ p) : ℝ≥0∞) = 1 - (↑p : ℝ≥0∞)",
    "ENNReal.add_sub_cancel_right": "theorem ENNReal.add_sub_cancel_right {a b : ℝ≥0∞} (hb : b ≠ ∞) : a + b - b = a",
    "ENNReal.mul_div_cancel_right": "theorem ENNReal.mul_div_cancel_right {a b : ℝ≥0∞} (hb₀ : b ≠ 0) (hb : b ≠ ∞) : a * b / b = a",
    "mass_ne_zero": "theorem mass_ne_zero {p : I} (h : p ≠ 0) : (↑p : ℝ≥0∞) ≠ 0",
    "mass_finite": "theorem mass_finite (p : I) : (↑p : ℝ≥0∞) ≠ ∞",
    "mass_mul_div": "theorem mass_mul_div (p : I) (h : p ≠ 0) (a : ℝ≥0∞) : (↑p : ℝ≥0∞) * a / (↑p : ℝ≥0∞) = a",
    "mass_pow": "theorem mass_pow (p : I) (n : ℕ) : (↑(p ^ n) : ℝ≥0∞) = (↑p : ℝ≥0∞) ^ n",
    "mass_I_le_one": "theorem mass_I_le_one (p : I) : (↑p : ℝ≥0∞) ≤ 1",
    "mass_le_mass": "theorem mass_le_mass {p q : I} (h : p ≤ q) : (↑p : ℝ≥0∞) ≤ (↑q : ℝ≥0∞)",
    "le_one_I": "theorem le_one_I (p : I) : p ≤ 1",
    "add_tsub_cancel_of_le": "theorem add_tsub_cancel_of_le {α : Type u_1} [AddCommSemigroup α] [PartialOrder α] [ExistsAddOfLE α] [AddLeftMono α] [Sub α] [OrderedSub α] {a b : α} (h : a ≤ b) : a + (b - a) = b",
    "ENNReal.sub_sub_cancel": "theorem ENNReal.sub_sub_cancel {a b : ℝ≥0∞} (h : a ≠ ∞) (h2 : b ≤ a) : a - (a - b) = b",
    "Ber_stays": "theorem Ber_stays (p q r : I) (h : (↑(σ p) : ℝ≥0∞) * (↑r : ℝ≥0∞) = (↑p : ℝ≥0∞) * (↑(σ q) : ℝ≥0∞)) : (do_draw let x ← Ber p; bif x then Ber q else Ber r) = Ber p",
    "Nat.add_sub_cancel": "theorem Nat.add_sub_cancel (n m : ℕ) : n + m - m = n",
    "binomial_formula": "theorem binomial_formula (p : I) (k m : ℕ) : (binomial p (k + m) : Set ℕ → ℝ≥0∞) {k} = (↑p : ℝ≥0∞) ^ k * (↑(σ p) : ℝ≥0∞) ^ m * (↑((k + m).choose k) : ℝ≥0∞)",
    "Nat.choose_succ_succ'": "theorem Nat.choose_succ_succ' (n k : ℕ) : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1)",
    "disjoint_image_cons'": "theorem disjoint_image_cons' {α : Type} [DecidableEq α] {s t : Finset α} {l l' : List α} (hll : l ≠ l') : Disjoint ((fun x => x :: l) '' s) ((fun x => x :: l') '' t)"
    }
  // LEAN_SIGS end
  // (no inherited keys: LEAN_SIGS['constructor'] was Object's function, shown at the tactic constructor)
  Object.setPrototypeOf(LEAN_SIGS, null)
  // (a theorem as it is written in a proof, the same way for every one, from a review of 2026-12-11:
  // "mass_le_one P b takes P explicitly, mass_ne_top has P and b implicit; one sees it only in the error"):
  // its name and its explicit arguments in front, `binomial_succ p n : binomial p (n + 1) = …`, the hypotheses
  // as `(h : …)`; the implicit ones ({…}) and the instances ([…]) left out, Lean finds them. The arguments
  // from Lean's own signature (LEAN_SIGS); only where their names are those of the shown statement.)
  // (an argument `f : α → β` or `κ : α → Measure β` is data, not a hypothesis: map_apply f P b; review 2026-12-19)
  const explicitArgs = name => {
    const full = LEAN_SIGS[name]
    if (!full) return null
    const s = full.replace(/^theorem\s+\S+\s*/, ''), out = []
    let i = 0
    while (i < s.length) {
      if (s[i] === ' ') { i++; continue }
      const close = { '(': ')', '{': '}', '[': ']', '⦃': '⦄' }[s[i]]
      if (!close) break
      let d = 0, j = i
      for (; j < s.length; j++) { if ('({[⦃'.includes(s[j])) d++; if (')}]⦄'.includes(s[j])) d--; if (d === 0) break }
      const b = s.slice(i + 1, j), open = s[i]; i = j + 1
      if (open !== '(') continue
      const k = b.indexOf(' : '), type = b.slice(k + 3)
      for (const n of b.slice(0, k).split(' ')) out.push({ name: n, type, prop: /[=≠≤<↔∧∨¬∈∉⊆∀∃]|IsProbabilityMeasure|\.Nodup\b/.test(type) })
    }
    return out
  }
  // (the statement of an item without a name and arguments in front: `(h : a ≤ 1) : a ≠ ∞` stays so)
  const topColon = t => { let d = 0; for (let i = 0; i < t.length; i++) { const c = t[i]; if ('({[⦃'.includes(c)) d++; else if (')}]⦄'.includes(c)) d--; else if (d === 0 && t.startsWith(' : ', i)) return i } return -1 }
  const shownSig = it => {
    if (!it || it.kind === 'tactic' || !it.sig) return it?.sig ?? it?.name ?? ''
    let sig = it.sig, hyps = ''
    if (sig.startsWith(it.name + ' ') || sig.startsWith(it.name + ' :')) {
      const k = topColon(sig)
      if (k < 0) return sig
      // (the hypotheses written in front, `(h : a ≤ 1)`, stay; names and instances go)
      hyps = (sig.slice(it.name.length, k).match(/\((?:[^()]|\([^()]*\))*\)/g) ?? []).filter(b => / : /.test(b)).join(' ')
      sig = sig.slice(k + 3)
    } else if (sig.startsWith('(')) {
      const k = topColon(sig)
      if (k > 0) { hyps = sig.slice(0, k); sig = sig.slice(k + 3) }
    }
    const args = explicitArgs(it.name)
    const word = n => new RegExp(`(?<![\\w'.₀-₉])${n.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}(?![\\w'₀-₉])`)
    const data = (args ?? []).filter(a => !a.prop).map(a => a.name)
    // (an argument named otherwise in the shown statement, Mathlib's `b` where the game says `x`: none shown)
    const ok = data.every(n => word(n).test(sig + ' ' + hyps))
    return [it.name, ...(ok ? data : []), hyps].filter(Boolean).join(' ') + ' : ' + sig
  }
  // the tactics kept in every world, once earned (the others only in the worlds that use them)
  const TACTICS_KEPT = new Set(['rfl', 'exact', 'apply', 'rw', 'cases', 'ring'])
  const INVENTORY = [
    { name: 'rw', kind: 'tactic', insert: 'rw []', sig: 'rw [h]   rw [← h]   rw [h₁, h₂]',
      en: 'Rewrites the goal with the equation h: its left side becomes its right side (with ←, the other way round). Closes the goal when it then reads a = a. It does not rewrite under bound names (fun x => …, a do_draw block).',
      de: 'Schreibt das Ziel mit der Gleichung h um: Ihre linke Seite wird zu ihrer rechten (mit ← umgekehrt). Schließt das Ziel, wenn es danach a = a lautet. Es schreibt nicht unter gebundenen Namen um (fun x => …, ein do_draw-Block).' },
    { name: 'apply', kind: 'tactic', insert: 'apply ', sig: 'apply h',
      en: 'If h : P → Q and ⊢ Q, then apply h leaves you with ⊢ P. The end of h, Q, has to match your goal exactly; the assumptions of h, here P, then appear as new goals. For example ne_top_of_le_ne_top : b ≠ ∞ → a ≤ b → a ≠ ∞: with ⊢ a ≠ ∞, apply ne_top_of_le_ne_top leaves you with ⊢ b ≠ ∞ and ⊢ a ≤ b.',
      de: 'Ist h : P → Q und ⊢ Q, dann lässt dir apply h das Ziel ⊢ P. Das Ende von h, Q, muss genau zu deinem Ziel passen; die Annahmen von h, hier P, erscheinen dann als neue Ziele. Zum Beispiel ne_top_of_le_ne_top : b ≠ ∞ → a ≤ b → a ≠ ∞: Bei ⊢ a ≠ ∞ lässt dir apply ne_top_of_le_ne_top die Ziele ⊢ b ≠ ∞ und ⊢ a ≤ b.' },
    { name: 'rfl', kind: 'tactic', insert: 'rfl', sig: 'rfl',
      en: 'Closes a goal a = b whose two sides become the same after reducing: Lean unfolds definitions before comparing both sides.',
      de: 'Schließt ein Ziel a = b, dessen beide Seiten nach dem Reduzieren gleich werden: Lean löst Definitionen auf, bevor es beide Seiten vergleicht.' },
    { name: 'cases', kind: 'tactic', insert: 'cases x', sig: 'cases x',
     
     
      en: 'Splits into the cases of x: for x : Bool, the goals for false and for true, one after the other.',
      de: 'Teilt in die Fälle von x: für x : Bool die Ziele für false und für true, eines nach dem anderen.' },
    { name: 'decide', kind: 'tactic', insert: 'decide', sig: 'decide',
      en: 'Decides a statement about Bool by computing it: (!true) = false, ∀ b, (!(!b)) = b. The statement must not have free variables.',
      de: 'Entscheidet eine Aussage über Bool, indem es sie ausrechnet: (!true) = false, ∀ b, (!(!b)) = b. Die Aussage darf keine freien Variablen haben.' },
    { name: 'revert', kind: 'tactic', insert: 'revert ', sig: 'revert x y',
      en: 'Takes variables back into the statement: from x : Bool and ⊢ P x it makes ⊢ ∀ x, P x.',
      de: 'Nimmt Variablen zurück in die Aussage: Aus x : Bool und ⊢ P x macht es ⊢ ∀ x, P x.' },
    { name: 'simp', kind: 'tactic', insert: 'simp', sig: 'simp   simp [h₁, h₂, …]   simp at h',
      en: 'The simplifier: rewrites with the rules marked simp, again and again, until none applies, and computes bif true then a else b and the like. simp [h] adds your rule h; simp at h simplifies the assumption h instead of the goal.',
      de: 'Der Simplifier: schreibt mit den Regeln mit der Marke simp um, immer wieder, bis keine mehr passt, und rechnet bif true then a else b und Ähnliches aus. simp [h] nimmt deine Regel h dazu; simp at h vereinfacht die Annahme h statt des Ziels.' },
    { name: 'simp_rw', kind: 'tactic', insert: 'simp_rw []', sig: 'simp_rw [h₁, h₂, …]',
      en: 'Like rw, but also under bound names (the x in fun x => …, ∑ x, …, let x ← P): rewrites with each rule in turn, as often as it can. For when the order of the rules matters.',
      de: 'Wie rw, aber auch unter gebundenen Namen (das x in fun x => …, ∑ x, …, let x ← P): schreibt mit jeder Regel der Reihe nach um, so oft es geht. Für den Fall, dass die Reihenfolge der Regeln zählt.' },
    { name: '<;>', kind: 'tactic', insert: ' <;> ', sig: 't₁ <;> t₂',
      en: 'Runs t₂ on every goal that t₁ leaves: cases x <;> cases y <;> rfl.',
      de: 'Führt t₂ auf jedem Ziel aus, das t₁ übrig lässt: cases x <;> cases y <;> rfl.' },
    { name: 'ext', kind: 'tactic', insert: 'ext x', sig: 'ext x',
      en: 'For a goal P = Q between distributions: it suffices that they have the same mass P x = Q x at every point x. Likewise for g = h between functions: g x = h x for every x.',
      de: 'Für ein Ziel P = Q zwischen Verteilungen: Es genügt, dass sie an jedem Punkt x dieselbe Masse P x = Q x haben. Ebenso für g = h zwischen Funktionen: g x = h x für jedes x.' },
    { name: 'exact', kind: 'tactic', insert: 'exact ', sig: 'exact h',
      en: 'Closes the goal with h, when h says exactly what the goal says.',
      de: 'Schließt das Ziel mit h, wenn h genau das sagt, was das Ziel sagt.' },
    { name: "induction'", kind: 'tactic', insert: "induction' n with n ih", sig: "induction' n with n ih",
      en: 'Induction on the natural number n: first the goal for 0, then the goal for n + 1, with the hypothesis ih for n. On a list l: induction\' l with y l ih, first the goal for [], then for y :: l. With generalizing S: ih for every S, not only for this one (Binomial).',
      de: 'Induktion nach der natürlichen Zahl n: zuerst das Ziel für 0, dann das Ziel für n + 1, mit der Annahme ih für n. Über eine Liste l: induction\' l with y l ih, zuerst das Ziel für [], dann für y :: l. Mit generalizing S: ih für jedes S, nicht nur für dieses (Binomial).' },
    { name: 'prob_iff', kind: 'rule', sig: 'prob_iff P : IsProbabilityMeasure P ↔ ∑ a, P {a} = 1', en: 'What IsProbabilityMeasure P says, on a finite space (Bool, Fin n): the masses of P, summed over all points (∑), give one.', de: 'Was IsProbabilityMeasure P sagt, auf einem endlichen Raum (Bool, Fin n): Die Massen von P, über alle Punkte summiert (∑), ergeben eins.' },
    { name: 'prob_Ber', kind: 'lemma', sig: 'prob_Ber p : IsProbabilityMeasure (Ber p)', en: 'Proved by you in Bernoulli: Ber p is a distribution.', de: 'Von dir bewiesen in „Bernoulli“: Ber p ist eine Verteilung.' },
    { name: 'prob_bind', kind: 'lemma', sig: 'prob_bind P κ [IsProbabilityMeasure P] [IsProbabilityMeasure (κ true)] [IsProbabilityMeasure (κ false)] : IsProbabilityMeasure (do_draw let x ← P; κ x)', en: 'Proved by you in Bernoulli: two draws of distributions in a row give a distribution.', de: 'Von dir bewiesen in „Bernoulli“: Zwei Züge von Verteilungen nacheinander ergeben eine Verteilung.' },
    { name: 'mass_total', kind: 'lemma', measure: true, sig: 'mass_total P [IsProbabilityMeasure P] : P {true} + P {false} = 1', en: 'Proved by you in Discrete: a distribution on Bool has total mass one.', de: 'Von dir bewiesen in „Diskret“: Eine Verteilung auf Bool hat die Gesamtmasse eins.' },
    { name: 'le_self_add', kind: 'rule', sig: 'le_self_add : a ≤ a + c', en: 'A sum of masses is at least its first summand.', de: 'Eine Summe von Massen ist mindestens ihr erster Summand.' },
    { name: 'mass_le_one', kind: 'lemma', measure: true, sig: 'mass_le_one P [IsProbabilityMeasure P] b : P {b} ≤ 1', en: 'Proved by you in Discrete: a mass of a distribution is at most one.', de: 'Von dir bewiesen in „Diskret“: Eine Masse einer Verteilung ist höchstens eins.' },
    { name: 'ne_top_of_le_ne_top', kind: 'rule', sig: 'ne_top_of_le_ne_top : b ≠ ∞ → a ≤ b → a ≠ ∞', en: 'Below something finite is finite.', de: 'Unter etwas Endlichem ist endlich.' },
    { name: 'ENNReal.one_ne_top', kind: 'rule', sig: 'ENNReal.one_ne_top : 1 ≠ ∞', en: 'One is finite.', de: 'Eins ist endlich.' },
    { name: 'mass_ne_top', kind: 'lemma', sig: 'mass_ne_top [IsProbabilityMeasure P] : P {b} ≠ ∞', en: 'Proved by you in Discrete: a mass of a distribution is finite (masses are numbers in [0, ∞], and ⊤ is ∞).', de: 'Von dir bewiesen in „Diskret“: Eine Masse einer Verteilung ist endlich (Massen sind Zahlen in [0, ∞], und ⊤ ist ∞).' },
    { name: 'tsub_zero', kind: 'rule', sig: 'a - 0 = a', en: 'Taking 0 away changes nothing.', de: '0 abziehen ändert nichts.' },
    { name: 'tsub_self', kind: 'rule', sig: 'tsub_self a : a - a = 0', en: 'Taking a away from itself leaves 0, for every a in [0, ∞], also ∞.', de: 'a von sich selbst abgezogen lässt 0, für jedes a in [0, ∞], auch ∞.' },
    { name: 'add_top', kind: 'rule', sig: 'a + ∞ = ∞', en: '∞ swallows, also from the right.', de: '∞ verschluckt, auch von rechts.' },
    { name: 'top_add', kind: 'rule', sig: '∞ + a = ∞', en: '∞ swallows what is added to it.', de: '∞ verschluckt, was dazukommt.' },
    { name: 'ENNReal.add_sub_cancel_left', kind: 'rule', sig: 'ENNReal.add_sub_cancel_left (h : a ≠ ∞) : a + b - a = b', en: 'Adding a and taking it away again: for a finite a.', de: 'a dazu und wieder weg: für ein endliches a.' },
    { name: 'bind_apply', kind: 'rule', sig: '(do_draw let a ← P; κ a) {b} = ∑ a, P {a} * κ a {b}', en: 'The definition of a bind: the mass at b is the sum over the first steps a of the mass of a times the mass of κ a at b.', de: 'Die Definition eines bind: Die Masse bei b ist die Summe über die ersten Schritte a von der Masse von a mal der Masse von κ a bei b.' },
    { name: 'bind_true', kind: 'lemma', sig: '(do_draw let x ← P; κ x) {true} = P {true} * κ true true + P {false} * κ false true', en: 'Proved by you in Discrete: the mass of a bind at true, the way through true (mass P {true}, then κ true {true}) and the way through false.', de: 'Von dir bewiesen in „Diskret“: die Masse eines bind bei true, der Weg über true (Masse P {true}, dann κ true {true}) und der Weg über false.' },
    { name: 'mul_one', kind: 'rule', sig: 'a * 1 = a', en: 'Times one.', de: 'Mal eins.' },
    { name: 'mul_zero', kind: 'rule', sig: 'a * 0 = 0', en: 'Times zero.', de: 'Mal null.' },
    { name: 'add_comm', kind: 'rule', sig: 'a + b = b + a', en: 'The order of a sum does not matter.', de: 'Die Reihenfolge einer Summe ist egal.' },
    { name: 'mass_not', kind: 'lemma', measure: true, point: true, sig: 'mass_not P [IsProbabilityMeasure P] b : P {b} = 1 - P {!b}', en: 'Proved by you in Discrete: what is not at b lies at !b.', de: 'Von dir bewiesen in „Diskret“: Was nicht bei b liegt, liegt bei !b.' },
    { name: 'bool_ext', kind: 'lemma', sig: 'bool_ext P Q [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : P {true} = Q {true}) : P = Q', en: 'Proved by you in Discrete: two distributions on Bool (total mass one, [IsProbabilityMeasure P]) are the same when they have the same mass at true. Not for any measure on Bool: there the mass at false is free.', de: 'Von dir bewiesen in „Diskret“: Zwei Verteilungen auf Bool (Gesamtmasse eins, [IsProbabilityMeasure P]) sind gleich, wenn sie bei true dieselbe Masse haben. Nicht für irgendein Maß auf Bool: Dort ist die Masse bei false frei.' },
    { name: 'Ber_true', kind: 'lemma', sig: 'Ber p {true} = (↑p : ℝ≥0∞)', en: 'Proved by you in Bernoulli: the mass of Ber p at true.', de: 'Von dir bewiesen in „Bernoulli“: die Masse von Ber p bei true.' },
    { name: 'Ber_def', kind: 'lemma', sig: 'Ber p = (↑p : ℝ≥0∞) • dirac true + (↑(σ p) : ℝ≥0∞) • dirac false', en: 'Proved by you in Bernoulli: Ber p is two point masses, p at true and σ p at false.', de: 'Von dir bewiesen in „Bernoulli“: Ber p ist zwei Punktmassen, p bei true und σ p bei false.' },
    { name: 'Ber_false', kind: 'lemma', sig: 'Ber p {false} = (↑(σ p) : ℝ≥0∞)', en: 'Proved by you in Bernoulli: the mass of Ber p at false.', de: 'Von dir bewiesen in „Bernoulli“: die Masse von Ber p bei false.' },
    { name: 'map_not_true', kind: 'lemma', sig: '(P.map not) {true} = P {false}', en: 'Proved by you in Discrete: not brings the mass at false to true.', de: 'Von dir bewiesen in „Diskret“: not bringt die Masse bei false nach true.' },
    { name: 'map_apply', kind: 'rule', sig: '(P.map f) {b} = ∑ a with f a = b, P {a}', en: 'The definition of a move: the mass at b is the sum of the masses of the points a with f a = b.', de: 'Die Definition eines Zuges: Die Masse bei b ist die Summe der Massen der Punkte a mit f a = b.' },
    { name: 'sum_with', kind: 'rule', sig: '(∑ a with f a = b, g a) = ∑ a, (bif f a == b then g a else 0)', en: 'A sum over the points with f a = b, as a sum over all points with a test.', de: 'Eine Summe über die Punkte mit f a = b, als Summe über alle Punkte mit einem Test.' },
    { name: 'map_bool', kind: 'lemma', sig: '(P.map f) {b} = (bif f true == b then P {true} else 0) + (bif f false == b then P {false} else 0)', en: 'Proved by you in Discrete: a move on Bool, written out.', de: 'Von dir bewiesen in „Diskret“: ein Zug auf Bool, ausgeschrieben.' },
    { name: 'Fintype.sum_bool', kind: 'rule', sig: '∑ a, g a = g true + g false', en: 'A sum over Bool: its two summands.', de: 'Eine Summe über Bool: ihre zwei Summanden.' },
    { name: 'Bool.true_beq', kind: 'lemma', sig: '(true == b) = b', en: 'Proved by you in Bool: testing true against b gives b itself.', de: 'Von dir bewiesen in „Bool“: Der Test von true gegen b gibt b selbst.' },
    { name: 'beq_false', kind: 'lemma', sig: '(c == false) = !c', en: 'Proved by you in Bool: testing for false gives !c.', de: 'Von dir bewiesen in „Bool“: Der Test auf false ergibt !c.' },
    { name: 'beq_true', kind: 'lemma', sig: '(c == true) = c', en: 'Proved by you in Bool: testing for true gives c itself.', de: 'Von dir bewiesen in „Bool“: Der Test auf true gibt c selbst.' },
    { name: 'Bool.not_true', kind: 'lemma', sig: '(!true) = false', en: 'Proved by you in Bool: not true is false.', de: 'Von dir bewiesen in „Bool“: Nicht true ist false.' },
    { name: 'Bool.not_false', kind: 'lemma', sig: '(!false) = true', en: 'Proved by you in Bool: not false is true.', de: 'Von dir bewiesen in „Bool“: Nicht false ist true.' },
    { name: 'Bool.cond_true', kind: 'lemma', sig: '(bif true then a else b) = a', en: 'Proved by you in Bool: bif with true is the first.', de: 'Von dir bewiesen in „Bool“: bif mit true ist das Erste.' },
    { name: 'Bool.true_and', kind: 'lemma', sig: '(true && x) = x', en: 'Proved by you in Bool: true and x is x.', de: 'Von dir bewiesen in „Bool“: true und x ist x.' },
    { name: 'Bool.false_and', kind: 'lemma', sig: '(false && x) = false', en: 'Proved by you in Bool: false and x is false.', de: 'Von dir bewiesen in „Bool“: false und x ist false.' },
    { name: 'Bool.true_or', kind: 'lemma', sig: '(true || x) = true', en: 'Proved by you in Bool: true or x is true.', de: 'Von dir bewiesen in „Bool“: true oder x ist true.' },
    { name: 'Bool.false_or', kind: 'lemma', sig: '(false || x) = x', en: 'Proved by you in Bool: false or x is x.', de: 'Von dir bewiesen in „Bool“: false oder x ist x.' },
    { name: 'Bool.not_and', kind: 'lemma', sig: '(!(x && y)) = (!x || !y)', en: 'Proved by you in Bool: De Morgan: not both is one of them not.', de: 'Von dir bewiesen in „Bool“: De Morgan: nicht beide heißt: eines von ihnen nicht.' },
    { name: 'Bool.cond_self', kind: 'lemma', sig: '(bif c then a else a) = a', en: 'Proved by you in Bool: twice the same, whatever the condition. Lean\'s name: self = the same term twice (here a), as in ite_self, and_self.', de: 'Von dir bewiesen in „Bool“: zweimal dasselbe, egal welche Bedingung. Name von Lean: self = zweimal derselbe Term (hier a), wie bei ite_self, and_self.' },
    { name: 'Bool.cond_false', kind: 'lemma', sig: '(bif false then a else b) = b', en: 'Proved by you in Bool: bif with false is the second.', de: 'Von dir bewiesen in „Bool“: bif mit false ist das Zweite.' },
    { name: 'zero_add', kind: 'rule', sig: '0 + a = a', en: 'Adding to zero.', de: 'Zu null addieren.' },
    { name: 'Ber_total', kind: 'lemma', sig: 'Ber p {true} + Ber p {false} = 1', en: 'Proved by you in Bernoulli: the total mass of Ber p is one.', de: 'Von dir bewiesen in „Bernoulli“: Die Gesamtmasse von Ber p ist eins.' },
    { name: 'dirac_apply', kind: 'rule', sig: '(dirac a) {b} = bif a == b then 1 else 0', en: 'The definition of a point mass: one at its point, zero elsewhere.', de: 'Die Definition einer Punktmasse: eins an ihrem Punkt, null sonst.' },
    { name: 'ne_top_of_le_one', kind: 'lemma', sig: 'ne_top_of_le_one a (h : a ≤ 1) : a ≠ ∞', en: 'Proved by you in ℝ≥0∞: what is at most one is finite.', de: 'Von dir bewiesen in „ℝ≥0∞“: Was höchstens eins ist, ist endlich.' },
    { name: 'add_symm_eq_one', kind: 'lemma', sig: 'add_symm_eq_one p : (↑p : ℝ≥0∞) + ↑(σ p) = 1', en: 'Proved by you in [0, 1]: σ p is the rest of p to one, so the two masses of Ber p add up to one.', de: 'Von dir bewiesen in „[0, 1]“: σ p ist der Rest von p bis eins, also ergeben die zwei Massen von Ber p zusammen eins.' },
    { name: 'eq_Ber', kind: 'lemma', sig: 'eq_Ber P [IsProbabilityMeasure P] p (h : P {true} = p) : P = Ber p', en: 'Proved by you in Bernoulli: a distribution on Bool with mass p at true is Ber p.', de: 'Von dir bewiesen in „Bernoulli“: Eine Verteilung auf Bool mit Masse p bei true ist Ber p.' },
    { name: 'mass_one', kind: 'rule', sig: '(↑(1 : I) : ℝ≥0∞) = 1', en: 'The number 1, as a mass.', de: 'Die Zahl 1, als Masse.' },
    { name: 'dirac_true', kind: 'lemma', sig: '(dirac b) {true} = bif b then 1 else 0', en: 'Proved by you in Discrete: the mass of a point mass at true.', de: 'Von dir bewiesen in „Diskret“: die Masse einer Punktmasse bei true.' },
    { name: 'dirac_false', kind: 'lemma', sig: '(dirac b) {false} = bif b then 0 else 1', en: 'Proved by you in Discrete: the mass of a point mass at false.', de: 'Von dir bewiesen in „Diskret“: die Masse einer Punktmasse bei false.' },
    { name: 'map_const', kind: 'lemma', measure: true, sig: 'map_const P [IsProbabilityMeasure P] b : P.map (fun _ => b) = dirac b', en: 'Proved by you in Discrete: a constant move sends all the mass to one point.', de: 'Von dir bewiesen in „Diskret“: Ein konstanter Zug schickt die ganze Masse auf einen Punkt.' },
    { name: 'map_dirac', kind: 'lemma', sig: '(dirac a).map f = dirac (f a)', en: 'Proved by you in Discrete, for Bool; it holds for every type: a move on a point mass moves the point.', de: 'Von dir bewiesen in „Diskret“, für Bool; es gilt für jeden Typ: Ein Zug auf einer Punktmasse verschiebt den Punkt.' },
    { name: 'map_id', kind: 'lemma', measure: true, sig: 'map_id P : P.map (fun x => x) = P', en: 'Proved by you in Discrete, for Bool; it holds for every type: a move that does nothing.', de: 'Von dir bewiesen in „Diskret“, für Bool; es gilt für jeden Typ: ein Zug, der nichts tut.' },
    { name: 'Bool.false_beq', kind: 'lemma', sig: '(false == b) = !b', en: 'Proved by you in Bool: testing false against b gives !b.', de: 'Von dir bewiesen in „Bool“: Der Test von false gegen b gibt !b.' },
    { name: 'map_map', kind: 'lemma', sig: '(P.map f).map g = P.map (fun x => g (f x))', en: 'Proved by you in Discrete, for Bool; it holds for every type: two moves are one move.', de: 'Von dir bewiesen in „Diskret“, für Bool; es gilt für jeden Typ: Zwei Züge sind ein Zug.' },
    { name: 'Bool.cond_not', kind: 'lemma', sig: '(bif !c then a else b) = bif c then b else a', en: 'Proved by you in Bool, for Bool; it holds for every type: a test of !c, the two cases swap.', de: 'Von dir bewiesen in „Bool“, für Bool; es gilt für jeden Typ: ein Test auf !c, die beiden Fälle tauschen.' },
    { name: 'bind_map', kind: 'lemma', sig: '(do_draw let x ← P.map f; κ x) = (do_draw let x ← P; κ (f x))', en: 'Proved by you in Discrete, for Bool; it holds for every type: a move on a throw goes into the result.', de: 'Von dir bewiesen in „Diskret“, für Bool; es gilt für jeden Typ: Ein Zug auf einem Wurf wandert ins Ergebnis.' },
    { name: 'add_mul', kind: 'rule', sig: '(a + b) * c = a * c + b * c', en: 'Multiplying out a sum.', de: 'Eine Summe ausmultiplizieren.' },
    { name: 'mul_add', kind: 'rule', sig: 'a * (b + c) = a * b + a * c', en: 'Multiplying out, from the left.', de: 'Ausmultiplizieren, von links.' },
    { name: 'eq_symm_of_add', kind: 'lemma', sig: '(h : a + (↑p : ℝ≥0∞) = 1) : a = ↑(σ p)', en: 'Proved by you in [0, 1]: what is left to one.', de: 'Von dir bewiesen in „[0, 1]“: was zu eins fehlt.' },
    { name: 'map_bind', kind: 'lemma', sig: '(do_draw let x ← P; κ x).map f = (do_draw let x ← P; (κ x).map f)', en: 'Proved by you in Discrete, for Bool; it holds for every type: A move after a do_draw block goes into it.', de: 'Von dir bewiesen in „Diskret“, für Bool; es gilt für jeden Typ: Ein Zug nach einem do_draw-Block wandert in ihn hinein.' },
    { name: 'Ber_unused', kind: 'lemma', sig: '(do_draw let _ ← Ber p; Q) = Q', en: 'Proved by you in Bernoulli: A trial whose result is not used changes nothing.', de: 'Von dir bewiesen in „Bernoulli“: Ein Versuch, dessen Ergebnis nicht benutzt wird, ändert nichts.' },
    { name: 'binomial_zero', kind: 'lemma', sig: 'binomial p 0 = dirac 0', en: 'Proved by you in Binomial: no throw, surely 0.', de: 'Von dir bewiesen in „Binomial“: kein Wurf, sicher 0.' },
    { name: 'binomial_one', kind: 'lemma', sig: 'binomial p 1 = (Ber p).map Bool.toNat', en: 'Proved by you in Binomial: one trial, counted.', de: 'Von dir bewiesen in „Binomial“: ein Versuch, gezählt.' },
    { name: 'binomial_succ', kind: 'lemma', binom: true, sig: 'binomial p (n + 1) = do_draw let X ← Ber p; let Y ← binomial p n; dirac (X.toNat + Y)', en: 'Proved by you in Binomial: one throw more.', de: 'Von dir bewiesen in „Binomial“: ein Wurf mehr.' },
    { name: 'bind_bind', kind: 'lemma', sig: '(do_draw let y ← (do_draw let x ← P; κ x); η y) = (do_draw let x ← P; let y ← κ x; η y)', en: 'Proved by you in Discrete, for Bool; it holds for every type: a do_draw block in a do_draw block is one do_draw block.', de: 'Von dir bewiesen in „Diskret“, für Bool; es gilt für jeden Typ: Ein do_draw-Block in einem do_draw-Block ist ein do_draw-Block.' },
    { name: 'dirac_bind', kind: 'lemma', sig: '(do_draw let x ← dirac a; κ x) = κ a',
      en: 'Proved by you in Discrete, for Bool; it holds for every type: throwing a point mass is no throw.', de: 'Von dir bewiesen in „Diskret“, für Bool; es gilt für jeden Typ: Eine Punktmasse zu werfen ist kein Wurf.' },
    { name: 'add_zero', kind: 'lemma', sig: 'a + 0 = a', en: 'Proved by you in ℝ≥0∞: adding zero.', de: 'Von dir bewiesen in „ℝ≥0∞“: Null addieren.' },
    { name: 'add_assoc', kind: 'rule', sig: 'a + b + c = a + (b + c)', en: 'Brackets in sums.', de: 'Klammern in Summen.' },
    { name: 'bind_dirac_eq_map', kind: 'lemma', sig: '(do_draw let x ← P; dirac (f x)) = P.map f',
      en: 'Proved by you in Discrete, for Bool; it holds for every type: a move as a do_draw block.', de: 'Von dir bewiesen in „Diskret“, für Bool; es gilt für jeden Typ: ein Zug als do_draw-Block.' },
    { name: 'bind_dirac', kind: 'lemma', sig: '(do_draw let x ← P; dirac x) = P', en: 'Proved by you in Discrete, for Bool; it holds for every type: draw and give back, that is P itself.', de: 'Von dir bewiesen in „Diskret“, für Bool; es gilt für jeden Typ: ziehen und zurückgeben, das ist P selbst.' },
    // the first world only
    { name: 'Bool.and_self', kind: 'lemma', sig: '(x && x) = x', en: 'Proved by you in Bool: x and x is x.', de: 'Von dir bewiesen in „Bool“: x und x ist x.' },
    { name: 'Bool.not_not', kind: 'lemma', sig: '(!(!b)) = b', en: 'Proved by you in Bool: flipped twice is not flipped.', de: 'Von dir bewiesen in „Bool“: Zweimal umgedreht ist nicht umgedreht.' },
    { name: 'Bool.apply_apply_apply', kind: 'lemma', sig: 'f (f (f b)) = f b', en: 'Proved by you in Bool: for a map Bool → Bool, three times is once.', de: 'Von dir bewiesen in „Bool“: Für eine Abbildung Bool → Bool ist dreimal dasselbe wie einmal.' },
    // world 0 only
    { name: 'by_cases', kind: 'tactic', insert: 'by_cases h : ', sig: 'by_cases h : P',
      en: 'Two cases: one goal with h : P, one with h : ¬P.', de: 'Zwei Fälle: ein Ziel mit h : P, eines mit h : ¬P.' },
    { name: 'intro', kind: 'tactic', insert: 'intro ', sig: 'intro x h',
      en: 'For a goal ∀ x, A x → B x (or Set.MapsTo g A B, which says this): takes a point x and the assumption h : A x, and leaves the goal B x.', de: 'Für ein Ziel ∀ x, A x → B x (oder Set.MapsTo g A B, das dies sagt): nimmt einen Punkt x und die Annahme h : A x und lässt das Ziel B x.' },
    { name: 'exfalso', kind: 'tactic', insert: 'exfalso', sig: 'exfalso',
      en: 'Turns the goal into False: from a contradiction everything follows.', de: 'Macht aus dem Ziel False: Aus einem Widerspruch folgt alles.' },
    { name: 'constructor', kind: 'tactic', insert: 'constructor', sig: 'constructor',
      en: 'For a goal A ∧ B: the two goals A and B, one after the other.', de: 'Für ein Ziel A ∧ B: die zwei Ziele A und B, eines nach dem anderen.' },
    { name: 'ring', kind: 'tactic', insert: 'ring', sig: 'ring', en: 'Proves an equation that holds by computing with + and * alone (commutative, associative, distributive, powers), whatever the letters are.', de: 'Beweist eine Gleichung, die allein durch Rechnen mit + und * gilt (kommutativ, assoziativ, distributiv, Potenzen), was auch immer die Buchstaben sind.' },
    { name: 'mass_zero', kind: 'rule', sig: '(↑(0 : I) : ℝ≥0∞) = 0', en: 'The number 0, as a mass.', de: 'Die Zahl 0, als Masse.' },
    { name: 'mass_mul', kind: 'rule', sig: '(↑(p * q) : ℝ≥0∞) = ↑p * ↑q', en: 'A product of numbers in [0, 1], as a mass.', de: 'Ein Produkt von Zahlen in [0, 1], als Masse.' },
    { name: 'Ber_bind_apply', kind: 'lemma', sig: '(do_draw let b ← Ber p; κ b) {x} = (↑p : ℝ≥0∞) * κ true {x} + ↑(σ p) * κ false {x}', en: 'Proved by you in Bernoulli: a draw that starts with Ber p, at any point, through true and through false.', de: 'Von dir bewiesen in „Bernoulli“: ein Ziehen, das mit Ber p beginnt, an jedem Punkt, über true und über false.' },
    { name: 'beq_self_eq_true', kind: 'lemma', sig: '(a == a) = true', en: 'Proved by you in Bool: a point tested against itself (on Bool; it holds for every type with ==).', de: 'Von dir bewiesen in „Bool“: ein Punkt, mit sich selbst verglichen (auf Bool; es gilt für jeden Typ mit ==).' },
    { name: 'dirac_self', kind: 'lemma', sig: '(dirac a) {a} = 1', en: 'Proved by you in Discrete: a point mass at its point (on Bool; it holds for every type).', de: 'Von dir bewiesen in „Diskret“: eine Punktmasse an ihrem Punkt (auf Bool; es gilt für jeden Typ).' },
    { name: 'dirac_zero_succ', kind: 'rule', sig: '(dirac 0) {k + 1} = 0', en: 'The point mass at 0 has nothing at k + 1.', de: 'Die Punktmasse bei 0 hat bei k + 1 nichts.' },
    { name: 'map_one_add_apply_succ', kind: 'rule', sig: '(P.map fun x => 1 + f x) {k + 1} = (P.map f) {k}', en: 'One more: after the move 1 + f, the mass at k + 1 is the mass of f at k.', de: 'Eins mehr: Nach dem Zug 1 + f ist die Masse bei k + 1 die Masse von f bei k.' },
    { name: 'iidSequence_map_count_succ_succ', kind: 'lemma', sig: '(iidSequence (n + 1) (Ber p)).map count {k + 1} = ↑p * (iidSequence n (Ber p)).map count {k} + ↑(σ p) * (iidSequence n (Ber p)).map count {k + 1}', en: 'Proved by you: one trial more, the first true or false.', de: 'Von dir bewiesen: ein Versuch mehr, der erste true oder false.' },
    { name: 'iidSequence_map_count_succ_zero', kind: 'rule', sig: '(iidSequence (n + 1) (Ber p)).map count {0} = ↑(σ p) * (iidSequence n (Ber p)).map count {0}', en: 'One trial more, no true: the first is false (as the level before, with 0).', de: 'Ein Versuch mehr, kein true: Der erste ist false (wie das Level davor, mit 0).' },
    { name: 'Bool.toNat_true', kind: 'rule', sig: 'true.toNat = 1', en: 'true counts 1.', de: 'true zählt 1.' },
    { name: 'Bool.toNat_false', kind: 'rule', sig: 'false.toNat = 0', en: 'false counts 0.', de: 'false zählt 0.' },
    { name: 'add_apply', kind: 'rule', sig: '(P + Q) {b} = P {b} + Q {b}', en: 'Two measures added: their masses add up (from Mathlib).', de: 'Zwei Maße addiert: Ihre Massen addieren sich (aus Mathlib).' },
    { name: 'smul_apply', kind: 'rule', sig: '(c • P) s = c • P s', en: 'A measure times a number c: every mass times c (from Mathlib).', de: 'Ein Maß mal eine Zahl c: Jede Masse mal c (aus Mathlib).' },
    { name: 'map_add', kind: 'rule', sig: '(P + Q).map f = P.map f + Q.map f', en: 'A move of a sum is the sum of the moves (from Mathlib).', de: 'Ein Zug einer Summe ist die Summe der Züge (aus Mathlib).' },
    { name: 'map_smul', kind: 'rule', sig: '(c • P).map f = c • P.map f', en: 'A move of a multiple is the multiple of the move (from Mathlib).', de: 'Ein Zug eines Vielfachen ist das Vielfache des Zuges (aus Mathlib).' },
    { name: 'smul_eq_mul', kind: 'rule', sig: 'a • b = a * b', en: 'Between two numbers, • is the product (from Mathlib).', de: 'Zwischen zwei Zahlen ist • das Produkt (aus Mathlib).' },
    { name: 'pow_zero', kind: 'rule', sig: 'a ^ 0 = 1', en: 'The zeroth power.', de: 'Die nullte Potenz.' },
    { name: 'mul_comm', kind: 'rule', sig: 'a * b = b * a', en: 'Turning a product round.', de: 'Ein Produkt umdrehen.' },
    { name: 'one_mul', kind: 'lemma', sig: '1 * a = a', en: 'Proved by you in ℝ≥0∞: one times.', de: 'Von dir bewiesen in „ℝ≥0∞“: Eins mal.' },
    { name: 'zero_mul', kind: 'lemma', sig: '0 * a = 0', en: 'Proved by you in ℝ≥0∞: zero times.', de: 'Von dir bewiesen in „ℝ≥0∞“: Null mal.' },
    { name: 'add_right_comm', kind: 'rule', sig: 'a + b + c = a + c + b', en: 'The last two summands swapped.', de: 'Die letzten beiden Summanden getauscht.' },
    { name: 'Nat.choose_zero_right', kind: 'rule', sig: 'n.choose 0 = 1', en: 'None of n: one way.', de: 'Keins aus n: eine Möglichkeit.' },
    { name: "Nat.choose_succ_succ'", kind: 'rule', sig: '(n + 1).choose (k + 1) = n.choose k + n.choose (k + 1)', en: "Pascal's triangle.", de: 'Das Pascalsche Dreieck.' },
    { name: 'Nat.cast_one', kind: 'rule', sig: '↑(1 : ℕ) = 1   (into ℝ≥0∞ or ℝ)', en: 'One, as a mass.', de: 'Eins, als Masse.' },
    { name: 'iidSequence_zero', kind: 'rule', sig: 'iidSequence 0 P = dirac []', en: 'No draw: the empty list.', de: 'Kein Ziehen: die leere Liste.' },
    { name: 'iidSequence_succ', kind: 'rule', sig: 'iidSequence (n + 1) P = do_draw let y ← P; let l ← iidSequence n P; dirac (y :: l)', en: 'One draw in front, then n more.', de: 'Ein Ziehen vorne, dann n weitere.' },
    { name: 'iidSequence_succ_apply_cons', kind: 'rule', sig: 'iidSequence (n + 1) P {a :: l} = P {a} * iidSequence n P {l}', en: 'The mass of a list: a product.', de: 'Die Masse einer Liste: ein Produkt.' },
    { name: 'iidSequence_zero_apply_nil', kind: 'rule', sig: 'iidSequence 0 P {[]} = 1', en: 'The empty list, surely.', de: 'Die leere Liste, sicher.' },
    { name: 'count_true_cons', kind: 'rule', sig: '(y :: l).count true = y.toNat + l.count true', en: 'Counting true in a list.', de: 'true in einer Liste zählen.' },
    { name: 'count_false_cons', kind: 'rule', sig: '(y :: l).count false = (!y).toNat + l.count false', en: 'Counting false in a list.', de: 'false in einer Liste zählen.' },
    { name: 'List.length_nil', kind: 'rule', sig: '[].length = 0', en: 'The empty list has length 0.', de: 'Die leere Liste hat Länge 0.' },
    { name: 'List.count_nil', kind: 'rule', sig: '[].count a = 0', en: 'Nothing to count in the empty list.', de: 'In der leeren Liste gibt es nichts zu zählen.' },
    { name: 'List.length_cons', kind: 'rule', sig: '(y :: l).length = l.length + 1', en: 'One entry in front: one longer.', de: 'Ein Eintrag vorne: eins länger.' },
    { name: 'mass_cons', kind: 'lemma', sig: 'Ber p {y} * ((↑p : ℝ≥0∞) ^ l.count true * ↑(σ p) ^ l.count false) = ↑p ^ (y :: l).count true * ↑(σ p) ^ (y :: l).count false', en: 'Proved by you in Binomial: one more in front, one more factor.', de: 'Von dir bewiesen in „Binomial“: einer mehr vorne, ein Faktor mehr.' },
    { name: 'iidSequence_Ber_apply', kind: 'lemma', sig: 'iidSequence l.length (Ber p) {l} = (↑p : ℝ≥0∞) ^ l.count true * ↑(σ p) ^ l.count false', en: 'Proved by you in Binomial: the mass of a list.', de: 'Von dir bewiesen in „Binomial“: die Masse einer Liste.' },
    { name: 'binomial_eq_count', kind: 'lemma', sig: 'binomial p n = (iidSequence n (Ber p)).map (fun l => l.count true)', en: 'Proved by you in Binomial: binomial counts the true in n trials.', de: 'Von dir bewiesen in „Binomial“: binomial zählt die true in n Versuchen.' },
    { name: 'Nat.cast_mul', kind: 'rule', sig: '↑(m * n) = ↑m * ↑n', en: 'A product of natural numbers, as a number of ℝ≥0∞.', de: 'Ein Produkt natürlicher Zahlen, als Zahl in ℝ≥0∞.' },
    { name: 'mul_left_comm', kind: 'rule', sig: 'a * (b * c) = b * (a * c)', en: 'The first two factors swap.', de: 'Die ersten zwei Faktoren tauschen.' },
    { name: 'Finset.mem_univ', kind: 'rule', sig: 'a ∈ univ', en: 'Every point lies in univ.', de: 'Jeder Punkt liegt in univ.' },
    { name: 'Finset.sum_const', kind: 'rule', sig: '∑ x ∈ s, c = #s • c', en: 'A sum of the same: the number of terms times it.', de: 'Eine Summe aus Gleichem: die Anzahl der Summanden mal es.' },
    { name: 'Finset.coe_singleton', kind: 'rule', sig: '↑{a} = {a}', en: 'One point: as a Finset made a set, or as a set.', de: 'Ein Punkt: als Finset zur Menge gemacht, oder als Menge.' },
    { name: 'uniformOn_def', kind: 'rule', sig: 'uniformOn s = (count s)⁻¹ • count.restrict s', en: 'Given, from Mathlib: the definition of the uniform distribution, the counting measure conditioned on s.', de: 'Gegeben, aus Mathlib: die Definition der Gleichverteilung, das Zählmaß bedingt auf s.' },
    { name: 'Measure.count_apply_finset', kind: 'rule', sig: 'count ↑S = ↑#S', en: 'From Mathlib: the counting measure counts the points of a Finset.', de: 'Aus Mathlib: Das Zählmaß zählt die Punkte eines Finset.' },
    { name: 'count_restrict_finset', kind: 'rule', sig: 'count.restrict ↑S = ∑ a ∈ S, dirac a', en: 'Given: the counting measure on a finite set S is a dirac at each point of S.', de: 'Gegeben: Das Zählmaß auf einer endlichen Menge S ist ein dirac in jedem Punkt von S.' },
    { name: 'uniformOn_eq_sum', kind: 'lemma', sig: 'uniformOn ↑S = (↑#S)⁻¹ • ∑ a ∈ S, dirac a', en: 'Proved by you in Uniform: the uniform distribution is a sum of diracs.', de: 'Von dir bewiesen in „Gleichverteilung“: Die Gleichverteilung ist eine Summe von Diracs.' },
    { name: 'Measure.dirac_apply', kind: 'rule', sig: 'dirac a s = s.indicator 1 a', en: 'From Mathlib: a dirac at a set: the indicator of the set at its point.', de: 'Aus Mathlib: ein Dirac bei einer Menge: die Indikatorfunktion der Menge an seinem Punkt.' },
    { name: 'Set.indicator_apply', kind: 'rule', sig: 's.indicator f a = if a ∈ s then f a else 0', en: 'The indicator: f on s, zero elsewhere.', de: 'Die Indikatorfunktion: f auf s, null sonst.' },
    { name: 'Pi.one_apply', kind: 'rule', sig: '(1 : α → β) a = 1', en: 'The function 1, at a point: 1.', de: 'Die Funktion 1, an einem Punkt: 1.' },
    { name: 'dirac_apply_finset', kind: 'lemma', sig: 'dirac a ↑T = if a ∈ T then 1 else 0', en: 'Proved by you in Uniform: a dirac at a finite set.', de: 'Von dir bewiesen in „Gleichverteilung“: ein Dirac bei einer endlichen Menge.' },
    { name: 'sum_apply', kind: 'rule', sig: '(∑ i ∈ s, P i) t = ∑ i ∈ s, P i t', en: 'From Mathlib: a sum of measures, at a set: the sum of the masses.', de: 'Aus Mathlib: eine Summe von Maßen, bei einer Menge: die Summe der Massen.' },
    { name: 'Finset.sum_boole', kind: 'rule', sig: '(∑ x ∈ s, if p x then 1 else 0) = ↑#{x ∈ s | p x}', en: 'Summing ones counts.', de: 'Einsen summieren heißt zählen.' },
    { name: 'Finset.filter_mem_eq_inter', kind: 'rule', sig: '{i ∈ s | i ∈ t} = s ∩ t', en: 'The points of s that lie in t: s ∩ t.', de: 'Die Punkte von s, die in t liegen: s ∩ t.' },
    { name: 'sum_dirac_apply', kind: 'lemma', sig: '(∑ a ∈ S, dirac a) ↑T = ↑#(S ∩ T)', en: 'Proved by you in Uniform: diracs count.', de: 'Von dir bewiesen in „Gleichverteilung“: Diracs zählen.' },
    { name: 'ENNReal.div_eq_inv_mul', kind: 'rule', sig: 'a / b = b⁻¹ * a', en: 'Dividing is multiplying by the inverse.', de: 'Teilen ist mit dem Kehrwert malnehmen.' },
    { name: 'uniformOn_apply_singleton', kind: 'lemma', sig: 'b ∈ S → uniformOn ↑S {b} = 1 / ↑#S', en: 'Proved by you in Uniform: one point of S.', de: 'Von dir bewiesen in „Gleichverteilung“: ein Punkt von S.' },
    { name: 'uniformOn_apply_finset', kind: 'lemma', sig: 'uniformOn ↑S ↑T = ↑#(S ∩ T) / ↑#S', en: 'Proved by you in Uniform (Mathlib has it under this name): the uniform distribution on a finite set S, at T: the share of S in T.', de: 'Von dir bewiesen in „Gleichverteilung“ (Mathlib hat es unter diesem Namen): die Gleichverteilung auf einer endlichen Menge S, bei T: der Anteil von S in T.' },
    { name: 'Finset.inter_self', kind: 'rule', sig: 's ∩ s = s', en: 'The points of s and of s: those of s.', de: 'Die Punkte von s und von s: die von s.' },
    { name: 'Finset.card_singleton', kind: 'rule', sig: '#{a} = 1', en: 'A set of one point.', de: 'Eine Menge mit einem Punkt.' },
    { name: 'Finset.card_univ', kind: 'rule', sig: '#(univ : Finset α) = #α', en: 'All points of a finite type: as many as the type has.', de: 'Alle Punkte eines endlichen Typs: so viele, wie der Typ hat.' },
    { name: 'Fintype.card_fin', kind: 'rule', sig: 'card (Fin n) = n', en: 'Fin n has n points, 0, 1, …, n - 1.', de: 'Fin n hat n Punkte, 0, 1, …, n - 1.' },
    { name: 'Fintype.card_sum', kind: 'rule', sig: 'card (α ⊕ β) = #α + card β', en: 'The points of α ⊕ β: those of α and those of β.', de: 'Die Punkte von α ⊕ β: die von α und die von β.' },
    { name: 'Nat.cast_ne_zero', kind: 'rule', sig: '(↑n : ℝ≥0∞) ≠ 0 ↔ n ≠ 0', en: 'A natural number, as a number of ℝ≥0∞, is not 0 when it is not 0 in ℕ.', de: 'Eine natürliche Zahl ist als Zahl in ℝ≥0∞ nicht 0, wenn sie in ℕ nicht 0 ist.' },
    { name: 'ENNReal.natCast_ne_top', kind: 'rule', sig: '(↑n : ℝ≥0∞) ≠ ∞', en: 'A natural number is not ∞.', de: 'Eine natürliche Zahl ist nicht ∞.' },
    { name: 'Finset.inter_filter', kind: 'rule', sig: 's ∩ {a ∈ t | p a} = {a ∈ s ∩ t | p a}', en: 'The property after ∩, or before it: the same.', de: 'Die Eigenschaft nach ∩ oder davor: dasselbe.' },
    { name: 'map_uniformOn_apply_singleton', kind: 'lemma', sig: '(uniformOn ↑S).map g {b} = uniformOn ↑S ↑{a ∈ S | g a = b}', en: 'Proved by you in Uniform: a map of the uniform distribution on S, at b: the mass of the points of S that g sends to b.', de: 'Von dir bewiesen in „Gleichverteilung“: eine Abbildung der Gleichverteilung auf S, bei b: die Masse der Punkte von S, die g nach b schickt.' },
    { name: 'map_apply_preimage', kind: 'rule', sig: "(P.map g) {b} = P (g ⁻¹' {b})", en: 'Given: to b goes the mass of the preimage of b.', de: 'Gegeben: Nach b geht die Masse des Urbilds von b.' },
    { name: 'uniformOn_inter_finset', kind: 'rule', sig: 'uniformOn ↑S (↑S ∩ T) = uniformOn ↑S T', en: 'Given: the uniform distribution on S sees only the part of T in S.', de: 'Gegeben: Die Gleichverteilung auf S sieht nur den Teil von T in S.' },
    { name: 'Finset.coe_filter', kind: 'rule', sig: '↑{a ∈ S | p a} = {a | a ∈ S ∧ p a}', en: 'A finite set with a property, as a set.', de: 'Eine endliche Menge mit einer Eigenschaft, als Menge.' },
    { name: 'Set.preimage_singleton', kind: 'rule', sig: 'g ⁻¹\' {b} = {a | g a = b}', en: 'The preimage of b: the points that g sends to b.', de: 'Das Urbild von b: die Punkte, die g nach b schickt.' },
    { name: 'Set.inter_ofPred_eq_sep', kind: 'rule', sig: 's ∩ {a | p a} = {a | a ∈ s ∧ p a}', en: 'The points of s with the property p.', de: 'Die Punkte von s mit der Eigenschaft p.' },
    { name: 'inter_filter_self', kind: 'lemma', sig: 'S ∩ {a ∈ S | p a} = {a ∈ S | p a}', en: 'Proved by you in Uniform: the points of S with the property p lie in S.', de: 'Von dir bewiesen in „Gleichverteilung“: die Punkte von S mit der Eigenschaft p liegen in S.' },
    { name: 'uniformOn_bind_dirac_apply', kind: 'lemma', sig: '(do_draw let a ← uniformOn ↑S; dirac (g a)) {b} = ↑#{a ∈ S | g a = b} / ↑#S', en: 'Proved by you in Uniform: Laplace for a map.', de: 'Von dir bewiesen in „Gleichverteilung“: Laplace für eine Abbildung.' },
    { name: 'Finset.inter_singleton_of_mem', kind: 'rule', sig: 'a ∈ s → s ∩ {a} = {a}', en: 'A point of s: in s, it stays.', de: 'Ein Punkt von s: in s bleibt er.' },
    { name: 'Finset.card_sdiff_of_subset', kind: 'rule', sig: 's ⊆ t → #(t \\ s) = #t - #s', en: 'The points of t without those of s, counted.', de: 'Die Punkte von t ohne die von s, gezählt.' },
    { name: 'List.nodup_cons', kind: 'rule', sig: '(a :: l).Nodup ↔ a ∉ l ∧ l.Nodup', en: 'No repetition in a :: l: a is not in l, and no repetition in l.', de: 'Keine Wiederholung in a :: l: a ist nicht in l, und keine Wiederholung in l.' },
    { name: 'Nat.descFactorial_succ', kind: 'rule', sig: '[n]_(k + 1) = (n - k) * [n]_k', en: 'One draw more: one factor more.', de: 'Ein Zug mehr: ein Faktor mehr.' },
    { name: 'Nat.descFactorial_eq_factorial_mul_choose', kind: 'rule', sig: '[n]_k = k ! * n.choose k', en: 'Ordered: k! orders of each choice.', de: 'Geordnet: k! Reihenfolgen jeder Auswahl.' },
    { name: 'Nat.factorial_ne_zero', kind: 'rule', sig: 'n ! ≠ 0', en: 'A factorial is not zero.', de: 'Eine Fakultät ist nicht null.' },
    { name: 'Finset.card_empty', kind: 'rule', sig: '#∅ = 0', en: 'Nothing: no points.', de: 'Nichts: keine Punkte.' },
    { name: 'nodupLists_zero', kind: 'rule', sig: 'nodupLists S 0 = {[]}', en: 'Given: no draw, one list, the empty one.', de: 'Gegeben: kein Zug, eine Liste, die leere.' },
    { name: 'disjoint_image_cons', kind: 'lemma', sig: 'a ≠ b → Disjoint (s.image (a :: ·)) (t.image (b :: ·))', en: 'Proved by you in Hypergeometric: lists with different first entries are different.', de: 'Von dir bewiesen in „Hypergeometrisch“: Listen mit verschiedenen ersten Einträgen sind verschieden.' },
    { name: "disjoint_image_cons'", kind: 'lemma', sig: "l ≠ l' → Disjoint (s.image (· :: l)) (t.image (· :: l'))", en: 'Proved by you in Hypergeometric: lists with different rests are different.', de: 'Von dir bewiesen in „Hypergeometrisch“: Listen mit verschiedenen Resten sind verschieden.' },
    { name: 'disjoint_filter_eq', kind: 'rule', sig: "c ≠ c' → Disjoint {x ∈ s | g x = c} {x ∈ t | g x = c'}", en: "Given: the points where g is c and those where g is c' are apart, for c ≠ c'.", de: "Gegeben: Die Punkte, an denen g gleich c ist, und die, an denen g gleich c' ist, sind getrennt, für c ≠ c'." },
    { name: 'card_nodupLists_succ', kind: 'lemma', sig: '#(nodupLists S (n + 1)) = ∑ a ∈ S, #(nodupLists (S.erase a) n)', en: 'Proved by you in Hypergeometric: one draw more, counted: for each ball a in front, the lists from the urn without it.', de: 'Von dir bewiesen in „Hypergeometrisch“: ein Zug mehr, gezählt: für jede Kugel a vorne die Listen aus der Urne ohne sie.' },
    { name: 'length_of_mem_nodupLists', kind: 'lemma', sig: 'l ∈ nodupLists S n → l.length = n', en: 'Proved by you in Hypergeometric: n balls.', de: 'Von dir bewiesen in „Hypergeometrisch“: n Kugeln.' },
    { name: 'mem_of_mem_nodupLists', kind: 'lemma', sig: 'l ∈ nodupLists S n → x ∈ l → x ∈ S', en: 'Proved by you in Hypergeometric: the balls of the list are in S.', de: 'Von dir bewiesen in „Hypergeometrisch“: Die Kugeln der Liste liegen in S.' },
    { name: 'nodup_of_mem_nodupLists', kind: 'lemma', sig: 'l ∈ nodupLists S n → l.Nodup', en: 'Proved by you in Hypergeometric: no ball twice.', de: 'Von dir bewiesen in „Hypergeometrisch“: keine Kugel zweimal.' },
    { name: 'List.mem_cons', kind: 'rule', sig: 'a ∈ b :: l ↔ a = b ∨ a ∈ l', en: 'In b :: l: b itself, or in l.', de: 'In b :: l: b selbst, oder in l.' },
    { name: 'Finset.mem_of_mem_erase', kind: 'rule', sig: 'b ∈ s.erase a → b ∈ s', en: 'In s without a: in s.', de: 'In s ohne a: in s.' },
    { name: 'Finset.notMem_erase', kind: 'rule', sig: 'a ∉ s.erase a', en: 'a is not in s without a.', de: 'a ist nicht in s ohne a.' },
    { name: 'Finset.mem_biUnion', kind: 'rule', sig: 'b ∈ (⋃ a ∈ s, t a) ↔ ∃ a ∈ s, b ∈ t a', en: 'In a union: in one of its sets.', de: 'In einer Vereinigung: in einer ihrer Mengen.' },
    { name: 'Finset.mem_singleton', kind: 'rule', sig: 'a ∈ {b} ↔ a = b', en: 'In {b}: equal to b.', de: 'In {b}: gleich b.' },
    { name: 'List.nodup_nil', kind: 'rule', sig: '[].Nodup', en: 'The empty list has nothing twice.', de: 'Die leere Liste hat nichts doppelt.' },
    { name: 'Nat.add_right_cancel_iff', kind: 'rule', sig: 'm + n = k + n ↔ m = k', en: 'The same added on both sides: away.', de: 'Dasselbe auf beiden Seiten addiert: weg.' },
    { name: 'obtain', kind: 'tactic', insert: 'obtain ⟨⟩ := ', sig: 'obtain ⟨x, hx, h⟩ := h', en: 'Takes an assumption apart: h : ∃ x ∈ s, P x gives a point x, hx : x ∈ s and P x; h : A ∧ B gives A and B. rfl in place of a name for an equation x = e puts e for x everywhere.', de: 'Nimmt eine Annahme auseinander: h : ∃ x ∈ s, P x gibt einen Punkt x, hx : x ∈ s und P x; h : A ∧ B gibt A und B. rfl statt eines Namens für eine Gleichung x = e setzt überall e für x ein.' },
    { name: 'urn_def', kind: 'rule', sig: 'urn t f = univ', en: 'Given: the definition of urn: all balls.', de: 'Gegeben: die Definition von urn: alle Kugeln.' },
    { name: 'nodupLists_succ', kind: 'rule', sig: "nodupLists S (n + 1) = ⋃ a ∈ S, (a :: ·) '' nodupLists (S.erase a) n", en: 'Given: the definition of nodupLists, one draw more: a ball a of S in front, then a list from the urn without it.', de: 'Gegeben: die Definition von nodupLists, ein Zug mehr: vorne eine Kugel a aus S, dann eine Liste aus der Urne ohne sie.' },
    { name: 'card_isLeft_mem_cons', kind: 'rule', sig: 'x ∉ l → #{a ∈ urn t f | a.isLeft = b ∧ a ∈ x :: l} = #{a ∈ urn t f | a.isLeft = b ∧ a ∈ l} + if x.isLeft = b then 1 else 0', en: 'Given: the balls with Bool b in x :: l: those in l, and x if it has Bool b.', de: 'Gegeben: die Kugeln mit Bool b in x :: l: die in l, und x, wenn es Bool b hat.' },
    { name: 'map_isLeft_eq_cons', kind: 'rule', sig: "{l ∈ nodupLists (urn t f) (b :: c).length | l.map isLeft = b :: c} = ⋃ l ∈ {l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}, (· :: l) '' {a ∈ urn t f | a.isLeft = b ∧ a ∉ l}", en: 'Given: the lists with the Bools b :: c: in front of each list l with the Bools c a ball with Bool b, not yet in l.', de: 'Gegeben: die Listen mit den Bools b :: c: vor jede Liste l mit den Bools c eine Kugel mit Bool b, noch nicht in l.' },
    { name: 'filter_count_eq_biUnion', kind: 'rule', sig: '{l ∈ nodupLists (urn t f) n | (l.map isLeft).count true = k} = ⋃ c ∈ lists n k, {l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}', en: 'Given: the lists with k times true, by their Bools c.', de: 'Gegeben: die Listen mit k-mal true, nach ihren Bools c.' },
    { name: 'mem_lists_iff', kind: 'rule', sig: 'l ∈ lists n k ↔ l.length = n ∧ l.count true = k', en: 'Given: the lists of lists n k: of length n, with k times true.', de: 'Gegeben: die Listen aus lists n k: der Länge n, mit k-mal true.' },
    { name: 'Finset.card_biUnion', kind: 'rule', sig: '(↑s).PairwiseDisjoint t → #(⋃ x ∈ s, t x) = ∑ x ∈ s, #(t x)', en: 'A union of sets, no two with a point in common: their points added.', de: 'Eine Vereinigung von Mengen, keine zwei mit einem gemeinsamen Punkt: ihre Punkte addiert.' },
    { name: 'Finset.disjoint_left', kind: 'rule', sig: 'Disjoint s t ↔ ∀ a ∈ s, a ∉ t', en: 'No point in common: what is in s is not in t.', de: 'Kein gemeinsamer Punkt: Was in s ist, ist nicht in t.' },
    { name: 'Finset.mem_image', kind: 'rule', sig: "b ∈ f '' s ↔ ∃ a ∈ s, f a = b", en: 'In the image of s: the value of a point of s.', de: 'Im Bild von s: der Wert eines Punktes von s.' },
    { name: 'List.cons.injEq', kind: 'rule', sig: '(a :: l = b :: l\') = (a = b ∧ l = l\')', en: 'Two lists with an entry in front are equal: the entries in front and the rest are.', de: 'Zwei Listen mit einem Eintrag vorne sind gleich: die Einträge vorne und der Rest sind es.' },
    { name: 'Finset.card_image_of_injective', kind: 'rule', sig: "Function.Injective f → #(f '' s) = #s", en: 'An injective map: as many values as points.', de: 'Eine injektive Abbildung: so viele Werte wie Punkte.' },
    { name: 'List.cons_injective', kind: 'rule', sig: 'Function.Injective (a :: ·)', en: 'The same entry in front of two lists: equal only when the lists are.', de: 'Derselbe Eintrag vor zwei Listen: gleich nur, wenn die Listen es sind.' },
    { name: 'Finset.filter_singleton', kind: 'rule', sig: '{x ∈ {a} | p x} = if p a then {a} else ∅', en: 'Of one point, those with the property p.', de: 'Von einem Punkt die mit der Eigenschaft p.' },
    { name: 'List.map_nil', kind: 'rule', sig: '[].map f = []', en: 'The empty list mapped: empty.', de: 'Die leere Liste abgebildet: leer.' },
    { name: 'ite_eq_left', kind: 'rule', sig: 'c → (if c then a else b) = a', en: 'If c holds: the first.', de: 'Wenn c gilt: das erste.' },
    { name: 'List.not_mem_nil', kind: 'rule', sig: 'a ∉ []', en: 'Nothing is in the empty list.', de: 'Nichts ist in der leeren Liste.' },
    { name: 'and_false', kind: 'rule', sig: '(p ∧ False) = False', en: 'And false: false.', de: 'Und falsch: falsch.' },
    { name: 'Finset.filter_false', kind: 'rule', sig: '{x ∈ s | False} = ∅', en: 'No point has the property False.', de: 'Kein Punkt hat die Eigenschaft False.' },
    { name: 'Finset.card_eq_zero', kind: 'rule', sig: '#s = 0 ↔ s = ∅', en: 'A finite set has no points exactly when it is empty.', de: 'Eine endliche Menge hat genau dann keine Punkte, wenn sie leer ist.' },
    { name: 'Finset.filter_eq_empty_iff', kind: 'rule', sig: '{x ∈ s | p x} = ∅ ↔ ∀ x ∈ s, ¬p x', en: 'No point of s has p exactly when the points of s with p form the empty set.', de: 'Die Punkte von s mit p bilden genau dann die leere Menge, wenn kein Punkt von s p hat.' },
    { name: 'List.map_cons', kind: 'rule', sig: '(a :: l).map f = f a :: l.map f', en: 'Mapped: the entry in front, then the rest.', de: 'Abgebildet: der Eintrag vorne, dann der Rest.' },
    { name: 'List.count_cons', kind: 'rule', sig: '(b :: l).count a = l.count a + if (b == a) = true then 1 else 0', en: 'Counted in b :: l: in l, and one more if b is a.', de: 'Gezählt in b :: l: in l, und eins mehr, wenn b gleich a ist.' },
    { name: 'beq_iff_eq', kind: 'rule', sig: '(a == b) = true ↔ a = b', en: 'a == b is true: a and b are equal.', de: 'a == b ist true: a und b sind gleich.' },
    { name: 'Finset.filter_filter', kind: 'rule', sig: '{x ∈ {x ∈ s | p x} | q x} = {x ∈ s | p x ∧ q x}', en: 'Two properties one after the other: both at once.', de: 'Zwei Eigenschaften nacheinander: beide zugleich.' },
    { name: 'Finset.filter_not', kind: 'rule', sig: '{x ∈ s | ¬p x} = s \\ {x ∈ s | p x}', en: 'The points without p: all, but those with p.', de: 'Die Punkte ohne p: alle, bis auf die mit p.' },
    { name: 'Finset.filter_subset', kind: 'rule', sig: '{x ∈ s | p x} ⊆ s', en: 'The points of s with p are part of s.', de: 'Die Punkte von s mit p sind Teil von s.' },
    { name: 'card_urn', kind: 'lemma', sig: '#(urn t f) = t + f', en: 'Proved by you in Hypergeometric: the urn has t + f balls.', de: 'Von dir bewiesen in „Hypergeometrisch“: Die Urne hat t + f Kugeln.' },
    { name: 'mem_urn', kind: 'lemma', sig: 'a ∈ urn t f', en: 'Proved by you in Hypergeometric: each ball is in the urn.', de: 'Von dir bewiesen in „Hypergeometrisch“: Jede Kugel ist in der Urne.' },
    { name: 'hypergeometric_def', kind: 'rule', sig: 'hypergeometric t f n = do_draw let l ← uniformOn ↑(nodupLists (urn t f) n); dirac ((l.map isLeft).count true)', en: 'Given: the definition of hypergeometric.', de: 'Gegeben: die Definition von hypergeometric.' },
    { name: 'card_count_eq_sum_card_map_isLeft_eq', kind: 'lemma', sig: '#{l ∈ nodupLists (urn t f) n | (l.map isLeft).count true = k} = ∑ c ∈ lists n k, #{l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}', en: 'Proved by you in Hypergeometric: the lists with k times true, counted by their Bools c.', de: 'Von dir bewiesen in „Hypergeometrisch“: die Listen mit k-mal true, nach ihren Bools c gezählt.' },
    { name: 'sum_lists_nat', kind: 'lemma', sig: '(∀ l, l.length = n → l.count true = k → g l = x) → ∑ l ∈ lists n k, g l = #(lists n k) * x', en: 'Proved by you in Hypergeometric: as sum_lists in Binomial, for numbers.', de: 'Von dir bewiesen in „Hypergeometrisch“: wie sum_lists in „Binomial“, für Zahlen.' },
    { name: 'card_nodupLists', kind: 'lemma', sig: '#(nodupLists S n) = [#S]_n', en: 'Proved by you in Hypergeometric: the number of lists.', de: 'Von dir bewiesen in „Hypergeometrisch“: die Anzahl der Listen.' },
    { name: 'hypergeometric_apply', kind: 'lemma', sig: 'hypergeometric t f n {k} = ↑#{l ∈ nodupLists (urn t f) n | (l.map isLeft).count true = k} / ↑[t + f]_n', en: 'Proved by you in Hypergeometric: counting.', de: 'Von dir bewiesen in „Hypergeometrisch“: Zählen.' },
    { name: 'card_count_eq_choose_mul', kind: 'lemma', sig: '#{l ∈ nodupLists (urn t f) (k + m) | (l.map isLeft).count true = k} = (k + m).choose k * ([t]_k * [f]_m)', en: 'Proved by you in Hypergeometric: the lists with k times true.', de: 'Von dir bewiesen in „Hypergeometrisch“: die Listen mit k-mal true.' },
    { name: 'descFactorial_succ_eq_mul', kind: 'lemma', sig: '[n]_(k + 1) = n * [n - 1]_k', en: 'Proved by you in Hypergeometric: the first factor of the falling factorial.', de: 'Von dir bewiesen in „Hypergeometrisch“: der erste Faktor der fallenden Fakultät.' },
    { name: 'Finset.card_erase_of_mem', kind: 'rule', sig: 'a ∈ s → #(s.erase a) = #s - 1', en: 'One point taken out of s.', de: 'Ein Punkt aus s herausgenommen.' },
    { name: 'Finset.mem_coe', kind: 'rule', sig: 'a ∈ ↑s ↔ a ∈ s', en: 'A point of a Finset, as a set: the same.', de: 'Ein Punkt eines Finset, als Menge: dasselbe.' },
    { name: 'Finset.mem_filter', kind: 'rule', sig: 'a ∈ {x ∈ s | p x} ↔ a ∈ s ∧ p a', en: 'In s, with the property p.', de: 'In s, mit der Eigenschaft p.' },
    { name: 'card_isLeft_notMem', kind: 'lemma', sig: '#{a ∈ urn t f | a.isLeft = b ∧ a ∉ l} = #{a ∈ urn t f | a.isLeft = b} - #{a ∈ urn t f | a.isLeft = b ∧ a ∈ l}', en: 'Proved by you in Hypergeometric: the balls with Bool b not in l: those with Bool b, but those in l.', de: 'Von dir bewiesen in „Hypergeometrisch“: die Kugeln mit Bool b, die nicht in l sind: die mit Bool b, bis auf die in l.' },
    { name: 'card_isLeft_mem', kind: 'lemma', sig: 'l.Nodup → #{a ∈ urn t f | a.isLeft = b ∧ a ∈ l} = (l.map isLeft).count b', en: 'Proved by you in Hypergeometric: the balls with Bool b in a list without repeats: as many as b among its Bools.', de: 'Von dir bewiesen in „Hypergeometrisch“: die Kugeln mit Bool b in einer Liste ohne Wiederholung: so viele wie b unter ihren Bools.' },
    { name: 'card_map_isLeft_eq_cons_eq_sum', kind: 'lemma', sig: '#{l ∈ nodupLists (urn t f) (b :: c).length | l.map isLeft = b :: c} = ∑ l ∈ {l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}, #{a ∈ urn t f | a.isLeft = b ∧ a ∉ l}', en: 'Proved by you in Hypergeometric: one Bool more in front, counted: a ball with that Bool, not yet in the list.', de: 'Von dir bewiesen in „Hypergeometrisch“: ein Bool mehr vorne, gezählt: eine Kugel mit diesem Bool, noch nicht in der Liste.' },
    { name: 'Finset.sum_const_nat', kind: 'rule', sig: '(∀ x ∈ s, f x = m) → ∑ x ∈ s, f x = #s * m', en: 'A sum of terms that are all m: the number of terms times m.', de: 'Eine Summe von Summanden, die alle m sind: die Anzahl der Summanden mal m.' },
    { name: 'Finset.sum_congr', kind: 'rule', sig: 's = t → (∀ x ∈ t, f x = g x) → ∑ x ∈ s, f x = ∑ x ∈ t, g x', en: 'Sums with the same terms are equal.', de: 'Summen mit denselben Summanden sind gleich.' },
    { name: 'map_isLeft_eq_nil', kind: 'lemma', sig: '{l ∈ nodupLists (urn t f) 0 | l.map isLeft = []} = {[]}', en: 'Proved by you in Hypergeometric: no Bools, one list, the empty one.', de: 'Von dir bewiesen in „Hypergeometrisch“: keine Bools, eine Liste, die leere.' },
    { name: 'card_isLeft_true', kind: 'rule', sig: '#{a ∈ urn t f | a.isLeft = true} = t', en: 'Given: t balls are true.', de: 'Gegeben: t Kugeln sind true.' },
    { name: 'card_isLeft_false', kind: 'rule', sig: '#{a ∈ urn t f | a.isLeft = false} = f', en: 'Given: f balls are false.', de: 'Gegeben: f Kugeln sind false.' },
    { name: 'Nat.choose_mul_factorial_mul_factorial', kind: 'rule', sig: 'k ≤ n → n.choose k * k ! * (n - k)! = n !', en: 'From Mathlib: choices times orders.', de: 'Aus Mathlib: Auswahlen mal Reihenfolgen.' },
    { name: 'Nat.le_add_right', kind: 'rule', sig: 'n ≤ n + k', en: 'n is at most n + k.', de: 'n ist höchstens n + k.' },
    { name: 'ENNReal.mul_div_mul_left', kind: 'rule', sig: 'c ≠ 0 → c ≠ ∞ → c * a / (c * b) = a / b', en: 'A factor cancelled, when it is neither 0 nor ∞.', de: 'Ein Faktor gekürzt, wenn er weder 0 noch ∞ ist.' },
    { name: 'card_isLeft_notMem_eq_sub_count', kind: 'lemma', sig: 'l ∈ {l ∈ nodupLists (urn t f) c.length | l.map isLeft = c} → #{a ∈ urn t f | a.isLeft = b ∧ a ∉ l} = #{a ∈ urn t f | a.isLeft = b} - c.count b', en: 'Proved by you in Hypergeometric: the balls left with Bool b.', de: 'Von dir bewiesen in „Hypergeometrisch“: die übrigen Kugeln mit Bool b.' },
    { name: 'card_map_isLeft_eq_cons', kind: 'lemma', sig: '#{l ∈ nodupLists (urn t f) (b :: c).length | l.map isLeft = b :: c} = (#{a ∈ urn t f | a.isLeft = b} - c.count b) * #{l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}', en: 'Proved by you in Hypergeometric: one ball more.', de: 'Von dir bewiesen in „Hypergeometrisch“: eine Kugel mehr.' },
    { name: 'card_map_isLeft_eq', kind: 'lemma', sig: '#{l ∈ nodupLists (urn t f) c.length | l.map isLeft = c} = [t]_(c.count true) * [f]_(c.count false)', en: 'Proved by you in Hypergeometric: the numbered lists with the Bools c.', de: 'Von dir bewiesen in „Hypergeometrisch“: die nummerierten Listen mit den Bools c.' },
    { name: 'hypergeometric_apply_eq_descFactorial', kind: 'lemma', sig: 'hypergeometric t f (k + m) {k} = ↑((k + m).choose k * ([t]_k * [f]_m)) / ↑[t + f]_(k + m)', en: 'Proved by you in Hypergeometric: as in Binomial.', de: 'Von dir bewiesen in „Hypergeometrisch“: wie in Binomial.' },
    { name: 'add_choose_mul_factorials', kind: 'lemma', sig: '(k + m).choose k * (k ! * a * (m ! * b)) = (k + m)! * (a * b)', en: 'Proved by you in Hypergeometric: choices times orders, with factors a and b.', de: 'Von dir bewiesen in „Hypergeometrisch“: Auswahlen mal Reihenfolgen, mit Faktoren a und b.' },
    { name: 'cast_mul_div_cast_mul', kind: 'lemma', sig: 'a ≠ 0 → ↑(a * b) / ↑(a * c) = ↑b / ↑c', en: 'Proved by you in Hypergeometric: a factor a ≠ 0 cancels.', de: 'Von dir bewiesen in „Hypergeometrisch“: Ein Faktor a ≠ 0 kürzt sich.' },
    { name: 'Nat.descFactorial_zero', kind: 'rule', sig: '[n]_0 = 1', en: 'No ball drawn: one way.', de: 'Keine Kugel gezogen: eine Möglichkeit.' },
    { name: 'Nat.zero_descFactorial_succ', kind: 'rule', sig: '[0]_(k + 1) = 0', en: 'Drawing from nothing: no way.', de: 'Aus nichts ziehen: keine Möglichkeit.' },
    { name: 'Nat.succ_descFactorial_succ', kind: 'rule', sig: '[n + 1]_(k + 1) = (n + 1) * [n]_k', en: 'The first draw out of n + 1, then k more out of n.', de: 'Der erste Zug aus n + 1, dann k weitere aus n.' },
    { name: 'count_add', kind: 'lemma', sig: 'l.count true + l.count false = l.length', en: 'Proved by you in Binomial: each trial is true or false.', de: 'Von dir bewiesen in „Binomial“: Jeder Versuch ist true oder false.' },
    { name: 'count_false_eq', kind: 'lemma', sig: 'l.count false = l.length - l.count true', en: 'Proved by you in Binomial: the rest is false.', de: 'Von dir bewiesen in „Binomial“: Der Rest ist false.' },
    { name: 'card_lists_zero_zero', kind: 'rule', sig: '(lists 0 0).card = 1', en: 'No trial: one list, the empty one.', de: 'Kein Versuch: eine Liste, die leere.' },
    { name: 'card_lists_zero_succ', kind: 'rule', sig: '(lists 0 (k + 1)).card = 0', en: 'No trial: no list with a true.', de: 'Kein Versuch: keine Liste mit einem true.' },
    { name: 'card_lists_succ_zero', kind: 'rule', sig: '(lists (n + 1) 0).card = (lists n 0).card', en: 'No true: false in front.', de: 'Kein true: false vorne.' },
    { name: 'card_lists_succ_succ', kind: 'rule', sig: '(lists (n + 1) (k + 1)).card = (lists n k).card + (lists n (k + 1)).card', en: 'One trial more: true in front, or false in front.', de: 'Ein Versuch mehr: true vorne oder false vorne.' },
    { name: 'card_lists', kind: 'lemma', sig: '(lists n k).card = n.choose k', en: 'Proved by you in Binomial: counting the lists.', de: 'Von dir bewiesen in „Binomial“: die Listen gezählt.' },
    { name: 'mass_of_count', kind: 'lemma', sig: 'l.length = k + m → l.count true = k → iidSequence (k + m) (Ber p) {l} = ↑p ^ k * ↑(σ p) ^ m', en: 'Proved by you in Binomial: all lists with k times true have the same mass.', de: 'Von dir bewiesen in „Binomial“: Alle Listen mit k-mal true haben dieselbe Masse.' },
    { name: 'iidSequence_map_count_apply', kind: 'lemma', sig: '(iidSequence n (Ber p)).map (fun l => l.count true) {k} = ∑ l ∈ lists n k, iidSequence n (Ber p) {l}', en: 'Proved by you in Binomial: the mass of k times true is the sum over the lists with k times true.', de: 'Von dir bewiesen in „Binomial“: Die Masse von k-mal true ist die Summe über die Listen mit k-mal true.' },
    { name: 'sum_lists_zero_zero', kind: 'rule', sig: '∑ l ∈ lists 0 0, f l = f []', en: 'No trial: only the empty list.', de: 'Kein Versuch: nur die leere Liste.' },
    { name: 'sum_lists_zero_succ', kind: 'rule', sig: '∑ l ∈ lists 0 (k + 1), f l = 0', en: 'No trial has k + 1 times true: an empty sum.', de: 'Kein Versuch hat k + 1-mal true: eine leere Summe.' },
    { name: 'sum_lists_succ_zero', kind: 'rule', sig: '∑ l ∈ lists (n + 1) 0, f l = ∑ l ∈ lists n 0, f (false :: l)', en: 'One trial more, no true: false in front.', de: 'Ein Versuch mehr, kein true: false vorne.' },
    { name: 'sum_lists_succ_succ', kind: 'rule', sig: '∑ l ∈ lists (n + 1) (k + 1), f l = ∑ l ∈ lists n k, f (true :: l) + ∑ l ∈ lists n (k + 1), f (false :: l)', en: 'One trial more: true in front, or false in front.', de: 'Ein Versuch mehr: true vorne oder false vorne.' },
    { name: 'Finset.mul_sum', kind: 'rule', sig: 'a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i', en: 'A factor into the sum.', de: 'Ein Faktor in die Summe.' },
    { name: 'sum_lists', kind: 'rule', withArg: [['mass_of_count', ['I', 'ℕ', 'ℕ']]], sig: '(∀ l, l.length = n → l.count true = k → f l = c) → ∑ l ∈ lists n k, f l = (lists n k).card * c', en: 'A sum of equal terms: their number times the term.', de: 'Eine Summe gleicher Summanden: ihre Anzahl mal den Summanden.' },
    { name: 'Nat.choose_zero_succ', kind: 'rule', sig: '(0).choose (k + 1) = 0', en: 'Something out of nothing: no way.', de: 'Etwas aus nichts: keine Möglichkeit.' },
    { name: 'Nat.add_sub_cancel_left', kind: 'rule', sig: 'n + m - n = m', en: 'Adding and taking away.', de: 'Dazu und wieder weg.' },
    { name: 'Bool.and_not_self', kind: 'lemma', sig: '(x && !x) = false', en: 'Proved by you in Bool: x and not x is never true.', de: 'Von dir bewiesen in „Bool“: x und nicht x ist nie true.' },
    { name: 'Bool.or_not_self', kind: 'lemma', sig: '(x || !x) = true', en: 'Proved by you in Bool: x or not x is always true.', de: 'Von dir bewiesen in „Bool“: x oder nicht x ist immer true.' },
    { name: 'binomial_add', kind: 'lemma', sig: '(do_draw let X ← binomial p n; let Y ← binomial p m; dirac (X + Y)) = binomial p (n + m)', en: 'Proved by you in Binomial.', de: 'Von dir bewiesen in „Binomial“.' },
    { name: 'symm_twice', kind: 'rule', sig: 'σ (σ p) = p', en: 'Given: the rest of the rest, 1 - (1 - p) = p.', de: 'Gegeben: der Rest vom Rest, 1 - (1 - p) = p.' },
    { name: 'mul_assoc', kind: 'rule', sig: 'a * b * c = a * (b * c)', en: 'Brackets in a product.', de: 'Klammern in einem Produkt.' },
    { name: 'one_sub_symm', kind: 'lemma', sig: '1 - (↑(σ p) : ℝ≥0∞) = ↑p', en: 'Proved by you in [0, 1]: the rest of the rest, as a mass.', de: 'Von dir bewiesen in „[0, 1]“: der Rest vom Rest, als Masse.' },
    { name: 'mass_symm', kind: 'rule', sig: '(↑(σ p) : ℝ≥0∞) = 1 - ↑p', en: 'Given: the rest of p to one, as a mass.', de: 'Gegeben: der Rest von p bis eins, als Masse.' },
    { name: 'ENNReal.add_sub_cancel_right', kind: 'rule', sig: 'b ≠ ∞ → a + b - b = a', en: 'Added and taken back, on the right: for a finite b.', de: 'Dazu und wieder weg, rechts: für ein endliches b.' },
    { name: 'ENNReal.mul_div_cancel_right', kind: 'rule', sig: 'b ≠ 0 → b ≠ ∞ → a * b / b = a', en: 'Multiplied and divided away: for b neither 0 nor ∞.', de: 'Multipliziert und weggeteilt: für b weder 0 noch ∞.' },
    { name: 'mass_ne_zero', kind: 'rule', sig: 'p ≠ 0 → (↑p : ℝ≥0∞) ≠ 0', en: 'A number ≠ 0 is a mass ≠ 0.', de: 'Eine Zahl ≠ 0 ist eine Masse ≠ 0.' },
    { name: 'mass_finite', kind: 'lemma', sig: '(↑p : ℝ≥0∞) ≠ ∞', en: 'Proved by you in [0, 1]: a number in [0, 1] is a finite mass.', de: 'Von dir bewiesen in „[0, 1]“: Eine Zahl in [0, 1] ist eine endliche Masse.' },
    { name: 'push_cast', kind: 'tactic', insert: 'push_cast', sig: 'push_cast', en: 'Moves the arrows ↑ inward, from a cast of a computation to a computation with casts: (↑(p * q) : ℝ≥0∞) (compute in I, then make a mass) becomes ↑p * ↑q (make masses, then compute in ℝ≥0∞); (↑(n + 1) : ℝ) becomes ↑n + 1. Afterwards the rules of the target type apply.', de: 'Schiebt die Pfeile ↑ nach innen, vom Cast einer Rechnung zur Rechnung mit Casts: (↑(p * q) : ℝ≥0∞) (in I rechnen, dann zur Masse machen) wird zu ↑p * ↑q (zu Massen machen, dann in ℝ≥0∞ rechnen); (↑(n + 1) : ℝ) wird zu ↑n + 1. Danach greifen die Regeln des Zieltyps.' },
    { name: 'mass_mul_div', kind: 'lemma', sig: 'p ≠ 0 → (↑p : ℝ≥0∞) * a / ↑p = a', en: 'Proved by you in [0, 1]: a mass, taken and divided away again.', de: 'Von dir bewiesen in „[0, 1]“: eine Masse, genommen und wieder weggeteilt.' },
    { name: 'mass_pow', kind: 'rule', sig: '(↑(p ^ n) : ℝ≥0∞) = ↑p ^ n', en: 'The mass of a power.', de: 'Die Masse einer Potenz.' },
    { name: 'mass_I_le_one', kind: 'lemma', sig: 'mass_I_le_one p : (↑p : ℝ≥0∞) ≤ 1', en: 'Proved by you in [0, 1]: a number of [0, 1] is at most one as a mass.', de: 'Von dir bewiesen in „[0, 1]“: Eine Zahl aus [0, 1] ist als Masse höchstens eins.' },
    { name: 'mass_le_mass', kind: 'rule', sig: 'mass_le_mass (h : p ≤ q) : (↑p : ℝ≥0∞) ≤ ↑q', en: 'As masses, numbers of [0, 1] keep their order.', de: 'Als Massen behalten Zahlen aus [0, 1] ihre Reihenfolge.' },
    { name: 'le_one_I', kind: 'rule', sig: 'le_one_I p : p ≤ 1', en: 'A number of [0, 1] is at most one.', de: 'Eine Zahl aus [0, 1] ist höchstens eins.' },
    { name: 'add_tsub_cancel_of_le', kind: 'rule', sig: 'add_tsub_cancel_of_le (h : a ≤ b) : a + (b - a) = b', en: 'Taking away and adding back: when a ≤ b, since taking away stops at 0.', de: 'Abziehen und wieder dazu: wenn a ≤ b, weil Abziehen bei 0 aufhört.' },
    { name: 'ENNReal.sub_sub_cancel', kind: 'rule', sig: 'ENNReal.sub_sub_cancel (hb : b ≠ ∞) (h : a ≤ b) : b - (b - a) = a', en: 'The rest of the rest: for a finite b and a ≤ b.', de: 'Der Rest vom Rest: für ein endliches b und a ≤ b.' },
    { name: 'Ber_stays', kind: 'lemma', sig: '↑(σ p) * ↑r = ↑p * ↑(σ q) → (do_draw let x ← Ber p; bif x then Ber q else Ber r) = Ber p', en: 'Proved by you in Bernoulli: a trial that stays, when what flows to true is what flows back.', de: 'Von dir bewiesen in „Bernoulli“: ein Versuch, der bleibt, wenn, was nach true fließt, gleich dem ist, was zurückfließt.' },
    // (Hypergeometric, back on 2026-12-05)
    { name: 'Nat.add_sub_cancel', kind: 'rule', sig: 'n + m - m = n', en: 'Adding and taking away.', de: 'Dazu und wieder weg.' },
    { name: 'field_simp', kind: 'tactic', insert: 'field_simp', sig: 'field_simp', en: 'Multiplies an equation between fractions by its denominators (it sees by itself that they are not 0). What is left is for ring.', de: 'Multipliziert eine Gleichung zwischen Brüchen mit ihren Nennern (dass sie nicht 0 sind, sieht sie selbst). Was übrig bleibt, ist für ring.' },
    { name: 'binomial_formula', kind: 'lemma', sig: 'binomial p (k + m) {k} = (↑p : ℝ≥0∞) ^ k * ↑(σ p) ^ m * ↑((k + m).choose k)', en: 'Proved by you in Binomial: the binomial formula.', de: 'Von dir bewiesen in „Binomial“: die Binomialformel.' },
  ]
  Object.assign(DE, {
    'without generalizing': 'ohne generalizing', Proof: 'Beweis', 'Run': 'Ausführen', 'Inventory': 'Inventar', Tactics: 'Taktiken', Theorems: 'Sätze',
    'goal {i} of {n}': 'Ziel {i} von {n}', 'Lean is thinking …': 'Lean denkt …',
    'Lean did not take this line. The message says why. Change the line and send it again; the lines before stay.': 'Lean hat diese Zeile nicht angenommen. Die Meldung sagt, warum. Ändere die Zeile und schick sie noch einmal; die Zeilen davor bleiben.',
    'Your lemma {x} is now in your inventory.': 'Dein Lemma {x} ist jetzt in deinem Inventar.',
    'In Lean: {s}.': 'In Lean: {s}.',
    'Your lemmas {x} are now in your inventory.': 'Deine Lemmas {x} sind jetzt in deinem Inventar.',
    'The proof needs Lean: open the game with ?backend=… (the address of a bridge).': 'Der Beweis braucht Lean: Öffne das Spiel mit ?backend=… (der Adresse einer Bridge).',
    'Lean cannot be reached: {e}': 'Lean ist nicht erreichbar: {e}',
    'The game was updated on the server: please reload the page (↻ Reload on the map).': 'Das Spiel wurde auf dem Server erneuert: Bitte die Seite neu laden (↻ Neu laden auf der Karte).',
    '{x} is not unlocked yet.': '{x} ist noch nicht freigeschaltet.',
    '{x} is taken away in this level: it would give the answer away.': '{x} ist in diesem Level weggenommen: Es würde die Antwort verraten.',
    '{x} you have, but this level does not offer it: its inventory shows only what fits here.': '{x} hast du schon, aber dieses Level bietet es nicht an: Sein Inventar zeigt nur, was hier passt.',
    '{x} is not in your inventory.': '{x} ist nicht in deinem Inventar.',
    'This tactic is not in your inventory: {x}': 'Diese Taktik ist nicht in deinem Inventar: {x}',
    'a tactic, e.g. {t}': 'eine Taktik, z. B. {t}',
    
  })
  // Lean's messages, as the player sees the goals: short names, I for the unit interval; and in front of
  // the usual ones a sentence that says what to do
  // (is a hypothesis's type a statement, h : P {true} = Q {true}, or a kind of thing, P : Measure Bool,
  // f : Bool → Bool? A statement has a relation or a connective in it; ℝ≥0∞ and ℝ≥0 are names)
  // The parts of an assumption h : A ∧ B: h.1 and h.2, and further where a part is itself an ∧
  // (h.1.1 for (P ∧ Q) ∧ R, Hypergeometric); h : A ↔ B: h.1 and h.2 (its two directions)
  const topSplit = (t, op) => {
    t = t.trim()
    while (/^\(.*\)$/.test(t)) { let d = 0, ok = true; for (let i = 0; i < t.length - 1; i++) { if ('([{'.includes(t[i])) d++; else if (')]}'.includes(t[i])) d--; if (d === 0) { ok = false; break } } if (!ok) break; t = t.slice(1, -1).trim() }
    // (→ binds weaker than ∧ and ↔: A ∧ B → C is an implication, no parts)
    let d = 0
    for (let i = 0; i < t.length; i++) { if ('([{'.includes(t[i])) d++; else if (')]}'.includes(t[i])) d--; else if (d === 0 && /[∀∃λ]/.test(t[i])) break; else if (d === 0 && t[i] === '→') return null }
    d = 0
    for (let i = 0; i < t.length; i++) {
      if ('([{'.includes(t[i])) d++; else if (')]}'.includes(t[i])) d--
      else if (d === 0 && t[i] === op) return [t.slice(0, i).trim(), t.slice(i + 1).trim()]
      // (a binder, ∀ x ∈ l, … or ∃ x, …: everything after it belongs to it)
      else if (d === 0 && /[∀∃λ]/.test(t[i])) return null
    }
    return null
  }
  // (obtain: the patterns for an assumption ∃ x ∈ s, … or A ∧ B: a name for each point and each part,
  // ⟨x, hx, h⟩; and for a part that is an equation with a name on one side, rfl in its place, which puts
  // the other side for that name everywhere: obtain ⟨x, hx, rfl⟩ := hl, the user, as rw with its choices)
  // (a name not yet used, the first free one of `want`, else in ASCII with a number, h1, h2, …: a name
  // with a subscript, h₁, a mouse-only player could not tap, an agent who played it through)
  const freshIn = (used, ...want) => {
    let n = want.find(w => !used.has(w))
    if (n === undefined) { const base = want[0].replace(/[\d₀-₉']+$/, '') || 'h'; for (let k = 1; used.has(n = base + k); k++); }
    used.add(n); return n
  }
  // (a name that can be typed, and so tapped: h, h1, h₁, hx', not h✝ or a✝, which Lean hides)
  const usable = n => /^[\p{L}_][\p{L}\p{N}_'!?]*$/u.test(n) && !/^inst/.test(n)
  const obtainPatterns = (type, taken, own) => {
    const used = new Set(taken), names = [], bound = []
    const pick = (...want) => freshIn(used, ...want)
    let t = type.trim()
    // (an ∨: one case each, obtain h | h := h, the assumption's own name for both; an equation with a name
    // on one side also rfl, as in obtain rfl | hx := hx, the agent who played it through)
    const or = topSplit(t, '∨')
    if (or && !/^∃/.test(t)) {
      const n = own ?? pick('h'), local = new Set(taken)
      const isName = e => /^[^\s()⟨⟩\[\]{}.,]+$/.test(e.trim()) && local.has(e.trim())
      const parts = [or[0]]; for (let rest = or[1], q; rest !== null;) { q = topSplit(rest, '∨'); if (q) { parts.push(q[0]); rest = q[1] } else { parts.push(rest); rest = null } }
      const out = [parts.map(() => n).join(' | ')]
      parts.forEach((p, i) => { const eq = topSplit(p, '='); if (eq && (isName(eq[0]) || isName(eq[1]))) out.push(parts.map((_, j) => j === i ? 'rfl' : n).join(' | ')) })
      return out
    }
    for (let m; (m = /^∃\s*\(?([^,]*?)\)?\s*,\s*/.exec(t)); t = t.slice(m[0].length).trim()) {
      // (∃ δ > 0, …: δ and hδ, as for ∈; it gave ⟨δ, >, 0, h⟩, a playthrough 2026-12-30)
      const b = m[1].trim(), mem = /^(\S+)\s*(?:∈|∉|>|<|≥|≤|≠|⊆)/.exec(b)
      // (Lean's a_1 for a name taken: x, y, z read better)
      if (mem) { const x = /_\d+$/.test(mem[1]) ? pick('x', 'y', 'z', mem[1]) : pick(mem[1], mem[1] + "'"); bound.push(mem[1]); names.push({ name: x }, { name: pick('h' + x, 'h' + x + "'") }) }
      else for (const x of b.replace(/\s*:.*$/, '').split(/\s+/).filter(Boolean)) { bound.push(x); names.push({ name: pick(x, x + "'") }) }
    }
    const parts = []
    for (let rest = t, q; rest !== null;) { q = topSplit(rest, '∧'); if (q) { parts.push(q[0]); rest = q[1] } else { parts.push(rest); rest = null } }
    if (!names.length && parts.length < 2) return []
    const hs = parts.length === 1 ? [pick('h', 'h2', 'h3')] : parts.map((_, k) => pick(`h${k + 1}`, `h${k + 1}'`))
    parts.forEach((part, k) => names.push({ name: hs[k], part }))
    const local = new Set([...taken, ...bound])
    const isName = e => /^[^\s()⟨⟩\[\]{}.,]+$/.test(e.trim()) && local.has(e.trim())
    const pat = ns => `⟨${ns.join(', ')}⟩`
    const out = [pat(names.map(n => n.name))]
    names.forEach((n, i) => {
      const eq = n.part && topSplit(n.part, '=')
      if (eq && (isName(eq[0]) || isName(eq[1]))) out.push(pat(names.map((m, j) => j === i ? 'rfl' : m.name)))
    })
    return out
  }
  // (intro: the names for all that the goal lets intro take, at once: ∀ x ∈ s, takes x and hx; ∀ x y, or
  // ∀ (x : T), the points; A → B a fact h, then on in B; ¬A and a ≠ b a fact; and what intro unfolds by
  // itself: s.PairwiseDisjoint f takes a ha b hb hab, Function.Injective f a b h, s ⊆ t a ha; the user:
  // intro should take all it can)
  const introNames = (tgt, taken) => {
    const used = new Set(taken), names = []
    const pick = (...want) => freshIn(used, ...want)
    // (the first top-level position of a character, before any binder at the top)
    const top = (t, ch) => {
      let d = 0
      for (let i = 0; i < t.length; i++) {
        if ('([{⟨⦃'.includes(t[i])) d++; else if (')]}⟩⦄'.includes(t[i])) d--
        else if (d === 0 && t[i] === ch) return i
        else if (d === 0 && /[∀∃λ]/.test(t[i]) && i > 0) return -1
      }
      return -1
    }
    let t = tgt.trim()
    for (let k = 0; k < 12 && t; k++) {
      let m
      if ((m = /^∀\s*/.exec(t))) {
        const c = top(t, ',')
        if (c < 0) break
        const b = t.slice(m[0].length, c).trim(); t = t.slice(c + 1).trim()
        const mem = /^(.+?)\s*∈\s*(.+)$/.exec(b.replace(/^[(⦃{]\s*|\s*[)⦄}]$/g, ''))
        if (mem) for (const v of mem[1].split(/\s+/).filter(Boolean)) { const x = pick(v, v + "'"); names.push(x, pick('h' + x, 'h' + x + "'")) }
        else for (const grp of b.match(/[(⦃{][^)⦄}]*[)⦄}]|[^\s(⦃{]+/g) ?? []) {
          const vs = grp.replace(/^[(⦃{]|[)⦄}]$/g, '').replace(/\s*:.*$/, '').split(/\s+/).filter(Boolean)
          for (const v of vs) names.push(pick(v, v + "'"))
        }
        continue
      }
      // (also (↑{l ∈ … | …}).PairwiseDisjoint f, a set in brackets, an agent who played it through)
      if (/^\S*\.PairwiseDisjoint\b|^\(.*\)\.PairwiseDisjoint\b|^Set\.PairwiseDisjoint\b/.test(t)) {
        const a = pick('a', 'a1', 'a2'), b = pick('b', 'b1', 'b2')
        names.push(a, pick('h' + a), b, pick('h' + b), pick('hab', 'h' + a + b)); break
      }
      if (/^Function\.Injective\b/.test(t)) { names.push(pick('a', 'a1', 'a2'), pick('b', 'b1', 'b2'), pick('h', 'h2')); break }
      // (the other statements by name: what intro takes from their definition, Monotone l is ∀ a b, a ≤ b →
      // l a ≤ l b; plain intro h named the point h, the user 2026-12-26, Galois Connections)
      if (/^(Monotone|Antitone|StrictMono|StrictAnti)\b/.test(t)) { names.push(pick('a', 'a1', 'a2'), pick('b', 'b1', 'b2'), pick('h', 'hab', 'h2')); break }
      if (/^GaloisConnection\b/.test(t)) { names.push(pick('a', 'a1', 'a2'), pick('b', 'b1', 'b2')); break }
      if (/^Function\.(LeftInverse|RightInverse)\b/.test(t)) { names.push(pick('a', 'x', 'a1')); break }
      if (/^Function\.Surjective\b/.test(t)) { names.push(pick('b', 'y', 'b1')); break }
      // (an equivalence, A ↔ B, ↔ binding weaker than ⊆ and →: nothing more to take; f '' a ⊆ b ↔ … gave
      // intro a b x hx, which Lean refused, the user 2026-12-26, Galois Connections 7)
      if (top(t, '↔') > 0) break
      // (and at A ∧ B, A ∨ B: s = t → s ⊆ t ∧ t ⊆ s gave intro h a ha, the user 2026-12-26, Sets 9)
      if (top(t, '∧') > 0 || top(t, '∨') > 0) break
      const arrow = top(t, '→')
      if (arrow > 0) { names.push(pick('h', 'h2', 'h3', 'h4')); t = t.slice(arrow + 1).trim(); continue }
      if (/^¬/.test(t) || top(t, '≠') > 0) { names.push(pick('h', 'h2', 'h3', 'h4')); break }
      const sub = top(t, '⊆')
      if (sub > 0) { const a = pick('a', 'x', 'a1'); names.push(a, pick('h' + a)); break }
      break
    }
    return names
  }
  const projections = (n, type) => {
    const out = [n]
    const go = (name, t, depth) => {
      // (↔ binds weaker than ∧: A ↔ B ∧ C has the parts A and B ∧ C)
      const iff = depth === 0 ? topSplit(t, '↔') : null
      if (iff) { out.push(`${name}.1`, `${name}.2`); return }
      const p = topSplit(t, '∧')
      if (!p) return
      for (const [k, part] of p.entries()) { out.push(`${name}.${k + 1}`); if (depth < 2) go(`${name}.${k + 1}`, part, depth + 1) }
    }
    go(n, type, 0)
    return out
  }
  // (and a statement by its name, gc : GaloisConnection l u or h : Tendsto f l₁ l₂: rw [gc_def] at gc by
  // taps too; without it the choice had no `rw at gc`, the user 2026-12-26)
  const isFact = type => /[=≠≤≥<>↔∧∨¬∃∀∈∉⊆]|\bTrue\b|\bFalse\b|^IsProbabilityMeasure\b|\.Nodup\b|^(?:Filter\.)?(?:GaloisConnection|Monotone|Antitone|StrictMono|StrictAnti|MonotoneOn|AntitoneOn|Function\.(?:Injective|Surjective|Bijective|LeftInverse|RightInverse)|Tendsto|Continuous|ContinuousAt|ContinuousOn|IsLUB|IsGLB|IsLeast|IsGreatest|IsOpen|IsClosed|IsCompact|Odd|Even|Nat\.Prime|Prime)\b/.test(String(type).replace(/ℝ≥0∞?/g, '').trim())
  const leanText = m => m.replace(/MeasureTheory\.(?:Measure\.)?/g, '').replace(/ProbGame\./g, '').replace(/↑I/g, 'I')
  // Hovering over a part of a goal (or tapping it) shows what Lean knows about it, as in VS Code: its
  // type, its form with the implicit arguments, and the docstring of its constant. The bridge sends the
  // goals of the last step as tagged text with these hovers (`hovers` of /check, by the tactic
  // `game_hovers` of Lean/Rules.lean). `g` is the goal as the game has it (its text, cleaned); the
  // tagged text is used only where it gives the same text, else null (the goal as plain text).
  function hoverPre(g, info, i) {
    const goal = info?.goals?.[i], hovers = info?.hovers
    if (!goal || !hovers) return null
    const segs = []
    const walk = (c, tags) => {
      if (c == null) return
      if (c.text !== undefined) segs.push({ t: c.text, tags })
      else if (c.append) c.append.forEach(x => walk(x, tags))
      else if (c.tag) walk(c.tag[1], [...tags, c.tag[0]])
    }
    if (goal.case) segs.push({ t: `case ${goal.case}\n`, tags: [] })
    for (const h of goal.hyps) {
      segs.push({ t: `${h.names.join(' ')} : `, tags: [] }); walk(h.type, [])
      if (h.value) { segs.push({ t: ' := ', tags: [] }); walk(h.value, []) }
      segs.push({ t: '\n', tags: [] })
    }
    segs.push({ t: '⊢ ', tags: [] }); walk(goal.type, [])
    const raw = segs.map(x => x.t).join(''), shown = leanText(g), clean = leanText(cleanGoal(raw))
    // (a long assumption is broken over lines by Lean in other places in the tagged text, which prints
    // each type alone: the same text up to spaces and line breaks is enough, the tagged one is shown;
    // the user: no hovers in a goal with a long induction hypothesis)
    if (clean !== shown && clean.replace(/\s+/g, '') !== shown.replace(/\s+/g, '')) return null
    // (the game's cleaning only leaves out characters: which of raw stay)
    const keep = new Uint8Array(raw.length)
    for (let k = 0, j = 0; k < raw.length && j < clean.length; k++) if (raw[k] === clean[j]) { keep[k] = 1; j++ }
    const pre = el('pre', 'pg-hv-goal')
    const open = [{ node: pre, tag: null }]
    let at = 0
    for (const x of segs) {
      let common = 0
      while (common < x.tags.length && common + 1 < open.length && open[common + 1].tag === x.tags[common]) common++
      open.length = common + 1
      for (const t of x.tags.slice(common)) {
        const span = el('span', 'pg-hv'); span.dataset.h = t
        open[open.length - 1].node.append(span); open.push({ node: span, tag: t })
      }
      let text = ''
      for (const ch of x.t) { if (keep[at]) text += ch; at += ch.length }
      if (text) open[open.length - 1].node.append(text)
    }
    pre.hovers = hovers
    return pre
  }
  // Hovering over a name of the statement (the blue box) shows what hovering over it in the goal shows:
  // its type, its definition, its docstring, the user. The statement is the level's own text, not Lean's,
  // so its names are matched: each name (an identifier, or the variable before a dot, l of l.map) that is
  // a part of its own in the goal before the first line gets that part's hover.
  function hoverWords(stmt, info) {
    const goal = info?.goals?.[0], hovers = info?.hovers
    if (!goal || !hovers) return
    const tagOf = new Map()
    const walk = (c, tags) => {
      if (c == null) return
      if (c.text !== undefined) { const w = c.text.trim(); if (tags.length && /^[A-Za-z_][\w'.]*$/.test(w) && !tagOf.has(w)) tagOf.set(w, tags[tags.length - 1]) }
      else if (c.append) c.append.forEach(x => walk(x, tags))
      else if (c.tag) walk(c.tag[1], [...tags, c.tag[0]])
    }
    for (const h of goal.hyps) walk(h.type, [])
    walk(goal.type, [])
    // (a name that is no part of its own, only the head of one, hypergeometric of hypergeometric t f n: that part's hover)
    const textOf = c => c == null ? '' : c.text !== undefined ? c.text : c.append ? c.append.map(textOf).join('') : c.tag ? textOf(c.tag[1]) : ''
    const heads = c => {
      if (c == null || c.text !== undefined) return
      if (c.append) return c.append.forEach(heads)
      // (the inner parts first: the smallest part with that head wins, hypergeometric t f n, not the whole equation)
      if (c.tag) { heads(c.tag[1]); const m = /^\(?([A-Za-z_][\w'.]*)\s/.exec(textOf(c.tag[1])); if (m && !tagOf.has(m[1])) tagOf.set(m[1], c.tag[0]) }
    }
    for (const h of goal.hyps) heads(h.type)
    heads(goal.type)
    if (!tagOf.size) return
    const texts = [], tw = document.createTreeWalker(stmt, NodeFilter.SHOW_TEXT)
    for (let n; (n = tw.nextNode());) if (!n.parentElement.closest('.pg-gap, .pg-word')) texts.push(n)
    for (const n of texts) {
      const frag = document.createDocumentFragment(); let last = 0, hit = false
      for (const m of n.data.matchAll(/[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*/g)) {
        let w = m[0], tag = tagOf.get(w)
        if (tag === undefined) { w = m[0].split('.')[0]; tag = tagOf.get(w) }
        if (tag === undefined) continue
        frag.append(n.data.slice(last, m.index))
        const sp = el('span', 'pg-hv', w); sp.dataset.h = tag; frag.append(sp)
        last = m.index + w.length; hit = true
      }
      if (!hit) continue
      frag.append(n.data.slice(last)); n.replaceWith(frag)
    }
    stmt.classList.add('pg-hv-goal'); stmt.hovers = hovers
  }
  // the popup, one for the page
  let hoverPop = null, hoverAt = null
  function showHover(span) {
    const h = span.closest('.pg-hv-goal')?.hovers?.[Number(span.dataset.h)]
    if (!h) return hideHover()
    hoverPop ??= document.body.appendChild(el('div', 'pg-hover-pop'))
    hoverAt?.classList.remove('pg-hv-at')
    hoverAt = span; span.classList.add('pg-hv-at')
    hoverPop.replaceChildren()
    const head = el('div', 'pg-hover-head')
    head.append(el('code', '', leanText(h.expr ?? span.textContent)))
    if (h.type) head.append(el('span', 'pg-hover-type', ' : '), el('code', '', leanText(h.type)))
    hoverPop.append(head)
    if (h.doc) {
      const doc = el('div', 'pg-hover-doc')
      h.doc.split(/(`[^`]*`)/).forEach((part, k) => doc.append(k % 2 ? el('code', '', part.slice(1, -1)) : part))
      hoverPop.append(doc)
    }
    hoverPop.hidden = false
    const r = span.getBoundingClientRect(), w = Math.min(window.innerWidth - 16, 448)
    hoverPop.style.maxWidth = `${w}px`
    hoverPop.style.left = `${Math.max(8, Math.min(r.left, window.innerWidth - w - 8))}px`
    const below = r.bottom + 6, height = hoverPop.offsetHeight
    hoverPop.style.top = `${below + height < window.innerHeight - 8 ? below : Math.max(8, r.top - height - 6)}px`
  }
  function hideHover() {
    if (hoverPop) hoverPop.hidden = true
    hoverAt?.classList.remove('pg-hv-at'); hoverAt = null
  }
  // (with the mouse: after a moment over the part, as a tooltip)
  let hoverTimer = null
  document.addEventListener('pointerover', e => {
    if (e.pointerType !== 'mouse') return
    clearTimeout(hoverTimer)
    const span = e.target.closest?.('.pg-hv')
    if (span) hoverTimer = setTimeout(() => { if (span.isConnected && span.matches(':hover')) showHover(span) }, 300)
    else if (hoverAt) hideHover()
  })
  // (on a phone: tap a part; a tap elsewhere closes it)
  document.addEventListener('click', e => {
    const span = e.target.closest?.('.pg-hv')
    if (span && span !== hoverAt) showHover(span); else hideHover()
  })
  window.addEventListener('scroll', hideHover, { capture: true, passive: true })

  const ADVICE = [
    // (a rule about a distribution, for something not known to be one)
    [/failed to synthesize[\s\S]*IsProbabilityMeasure/, 'Lean does not know that this is a distribution: [IsProbabilityMeasure …] is missing.',
      'Lean weiß nicht, dass das eine Verteilung ist: [IsProbabilityMeasure …] fehlt.'],
    // (exact with a rule whose form the goal does not have: Lean finds nothing for its blank)
    [/typeclass instance problem is stuck/, 'The goal does not have the form of the rule: Lean finds nothing to put into its blanks.',
      'Das Ziel hat nicht die Form der Regel: Lean findet nichts für ihre Leerstellen.'],
    // (a gap filled with something of a wrong type: `begin`, the bridge's kind `statement`)
    [/^the statement: /, 'Filled like this, the statement has a part of a wrong type: Lean cannot even read it. Fill the gaps anew.',
      'So gefüllt hat die Aussage einen Teil vom falschen Typ: Lean kann sie nicht einmal lesen. Füll die Lücken neu.'],
    // (the left side may stand there after all, with a bound name in it: then that is the reason)
    // (only when the left side does stand in the goal, its blanks ?a anything: else it is simply not there)
    [{ test: m => {
      const g = /Did not find an occurrence of the pattern\s*([\s\S]*?)\s*in the target expression\s*([\s\S]*?)(?:\n\n|$)/.exec(m)
      if (!g || !/(\bdo(?:_rand)?\b|\bfun\b|∑)/.test(g[2])) return false
      const norm = t => t.replace(/\s+/g, ' ').trim()
      const pat = norm(g[1]).replace(/[.*+^${}()|[\]\\]/g, '\\$&').replace(/\?[\w'.₀-₉]+/g, '.+?')
      try { return new RegExp(pat).test(norm(g[2])) } catch { return true }
    } },
      'rw rewrites only parts without a bound name (the x in fun x => …, ∑ x, …, let x ← P). So rw may not see a part that stands there, such as !!x. simp_rw can rewrite there.',
      'rw schreibt nur Teile ohne gebundenen Namen um (das x in fun x => …, ∑ x, …, let x ← P). Deshalb sieht rw einen Teil nicht, auch wenn er dasteht, etwa !!x. simp_rw kann dort umschreiben.'],
    // (rw [Submodule.ne_bot_iff] at h with h : ¬I = ⊥ from by_cases: the rule has I ≠ ⊥, the same for Lean's exact,
    // not for rw, which looks at the signs, the user 2026-12-29)
    [{ test: m => /Did not find an occurrence of the pattern\s*[^\n]*≠[\s\S]*in the target expression[\s\S]*¬/.test(m) },
      'The rule has a ≠ b, the hypothesis ¬a = b: the same for Lean, but rw looks at the signs. Take the rule with .mp instead: (rule).mp h.',
      'Die Regel hat a ≠ b, die Annahme ¬a = b: für Lean dasselbe, aber rw schaut auf die Zeichen. Nimm die Regel stattdessen mit .mp: (Regel).mp h.'],
    [/Did not find an occurrence of the pattern/, 'The left side of the rule does not occur in the goal as it stands.',
      'Die linke Seite der Regel kommt im Ziel so nicht vor.'],
    [/motive is not type correct/, 'rw cannot rewrite here: another part of the goal depends on this one. simp_rw can rewrite there.', 'rw kann hier nicht umschreiben: Ein anderer Teil des Ziels hängt von diesem ab. simp_rw kann dort umschreiben.'],
    [/simp made no progress/, 'simp found nothing to rewrite.', 'simp hat nichts gefunden, was es umschreiben kann.'],
    [/must not contain free variables/, 'decide computes only statements without variables: split the variables first, with cases.', 'decide rechnet nur Aussagen ohne Variablen aus: Teile die Variablen erst auf, mit cases.'],
    [/Tactic `decide` proved that the proposition/, 'The statement is false, at least in one case.', 'Die Aussage ist falsch, mindestens in einem Fall.'],
    [/Tactic `rfl` failed/, 'The two sides are not the same, not even after computing.', 'Die beiden Seiten sind nicht gleich, auch nicht nach Ausrechnen.'],
    [/[Nn]o goals/, 'There is no goal left.', 'Es ist kein Ziel mehr übrig.'],
    [/Unknown (identifier|constant)/, 'Lean does not know this name.', 'Diesen Namen kennt Lean nicht.'],
    [/^(Lean cannot be reached|Lean ist nicht erreichbar)/, 'Lean cannot be reached just now (perhaps it is restarting). Send the line again in a moment.', 'Lean ist gerade nicht erreichbar (vielleicht startet es neu). Schick die Zeile gleich noch einmal.'],
    // (a review of 2026-12-11: `exact ne_top_of_le_one h` was "a typo?", while the argument a was missing:
    // only Lean's parse errors are typos; a rule with an argument too few or too many is said so)
    [/^Function expected/, 'The rule takes fewer arguments here: only those written in front of the colon in its statement (Show statements); Lean finds the others itself.',
      'Die Regel nimmt hier weniger Argumente: nur die, die in ihrer Aussage vor dem Doppelpunkt stehen (Aussagen zeigen); die anderen findet Lean selbst.'],
    [/Type mismatch[\s\S]*has type[\s\S]*→[\s\S]*but is expected to have type/, 'The rule still waits for an argument: its statement (Show statements) says which ones come in front, in which order.',
      'Die Regel wartet noch auf ein Argument: Ihre Aussage (Aussagen zeigen) sagt, welche vorne stehen, in welcher Reihenfolge.'],
    [/Application type mismatch|Type mismatch/, 'An argument does not fit where it stands: its statement (Show statements) says which arguments come in front, in which order.',
      'Ein Argument passt nicht an seine Stelle: Die Aussage der Regel (Aussagen zeigen) sagt, welche Argumente vorne stehen, in welcher Reihenfolge.'],
    // (have h2 := hf b 1 with hf : Function.Injective f, whose points are ⦃a₁ a₂⦄: Lean's "(kernel) declaration has
    // metavariables" said nothing, the user 2026-12-28)
    [/declaration has metavariables/, 'Lean cannot fill in everything in this line: an argument is missing, or one stands where Lean finds it itself. The statement of the rule (Show statements) says which arguments come in front.',
      'Lean kann in dieser Zeile nicht alles ausfüllen: Ein Argument fehlt, oder eines steht dort, wo Lean es selbst findet. Die Aussage der Regel (Aussagen zeigen) sagt, welche Argumente vorne stehen.'],
    // (rw [ha.1] with ha.1 : a ∈ T, the goal a ∈ T: Lean's "Invalid rewrite argument" said nothing, the user 2027-01-01)
    [/Invalid rewrite argument|equality or iff proof expected/, 'rw rewrites only with an equation (=) or an equivalence (↔). This term proves a statement itself: if that is the goal, exact closes it.',
      'rw schreibt nur mit einer Gleichung (=) oder einer Äquivalenz (↔) um. Dieser Term beweist selbst eine Aussage: Ist sie das Ziel, schließt exact es.'],
    // (a line ending where its term has not ended, apply or exact foo ≤: the bridge says so, a playthrough 2026-12-30)
    [/this line is not finished/, 'This line is not finished: something is missing at its end.', 'Diese Zeile ist nicht fertig: An ihrem Ende fehlt noch etwas.'],
    [/unexpected token|unexpected end of input|^expected /, 'Lean cannot read this line: a typo?', 'Lean kann diese Zeile nicht lesen: ein Tippfehler?'],
  ]
  const advice = m => { const a = ADVICE.find(([r]) => r.test(m)); return a ? (LANG === 'de' ? a[2] : a[1]) : '' }
  // (apply add_left_cancel (a := (-a)) before intro a, the goal ∀ a, …: "Lean does not know this name" said
  // nothing, the user 2026-12-29: the name is bound in the goal, not yet one of the player's)
  const bound = (m, goal) => {
    const n = /unknown identifier [`'‘]([^`'’]+)[`'’]/i.exec(m)?.[1]
    if (!n || /\./.test(n)) return ''
    const t = String(goal ?? '').split('⊢').slice(1).join('⊢').trim()
    const nm = n.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'), w = `(?<![\\p{L}\\p{N}_'])${nm}(?![\\p{L}\\p{N}_'])`
    if (new RegExp(`^∀\\s*[^,]*?${w}`, 'u').test(t)) return LANG === 'de'
      ? `${n} gibt es hier noch nicht: Im Ziel ist ${n} nur gebunden, durch ∀ ${n}. Erst intro ${n} macht es zu deinem.`
      : `There is no ${n} here yet: in the goal, ${n} is only bound, by ∀ ${n}. intro ${n} first makes it yours.`
    if (new RegExp(`(∀|∃!?|fun|λ|⋃|⋂|∑|∏)\\s*[^,=]*?${w}`, 'u').test(t)) return LANG === 'de'
      ? `${n} gibt es hier nicht: Im Ziel ist ${n} nur gebunden und steht nur innen, nicht als eigener Name.`
      : `There is no ${n} here: in the goal, ${n} is only bound and stands only inside, not as a name of its own.`
    return ''
  }
  Object.assign(DE, { 'What Lean says': 'Was Lean sagt' })

  // On a phone the proof is played without the keyboard (it would cover the screen): the input line is
  // put together by taps (inventory, names of the goal, ⌫), unless the player asks for the keyboard (⌨).
  const PHONE = () => matchMedia('(max-width: 700px)').matches
  const TOUCH = () => matchMedia('(pointer: coarse)').matches || PHONE()
  let KEYBOARD = false
  // (the input of a proof grows with its text: anew when the width changes)
  addEventListener('resize', () => document.querySelectorAll('.pg-proof-input textarea').forEach(i => { i.style.height = 'auto'; i.style.height = `${i.scrollHeight + i.offsetHeight - i.clientHeight}px` }))
  class Proof {
    constructor(level, onChange) {
      const root = level.root
      this.level = level; this.root = root; this.onChange = onChange
      // (the choice of a tapped theorem closes with Escape, and with a tap beside it)
      const close = () => { if (this.choice) { this.choice = null; this.render() } }
      document.addEventListener('keydown', e => { if (e.key === 'Escape') close() })
      // (a press on a choice that something else took, the user: "the choice stays open but is not taken,
      // sometimes": by its place, the choice all the same)
      document.addEventListener('pointerdown', e => {
        if (!this.choice || e.button !== 0 || e.target.closest?.('.pg-chip-pop')) return
        const hit = [...this.box.querySelectorAll('.pg-chip-pop .pg-chip-choice')].find(c => {
          const r = c.getBoundingClientRect(); return r.width && e.clientX >= r.left && e.clientX <= r.right && e.clientY >= r.top && e.clientY <= r.bottom
        })
        if (hit) { e.preventDefault(); e.stopPropagation(); hit.pgTap?.(e); return }
        if (!e.target.closest?.('.pg-chip, .pg-key, .pg-proof-input')) close()
      }, true)
      this.statement = root.dataset.proof; this.lemma = root.dataset.lemma
      // what this level may use, and what is new in it (ProbGame/Level.lean: from the levels before it)
      const names = a => { try { return new Set(JSON.parse(root.dataset[a] ?? '[]')) } catch { return new Set() } }
      this.root = root; this.group = root.dataset.group; this.world = root.dataset.world; this.inventory = names('inventory'); this.newHere = names('new')
      // (the theorems of this level only, if the level names them: the tactics: see available, the
      // theorems not needed here are left out, to keep the inventory short and to show the way)
      this.uses = root.dataset.uses ? new Set(root.dataset.uses.split(',').map(x => x.trim().replace(/^\+(?=.)/, '')).filter(Boolean)) : null
      // (`-rfl` in `uses`: the level takes this tactic away, so that the player rewrites; `+x`: shown as well, set by
      // hand, see INVENTORY.md)
      this.without = new Set([...(this.uses ?? [])].filter(x => /^-./.test(x)).map(x => x.slice(1)))
      this.context = root.dataset.proofContext ?? ''
      this.key = level.key + ':proof'
      this.lines = []
      try { this.lines = JSON.parse(localStorage.getItem(this.key) ?? '[]') } catch {}
      // Gaps: a part of the statement marked ⟦…⟧ is open; the player fills it first and then proves the
      // statement as filled. A wrong filling is no stop: its proof just never comes to an end.
      this.template = this.statement
      this.gapCount = (this.template.match(/⟦[^⟧]*⟧/g) ?? []).length
      this.fill = []
      try { this.fill = JSON.parse(localStorage.getItem(this.key + ':gaps') ?? '[]').slice(0, this.gapCount) } catch {}
      this.statement = this.filledStatement()
      this.goals = null; this.error = ''; this.busy = false; this.session = null
      this.box = el('section', 'pg-proof')
      this.box.hidden = true
      root.append(this.box)
    }

    get proved() { try { return localStorage.getItem(this.key + 'd') === '1' } catch { return false } }
    get canUndo() { return !this.busy && (this.lines.length > 0 || this.fill.length > 0) }
    get gapsOpen() { return this.fill.length < this.gapCount }
    // (a gap with a choice, ⟦!x ‖ x, !x, false⟧: what is meant, and what is offered)
    // (several gaps in one statement: each offers the same choices, in the same order, all of them)
    get gapChoices() {
      const gs = this.template.match(/⟦[^⟧]*⟧/g) ?? [], g = gs[this.fill.length]
      if (!g || !g.includes('‖')) return null
      const split = s => { const out = []; let d = 0, cur = ''; for (const ch of s) { if ('([{'.includes(ch)) d++; else if (')]}'.includes(ch)) d--; if (ch === ',' && d === 0) { out.push(cur); cur = '' } else cur += ch } out.push(cur); return out }
      const of = x => split(x.slice(1, -1).split('‖')[1]).map(c => c.trim()).filter(Boolean)
      return gs.every(x => x.includes('‖')) ? [...new Set(gs.flatMap(of))] : of(g)
    }
    // the statement with the gaps as filled (▢ where not yet)
    filledStatement() {
      let i = 0
      return this.template.replace(/⟦[^⟧]*⟧/g, () => { const f = this.fill[i++]; return f === undefined ? '▢' : /\s/.test(f) ? `(${f})` : f })
    }
    saveFill() { try { localStorage.setItem(this.key + ':gaps', JSON.stringify(this.fill)) } catch {} }
    // a filling that is not what is meant, with a sentence of the level for it: `:::hint (anchor := "wrong:a + b - a")`
    wrongHint() {
      const meant = (this.template.match(/⟦[^⟧]*⟧/g) ?? []).map(g => g.slice(1, -1).split('‖')[0].trim())
      for (const [k, f] of this.fill.entries()) {
        if (f === meant[k]) continue
        const h = [...this.root.querySelectorAll('.pg-hint')].find(h => h.dataset.at === `wrong:${f}`)
        if (h) return h
      }
      return null
    }
    // the gaps (from the k-th on) open again; the proof starts anew
    reopen(k = 0) {
      if (this.busy) return
      this.fill = this.fill.slice(0, k); this.saveFill()
      this.lines = []; try { localStorage.setItem(this.key, '[]') } catch {}
      this.session = null; this.goals = null; this.states = null; this.view = null; this.error = ''; this.failed = null; this.done = false
      this.statement = this.filledStatement(); this.render(); this.input?.focus({ preventScroll: true })
    }
    // the statement, when the board makes it (a circuit): a new one starts the proof anew
    setStatement(st) {
      if (st === this.statement) return
      this.statement = st; this.started = false; this.session = null; this.goals = null; this.states = null; this.view = null; this.error = ''
      if (!this.box.hidden) this.render()
    }
    status() {
      if (!BACKEND) return ''
      if (this.gapsOpen) return tr('Fill the gap ▢ in the statement first.')
      if (this.done) return tr('goals accomplished 🎉')
      if (this.busy) return tr('Lean is thinking …')
      if (this.error) return tr('Lean did not take the line: see why above the input.')
      if (!this.lines.length) return tr('Type a tactic, or tap one in the inventory.')
      const n = this.goals?.length ?? 0
      return n === 1 ? tr('One goal left.') : tr('{n} goals left.', { n })
    }
    // the inventory at this level: what was introduced up to here; the lemma of this level is not yet
    // (tactics: those kept always, once earned, and those that the levels of this world use; theorems
    // where the level needs them)
    available(item) {
      if (!item || !this.inventory.has(item.name)) return false
      if (item.kind === 'tactic' && this.without.has(item.name)) return false
      if (item.kind === 'tactic') return TACTICS_KEPT.has(item.name) || !this.worldTactics || this.worldTactics.has(item.name)
      if (this.without.has(item.name)) return false
      // (a training world: all that this world brought up to here, so the player picks what fits)
      if (TRAINING_WORLDS.has(this.world) && this.worldEarned.has(item.name)) return true
      // (ℝ≥0∞, the first of them: only that, the packages of its levels 1 and 7 and the lemmas proved here;
      // nothing that a level needs besides, so the inventory gives no solution away)
      if (TRAINING_STRICT.has(this.world)) return false
      if (WORLD_ALWAYS[this.world]?.has(item.name)) return true
      // (theorems: those that a solution of the level uses; every level lists its natural solutions)
      return !this.uses || this.uses.has(item.name)
    }
    // what the levels of this world brought up to this one: their new items, the lemmas of those before
    get worldEarned() {
      if (this._worldEarned) return this._worldEarned
      const s = new Set()
      for (const e of document.querySelectorAll('[data-world][data-new]')) {
        if (e.dataset.world !== this.world) continue
        // (data-new is a JSON list)
        let xs; try { xs = JSON.parse(e.dataset.new) } catch { xs = e.dataset.new.split(',') }
        for (const x of xs) if (x.trim()) s.add(x.trim())
        if (e === this.root) break
        for (const x of (e.dataset.lemma ?? '').split(',')) if (x.trim()) s.add(x.trim())
      }
      return this._worldEarned = s
    }
    isNew(item) { return this.newHere.has(item.name) }
    // the tactics that the levels of this world use (the page is the world): from the solutions
    // (`uses`, written by tests/uses.py) and the quizzes; none known, all earned ones
    get worldTactics() {
      if (this._worldTactics !== undefined) return this._worldTactics
      const tactics = INVENTORY.filter(i => i.kind === 'tactic').map(i => i.name), s = new Set()
      for (const e of document.querySelectorAll('[data-uses]')) for (const x of e.dataset.uses.split(',').map(x => x.trim().replace(/^\+(?=.)/, ''))) if (tactics.includes(x)) s.add(x)
      const esc = t => t.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')
      for (const e of document.querySelectorAll('[data-tactic]'))
        for (const t of tactics) if (t === '<;>' ? e.dataset.tactic.includes(t) : new RegExp(`(?<![\\w.'])${esc(t)}(?![\\w.'])`).test(e.dataset.tactic)) s.add(t)
      return this._worldTactics = s.size ? s : null
    }
    // where an item comes in: world 0 has an inventory of its own (`w0`), the other worlds share one (`at`)
    get worldB() { return this.group === 'bool' }
    // (the example of the empty input line: a rule this level has, not one of a later world; review 2026-12-19)
    example() {
      if (this.worldB || !this.available(INVENTORY.find(i => i.name === 'rw'))) return 'rfl'
      // (an equation without hypotheses: what rw takes as it stands)
      const eq = i => { const f = LEAN_SIGS[i.name] ?? '', k = topColon(f); return k > 0 && / = /.test(f.slice(k)) && !/[→↔∀]/.test(f.slice(k)) && !(explicitArgs(i.name) ?? []).some(a => a.prop) }
      const it = INVENTORY.find(i => (i.kind === 'rule' || i.kind === 'lemma') && /^[\w.']+$/.test(i.name) && eq(i) && this.available(i))
      return it ? `rw [${it.name}]` : 'rfl'
    }

    // shown once the board is solved, or when the player opens it before (tab ∀ Lean, the user)
    update() {
      const show = this.level.solved || this.root.classList.contains('pg-view-proof')
      if (show && this.box.hidden) { this.box.hidden = false; this.render() }
      else if (!show) this.box.hidden = true
      // Lean is asked only for the level shown
      if (show && !this.started && !this.root.hidden) { this.started = true; this.begin() }
      else if (show && this.session && !this.busy && !this.root.hidden && this.typesAt !== typesOn()) this.begin()
    }
    focus() { this.box.scrollIntoView({ behavior: 'smooth', block: 'start' }); setTimeout(() => this.input?.focus({ preventScroll: true }), 400) }

    post(path, body) { return leanPost(path, body) }
    async begin() {
      if (!BACKEND || this.gapsOpen) { this.render(); return }
      this.busy = true; this.render()
      try {
        const r = await this.post('/start', { context: this.context, statement: leanStatement(this.statement) })
        // (a gap filled with something of a wrong type: Lean cannot even read the statement)
        if (r.error?.kind === 'statement' && this.gapCount) {
          this.error = 'the statement: ' + r.error.message; this.goals = null
          track('line', this.root, { tac: `gaps: ${this.fill.join(' | ')}`.slice(0, 120), ok: false, msg: r.error.message.slice(0, 200) })
        }
        else if (r.error) { this.error = r.error.message; this.goals = null }
        else {
          this.session = r.session; this.typesAt = typesOn(); this.goals = r.state.goals.map(cleanGoal)
          // (what hovering over the names of the statement shows: the hovers of the goal before the
          // first line, asked once; see hoverWords)
          this.stmtHover = null
          if (typesHere()) try { const h0 = await this.post('/check', { session: this.session, proof: '', hovers: true }); this.stmtHover = h0.steps?.[h0.steps.length - 1]?.hovers ?? null } catch { this.stmtHover = null }
          await this.check(this.lines, true)
        }
      } catch (e) { this.error = tr('Lean cannot be reached: {e}', { e: e?.message ?? String(e) }) }
      this.busy = false; this.render()
    }
    // the rules of the game's simp in this level (see SIMP_ITEMS)
    simpRules() { return simpRulesOf(this.inventory, this.newHere, this.world) }
    // a line as Lean gets it: the game's simp as simp only with its rules
    // (in the worlds of NORM_WORLDS the game normalises after each line)
    toLean(line) {
      const l = simpToLean(line, this.simpRules())
      if (!NORM_WORLDS.has(this.world) || !l.trim()) return l
      const m = /^(\s*(?:·\s*)?)(.*)$/.exec(l)
      return `${m[1]}(${m[2]}) <;> ${NORM_WORLDS.get(this.world)}`
    }
    // Lean on the proof `lines`: on success they become the proof, else the error is shown
    async check(lines, quiet = false) {
      const sent = lines.map(l => this.toLean(l)).join('\n')
      let r = await this.post('/check', { session: this.session, proof: sent, hovers: typesHere() })
      // (Lean on the server has forgotten the proof, after a restart: start it anew and ask once more)
      if (r.error?.kind === 'session') {
        const s = await this.post('/start', { context: this.context, statement: leanStatement(this.statement) })
        if (s.error) { this.error = s.error.message; return false }
        this.session = s.session
        r = await this.post('/check', { session: this.session, proof: sent, hovers: typesHere() })
      }
      if (r.error) { this.error = r.error.message; return false }
      // (the goals of the last step with what hovering over their parts shows; see hoverPre)
      // (only when the line is taken: after a failed one the goals shown are those before it, and the hovers of the
      // failed step fit them not, so no hover worked any more, the user 2026-12-28)
      const hov = r.steps[r.steps.length - 1].hovers ?? null
      const bad = r.steps.flatMap(s => s.diags.filter(d => d.severity === 1).map(d => d.message.text))
      if (bad.length) {
        this.error = /And\.intro|Iff\.intro/.test(bad[0]) ? tr('constructor splits a goal A ∧ B or A ↔ B, and only such a goal.') : bad[0]
        // (restoring saved lines: keep those before the first that fails; step i is the state after line i - 1)
        if (quiet) {
          const i = r.steps.findIndex(st => st.diags.some(d => d.severity === 1)), k = Math.max(1, i < 0 ? r.steps.length : i)
          this.lines = lines.slice(0, k - 1); this.goals = r.steps[k - 1].goals.map(g => cleanGoal(g.goal.text))
          this.hoverInfo = r.steps[k - 1].hovers ?? null
          this.states = r.steps.slice(0, k).map(st => st.goals.map(g => cleanGoal(g.goal.text)))
        }
        return false
      }
      this.lines = lines; this.error = ''
      this.hoverInfo = hov
      this.goals = r.steps[r.steps.length - 1].goals.map(g => cleanGoal(g.goal.text))
      // (the goals after each line, for the steps of the proof: states[0] before the first line)
      this.states = r.steps.map(st => st.goals.map(g => cleanGoal(g.goal.text)))
      if (this.view >= this.states.length - 1) this.view = null
      try { localStorage.setItem(this.key, JSON.stringify(lines)) } catch {}
      if (r.completed && !this.proved) {
        try { localStorage.setItem(this.key + 'd', '1') } catch {}
        this.onChange?.()
      }
      // (the end of the game, the last level of the last world with its closing text: a big 🎉 on the
      // screen, the user 2026-12-19)
      if (r.completed && !this.done && !quiet && this.world === FINAL_WORLD && this.root.querySelector(':scope > .pg-text > .pg-hint[data-at="solved"]')) {
        const party = el('div', 'pg-party', '🎉'); party.setAttribute('aria-hidden', 'true')
        document.body.append(party); setTimeout(() => party.remove(), 3200)
      }
      this.done = r.completed
      return true
    }

    // the game's rules for a line: only tactics and theorems of the inventory
    refuse(line) {
      const local = new Set((this.goals ?? []).join('\n').split('\n').flatMap(l => (/^([^⊢:][^:]*?) :/.exec(l.trim())?.[1] ?? '').split(/\s+/)).filter(Boolean))
      if (/sorry|\?|MeasureTheory|ProbGame\./.test(line)) return tr('{x} is not in your inventory.', { x: line })
      // (one tactic a line: what stands after `;` or `<|>`, or in a term after `by`, would reach Lean
      // without being checked against the inventory)
      if (/\n|(?<!<);(?!>)|<\|>|\bby\b/.test(line)) return tr('One tactic a line, from your inventory: no ";", no "<|>", no "by".')
      const parts = line.split('<;>')
      if (parts.length > 1 && !this.available(INVENTORY.find(i => i.name === '<;>'))) return tr('This tactic is not in your inventory: {x}', { x: '<;>' })
      for (let t of parts) {
        t = t.trim()
        const tac = TACTIC_HEAD().exec(t)?.[1]
        const item = INVENTORY.find(i => i.name === tac)
        if (!item || !this.available(item)) return tr('This tactic is not in your inventory: {x}', { x: t.split(/\s/)[0] || t })
        // (the game's simp: `simp`, `simp [rules]`, each also `at h`; in no other form, as with options,
        // which would be Lean's own simp)
        if (tac === 'simp' && !/^simp(\s*\[.*\])?(\s+at\s+[^\[\]()]+)?$/.test(t)) return tr('This tactic is not in your inventory: {x}', { x: t })
        // the rules: in brackets, or the term of `exact` and `apply`, with its arguments
        const inside = tac === 'apply' || tac === 'exact' ? t.slice(5).trim() : /\[(.*)\]/.exec(t)?.[1]
        if ((tac === 'rw' || tac === 'simp_rw') && inside === undefined) return tr('This tactic is not in your inventory: {x}', { x: t })
        // each rule: its name is in the inventory (or a hypothesis of the goal, as ih), and so are the
        // names in its arguments
        const term = tac === 'apply' || tac === 'exact'
        for (const arg of (term ? [inside ?? ''] : (inside ?? '').split(',')).map(a => a.replace('←', '').trim()).filter(Boolean)) {
          // (`[t + f]_c.length`, the game's falling factorial: `_c` is no name)
          const ids = arg.replace(/\]_/g, '] ').match(/[A-Za-z_][\w.']*/g) ?? []
          // (the names a `fun` in the argument binds: its own, `fun s => (s.toLeft, s.toRight)`)
          // (and the name of a set {a | f a = 1}, {x : α | …}: Subgroups 8 by constructor, the user 2026-12-28)
          const bound = new Set([...[...arg.matchAll(/\bfun\s+([^=:]+?)\s*(?::[^=]*)?=>/g)].flatMap(m => m[1].replace(/[()]/g, ' ').trim().split(/\s+/)),
            ...[...arg.matchAll(/\{\s*([\p{L}_][\p{L}\p{N}_']*)\s*(?::[^|{}]*)?\|/gu)].map(m => m[1])])
          // (and those of {a ∈ S | a.isLeft = b}, ∑ a ∈ S, ∀ a, ∃ a: the game's own choice mul_comm (#{a ∈ … | a.isLeft = b})
          // was refused, "a.isLeft is not in your inventory", a bot 2026-12-19)
          for (const m of arg.matchAll(/(?:\{|[∑∏∀∃]\s*)([A-Za-z_][\w']*)\s*(?=∈|\||:|,)/g)) bound.add(m[1])
          for (const [k, id] of ids.entries()) {
            let it = INVENTORY.find(i => i.name === id)
            // (`Nat.cast_ne_zero.mpr`, `h.trans`: a theorem of the inventory, with what Lean's dot makes of it)
            for (let ps = id.split('.'), j = ps.length - 1; !it && j > 0; j--) it = INVENTORY.find(i => i.name === ps.slice(0, j).join('.') && i.kind !== 'tactic')
            const name = it ? it.name : id
            // (a review of 2026-12-11: "Ber_apply_true is in the inventory, but locked; Fintype.sum_bool
            // locked later, though one had it before": each level shows only what fits it, said so)
            if (it && it.kind !== 'tactic' && !this.available(it)) return tr(this.without.has(name) ? '{x} is taken away in this level: it would give the answer away.'
              : this.inventory.has(name) ? '{x} you have, but this level does not offer it: its inventory shows only what fits here.' : '{x} is not unlocked yet.', { x: name })
            // (`x.toNat` with a local x is the player's own: the name before the first dot counts)
            if (!it && !local.has(id) && !local.has(id.split('.')[0]) && !bound.has(id.split('.')[0]) && id !== '_' && (k === 0 || /[._]/.test(id))) return tr('{x} is not in your inventory.', { x: id })
          }
        }
      }
      return null
    }

    // the choices for the open gap: a bubble right under the statement, its tip at the gap ▢
    gapPop() {
      const pop = el('div', 'pg-gap-pop'), row = el('div', 'pg-gap-pop-choices')
      for (const c of this.gapChoices) {
        const b = el('button', 'pg-chip pg-gap-choice', c); b.type = 'button'; b.disabled = this.busy
        onTap(b, () => { if (!this.busy) { this.input.value = c; this.run() } })
        row.append(b)
      }
      // (without a note that a wrong choice leaves the proof without an end: the user, 2026-12-16)
      pop.append(el('div', 'pg-gap-pop-head', tr('What belongs in the gap ▢?')), row)
      // (the tip under the gap: placed once the page is laid out)
      requestAnimationFrame(() => {
        const g = this.box?.querySelector('.pg-gap-now'), r = pop.getBoundingClientRect()
        if (!g || !r.width) return
        const gr = g.getBoundingClientRect()
        pop.style.setProperty('--tail-x', `${Math.min(Math.max(gr.left + gr.width / 2 - r.left, 18), r.width - 18)}px`)
      })
      return pop
    }
    gapFirst(v) {
      this.error = tr('First, fill in the gaps in the statement.'); this.failed = v || null
      this.input.value = this.typed = ''; this.choice = null; this.render()
    }
    async run() {
      // (a gap open: the input fills it; with the last one Lean starts on the statement as filled)
      if (this.gapsOpen) {
        const v = this.input.value.trim()
        if (!v || this.busy) return
        // (a line of the proof while a gap is open: not yet, the statement first)
        if (this.gapChoices ? !this.gapChoices.includes(v) : INVENTORY.some(i => i.kind === 'tactic' && i.name === v.split(/[\s\[]/)[0])) return this.gapFirst(v)
        this.fill.push(v); this.saveFill(); this.typed = ''; this.choice = null; this.error = ''; this.failed = null
        this.statement = this.filledStatement()
        if (this.gapsOpen) { this.render(); this.input?.focus({ preventScroll: true }); return }
        this.lines = []; this.session = null; this.goals = null; this.states = null; this.error = ''
        await this.begin(); this.input?.focus({ preventScroll: true })
        return
      }
      let line = unabbrev(this.input.value, true).trim()
      // (rw [a, b — the bracket closed)
      const open = (line.match(/\[/g) ?? []).length - (line.match(/\]/g) ?? []).length
      if (open > 0) line += ']'.repeat(open)
      this.choice = null
      if (!line || this.busy) return
      // (no proof on the server, as Lean could not be reached: try again, and say so when it fails)
      if (!this.session) {
        if (!BACKEND) return
        await this.begin()
        if (!this.session) { this.failed = line; this.error ||= tr('Lean cannot be reached: {e}', { e: '' }); this.render(); return }
      }
      const no = this.refuse(line)
      // (a line that is refused, or that Lean does not take, leaves the input: it is shown with the error)
      this.failed = null
      if (no) { this.error = no; this.failed = line; this.typed = ''; this.render(); track('line', this.root, { tac: line.slice(0, 120), ok: false, msg: no.slice(0, 200) }); return }
      this.busy = true; this.render()
      let ok = false
      let reached = true
      const before = this.goals?.length ?? 0
      try { ok = await this.check([...this.lines, line]); if (!ok) this.failed = line; this.typed = '' } catch (e) { reached = false; this.error = tr('Lean cannot be reached: {e}', { e: e?.message ?? String(e) }) }
      if (reached) track('line', this.root, { tac: line.slice(0, 120), ok, ...(ok ? {} : { msg: String(this.error).slice(0, 200) }) })
      this.busy = false; this.render(); this.input?.focus({ preventScroll: true }); this.reveal()
      // (a goal closed and others still open: said for a moment over the goals, the user; the whole
      // proof done has its own message)
      if (ok && !this.done && this.goals && this.goals.length < before) this.toast(tr('✓ goal closed, {n} left', { n: this.goals.length }))
      // (a tip that comes in between, after a line with this tactic: `:::hint (anchor := "after:cases")`)
      if (ok) this.onLine?.(line)
      // (the first line Lean does not take, in the whole game: one tip at its message)
      if (reached && !ok) this.firstRed()
    }
    // a short message over the goals (or in the middle of the screen when they are not in view)
    toast(text) {
      const t = document.body.appendChild(el('div', 'pg-toast', text))
      const r = this.box?.querySelector('.pg-goals')?.getBoundingClientRect()
      if (r && r.width && r.top >= 0 && r.top < window.innerHeight - 40) { t.style.left = `${r.left + r.width / 2}px`; t.style.top = `${r.top + Math.min(r.height / 2, 60)}px` }
      setTimeout(() => t.classList.add('pg-toast-out'), 1300)
      setTimeout(() => t.remove(), 1900)
    }
    firstRed() {
      try { if (localStorage.getItem('pg:tips') === 'off' || localStorage.getItem('pg:first-red')) return; localStorage.setItem('pg:first-red', '1') } catch { return }
      tipBox(tr('Tip'), [{ nodes: [el('p', '', tr('Lean did not take this line. The message says why. Change the line and send it again; the lines before stay.'))], anchor: () => this.box.querySelector('.pg-proof-error') }])
    }
    async back() {
      if (!this.lines.length && this.fill.length) return this.reopen(this.fill.length - 1)
      if (this.busy || !this.lines.length) return
      this.busy = true; this.render()
      try { await this.check(this.lines.slice(0, -1)) } catch (e) { this.error = tr('Lean cannot be reached: {e}', { e: e?.message ?? String(e) }) }
      this.done = false
      this.busy = false; this.render()
    }
    // the proof from line k on removed (✕ at the line), and the input empty
    async cut(k) {
      if (this.busy || k < 1 || k > this.lines.length) return
      this.busy = true; this.error = ''; this.failed = null; this.choice = null; this.view = null; this.typed = ''; this.render()
      try { await this.check(this.lines.slice(0, k - 1)) } catch (e) { this.error = tr('Lean cannot be reached: {e}', { e: e?.message ?? String(e) }) }
      this.done = false
      this.busy = false; this.render(); this.input?.focus({ preventScroll: true }); this.reveal()
    }
    atStart() { return !this.lines.length && !this.error && !this.failed && !this.done }
    // (the goals now and the input in view, below the steps that grow)
    reveal() { const m = this.box.querySelector('.pg-proof-scroll'); if (m) m.scrollTop = this.atStart() ? 0 : m.scrollHeight }
    // The steps of the proof, as in the Natural Number Game: each line with the goal after it (the
    // goal only, folded; a tap shows the whole state there). Each line is indented as in Lean: after a
    // line that splits the goal (cases), the lines on each new goal one step further in, the first of
    // each with ·, and with its case. A line that closes a goal while others are left says so.
    steps() {
      const st = this.states ?? [], out = []
      let open = (st[0] ?? []).map(() => ({ depth: 0, fresh: false }))
      this.lines.forEach((line, j) => {
        const before = st[j] ?? [], after = st[j + 1] ?? [], g = open[0] ?? { depth: 0, fresh: false }
        const m = Math.max(0, after.length - before.length + 1)
        const kids = Array.from({ length: m }, () => ({ depth: m > 1 ? g.depth + 1 : g.depth, fresh: m > 1 }))
        const tag = /^case\s+(\S+)/.exec(before[0] ?? '')?.[1]
        out.push({ k: j + 1, line, depth: g.depth, bullet: g.fresh, tag: before.length > 1 || g.depth ? tag : null,
          of: before.length > 1 ? before.length : 0, before: before.length, after: after.length })
        open = [...kids, ...open.slice(1)]
        if (open.length !== after.length) open = after.map((_, i) => open[i] ?? { depth: 0, fresh: false })
      })
      return out
    }
    async restart() {
      // (with gaps: they open again, the statement is the player's)
      if (this.gapCount) return this.reopen(0)
      if (this.busy || !this.lines.length) return
      this.busy = true; this.error = ''; this.typed = ''; this.render()
      try { await this.check([]) } catch (e) { this.error = tr('Lean cannot be reached: {e}', { e: e?.message ?? String(e) }) }
      this.done = false
      this.busy = false; this.render(); this.input?.focus({ preventScroll: true })
    }
    // the names in the goal now, with their types (`x y : Bool` gives x and y)
    vars() {
      const out = []
      // (a long hypothesis goes on over indented lines, `ih :` alone on the first: its type is all of them)
      let last = []
      for (const l of String(this.goals?.[0] ?? '').split('\n')) {
        if (/^\s*⊢/.test(l)) break
        if (/^\s/.test(l) && last.length) { for (const v of last) v.type = `${v.type} ${l.trim()}`.trim(); continue }
        const m = /^\s*([^:⊢]+?)\s*:\s*(.*)$/.exec(l)
        last = []
        if (m && !/^case\b/.test(l)) for (const n of m[1].split(/\s+/)) if (n) { const v = { name: n, type: m[2].trim() }; out.push(v); last.push(v) }
      }
      return out
    }
    // a name not yet taken in the goal
    fresh(...want) { return freshIn(new Set(this.vars().map(v => v.name)), ...want) }
    // a line put together by taps, into the input (it runs with Run or Enter, as a typed one):
    // after `t <;>` it goes on that line, else it takes the place of what is there
    // (`base`: the line before the tap, `cases f true <;> `, kept over a choice in two steps)
    put(text, base) {
      const v = (this.input?.value ?? '')
      this.choice = null; this.caret = null
      this.input.value = this.typed = (base ?? (/<;>\s*$/.test(v) ? v.replace(/\s*$/, ' ') : '')) + text
      this.render(); this.input?.focus({ preventScroll: true })
      // (a tactic that needs nothing more, rfl, decide, ring, simp, push_cast: it runs right away)
      if (/^(rfl|decide|ring|simp|push_cast)$/.test(text) || /^simp at \S+$/.test(text)) this.run()
    }
    // (a tactic with nothing to work on here: said so, nothing in the input)
    nothing(text) { this.choice = null; this.error = text; this.render() }
    // a tapped tactic into the input: whole when it needs nothing more, with a choice when it needs a
    // name (cases x or cases y), else its start (rw [, apply …) for the rules to come
    tapTactic(it) {
      const v = this.input?.value ?? ''; this.caret = null
      // (several: a bubble at the chip with what to choose, `x` `y`; one: no question)
      const ask = (options, label = o => o) => { if (options.length === 1) return this.put(options[0]); this.choice = { from: it.name, options: options.map(o => ({ text: o, label: label(o) })) }; this.render() }
      switch (it.name) {
        case '<;>': this.input.value = this.typed = v.replace(/\s*$/, '') + ' <;> '; this.choice = null; this.render(); this.input.focus({ preventScroll: true }); return
        case 'cases': {
          // (the Bool and ℕ variables and the assumptions to split, always: with a number in the goal the
          // assumptions were missing, an agent who played it through; an assumption A ∨ B as obtain h | h := h,
          // since cases would leave both cases with a hidden name h✝)
          const vs = this.vars().filter(x => usable(x.name)), b = vs.filter(x => /^(Bool|ℕ|Nat)$/.test(x.type))
          const ob = INVENTORY.find(i => i.name === 'obtain'), hasObtain = ob && this.available(ob)
          // (an assumption cases can split: ∨, ∧, ↔, ∃, an equation, x ∈ [], False; not x ∈ S for a Finset)
          const flat = t => t.replace(/\([^()]*\)/g, '()')
          const facts = vs.filter(x => isFact(x.type) && !/^[∀¬]/.test(x.type.trim()) && !/[→≠]/.test(flat(x.type)) && /[∨∧↔∃]|(?<![≤≥<>!])=|∈ \[\]|^False$/.test(flat(x.type)))
          // (and ∧, ∃ the same way, with names: cases left names hidden, left✝ right✝, a bot 2026-12-19)
          const split = x => { const ps = hasObtain && !/↔/.test(flat(x.type)) ? obtainPatterns(x.type, vs.map(v => v.name), x.name) : []; return ps.length ? `obtain ${ps[0]} := ${x.name}` : `cases ${x.name}` }
          // (a number n: 0 and n + 1 with the name n, obtain _ | n := n; cases n leaves n✝, a bot 2026-12-19)
          const pick = [...b.map(x => /^(ℕ|Nat)$/.test(x.type) && hasObtain ? `obtain _ | ${x.name} := ${x.name}` : `cases ${x.name}`), ...facts.map(split)]
          // (a map f : Bool → …: its value at a point is a Bool too, `cases f true`; first f, then the point)
          const fs = vs.filter(x => /^Bool → Bool$/.test(x.type)).map(x => ({ text: `cases ${x.name}`, label: x.name,
            next: ['true', 'false'].map(v => ({ text: `cases ${x.name} ${v}`, label: v })) }))
          if (fs.length) { this.choice = { from: it.name, options: [...pick.map(o => ({ text: o, label: o.startsWith('obtain ') ? o : o.replace(/^cases /, '') })), ...fs] }; return this.render() }
          const lab = o => o.startsWith('obtain ') ? o : o.replace(/^cases /, '')
          // (a name in the input first, with its key, then the chip: that one, without a question; a player
          // who tapped n and then cases, 2026-12-19)
          const typed = pick.find(o => o === `cases ${v.trim()}` || (v.trim() && o.endsWith(` := ${v.trim()}`)))
          if (typed) return this.put(typed)
          return pick.length ? ask(pick, lab) : this.nothing(tr('No variable in this goal to split with cases.'))
        }
        case "induction'": {
          // (over a number n: 0 and n + 1; over a list l: [] and y :: l, a new name y for the entry in front)
          // (and for a number, with the other numbers of the goal let free: generalizing k, so that ih holds
          // for every k, the user)
          // (generalizing: each other number alone, and all of them at once, generalizing w b; for a list
          // too, induction' l with y l ih generalizing w b, the agent who played it through)
          // (and what else can be let free: a Finset S, as the urn in noRepSequence_mass, Hypergeometric)
          const nats = this.vars().filter(x => /^(ℕ|Nat)$/.test(x.type)).map(x => x.name)
          const free = this.vars().filter(x => /^(ℕ|Nat)$|^(Finset|Set|List)\b/.test(x.type)).map(x => x.name)
          const gens = others => [...others.map(y => [y]), ...(others.length > 1 ? [others] : [])]
          // (not the variable itself, nor what its type depends on: l : List (urn t f) cannot be let free of
          // t and f, "target depends on it", the user)
          const typeOf = x => this.vars().find(v => v.name === x)?.type ?? ''
          const with_ = (base, x) => [base, ...gens(free.filter(y => y !== x && !new RegExp(`(?<![\\w.'])${y}(?![\\w'])`).test(typeOf(x)))).map(g => `${base} generalizing ${g.join(' ')}`)]
          // (in two steps, so that the bubble stays short: first the variable, then without or with
          // generalizing; a single variable: only the second step, the user)
          const bases = [...nats.map(x => [x, `induction' ${x} with ${x} ih`]),
            ...this.vars().filter(x => /^List\b/.test(x.type)).map(x => [x.name, `induction' ${x.name} with ${this.fresh('y', 'a', 'b')} ${x.name} ih`])]
          if (!bases.length) return this.nothing(tr('No natural number or list in this goal for induction.'))
          // (a name in the input first, then the chip: only that one, as in cases)
          { const b = bases.find(([x]) => x === v.trim()); if (b) { this.input.value = this.typed = ''; bases.splice(0, bases.length, b) } }
          const second = ([x, base]) => with_(base, x).map(o => ({ text: o, label: o === base ? tr('without generalizing') : o.slice(base.length + 1) }))
          if (bases.length === 1) { const opts = second(bases[0]); if (opts.length === 1) return this.put(opts[0].text); this.choice = { from: it.name, options: opts }; return this.render() }
          this.choice = { from: it.name, options: bases.map(b => { const opts = second(b); return opts.length > 1 ? { label: b[0], text: b[1], next: opts } : { label: b[0], text: b[1] } }) }
          return this.render()
        }
        case 'obtain': {
          // (the assumptions to take apart, ∃ … or A ∧ B; the pattern from its type, the player chooses
          // with or without rfl; several assumptions: first which, then the pattern)
          const vs = this.vars(), taken = vs.map(v => v.name)
          const hyps = vs.filter(v => usable(v.name)).map(v => ({ v, pats: obtainPatterns(v.type, taken, v.name) })).filter(x => x.pats.length)
          if (!hyps.length) return this.nothing(tr('No assumption ∃ …, A ∧ B or A ∨ B to take apart.'))
          // (the user: say which assumption; each choice is the whole line, obtain ⟨…⟩ := hl, and with several
          // assumptions the first step shows each with its type)
          const opts = ({ v, pats }) => pats.map(q => ({ text: `obtain ${q} := ${v.name}`, label: `obtain ${q} := ${v.name}` }))
          const short = t => t.length > 34 ? t.slice(0, 32) + ' …' : t
          if (hyps.length === 1) { const o = opts(hyps[0]); if (o.length === 1) return this.put(o[0].text); this.choice = { from: it.name, options: o }; return this.render() }
          this.choice = { from: it.name, options: hyps.map(h => { const o = opts(h), label = `${h.v.name} : ${short(h.v.type)}`; return o.length > 1 ? { label, text: o[0].text, next: o } : { label, text: o[0].text } }) }
          return this.render()
        }
        case 'decide': return this.put('decide')
        case 'revert': {
          // (all the names of the goal, in their order: the player may take some away)
          const ns = this.vars().map(x => x.name).filter(usable)
          return ns.length ? this.put(`revert ${ns.join(' ')}`) : this.nothing(tr('No variable in this goal to revert.'))
        }
        case 'ext': return this.put(`ext ${this.fresh('x', 'b', 'y')}`)
        case 'exact': return this.put('exact ')
        case 'intro': {
          // (all that intro can take from the goal, named after it; nothing known: a fact h)
          const goal = String(this.goals?.[0] ?? ''), tgt = goal.slice(goal.indexOf('⊢') + 1).trim()
          const ns = introNames(tgt, this.vars().map(v => v.name))
          return this.put(`intro ${ns.length ? ns.join(' ') : this.fresh('h', 'h2', 'h3')}`)
        }
        case 'rw': return this.put('rw [')
        case 'simp_rw': return this.put('simp_rw [')
        // (simp on the goal, or on an assumption that is a statement, `simp at h`: one choice each, as
        // for a theorem with rw at h; typed, simp at h always went, the user 2026-12-14)
        case 'simp': {
          const facts = this.vars().filter(f => usable(f.name) && isFact(f.type))
          return ask(['simp', ...facts.map(f => `simp at ${f.name}`)])
        }
        case 'apply': return this.put('apply ')
        default: return this.put(it.insert.trim())
      }
    }
    // A tapped rule. In open brackets (rw [, simp_rw [, simp [): right after [ or ←, after a comma
    // with a space, after a space (␣: an argument of the rule before) right there, else as the next rule
    // with a comma. After apply or exact: there, or as an argument. After rw [a]: into its brackets.
    // Else it starts a line: with which tactic, the player chooses (a bubble at the rule: rw, simp_rw,
    // apply, exact, those of the inventory), since that is what is to be learnt; with rw alone, rw [rule].
    // (the distributions a theorem with a distribution as its first argument can be about: those of the
    // context, P, f true and f false of a kernel f, and the trials of the goal, (Ber p); Lean cannot guess
    // it from `1` in `rw [← mass_total]`. Not for prob_bool and its like: the goal IsProbabilityMeasure …
    // says which, the user)
    measures() {
      const goal = String(this.goals?.[0] ?? ''), i = goal.indexOf('⊢')
      const vs = this.vars().filter(x => /^Measure\b/.test(x.type)).map(x => x.name)
      // (a kernel f : Bool → Measure Bool: its two measures, f true and f false)
      for (const x of this.vars()) if (/^Bool → Measure\b/.test(x.type)) vs.push(`(${x.name} true)`, `(${x.name} false)`)
      const cs = [...(i < 0 ? '' : goal.slice(i)).matchAll(/\bBer (\w+|\([^()]*\))/g)].map(m => `(Ber ${m[1]})`)
      return [...new Set([...vs, ...cs])]
    }
    // (a rule whose argument the rewrite cannot find on the side it starts from, rw [← add_symm_eq_one]:
    // the 1 has no p, and Lean leaves a hole ?m in the goal; the rule with the names of the goal of that
    // type, add_symm_eq_one p, the arguments it can find as _, the user; null when nothing is missing)
    fills(name, back) {
      const full = LEAN_SIGS[name], args = explicitArgs(name)
      if (!full || !args?.length) return null
      const s = full.replace(/^theorem\s+\S+\s*/, ''), k = topColon(s)
      if (k < 0) return null
      const body = s.slice(k + 3), eq = topSplit(body, '=') ?? topSplit(body, '↔')
      if (!eq) return null
      // (`[n]_k`: the k after `]_` is there too, the user, Hypergeometric 23)
      const from = (back ? eq[1] : eq[0]).replace(/\]_/g, '] ')
      const word = x => new RegExp(`(?<![\\w'.₀-₉])${x.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}(?![\\w'₀-₉])`)
      const missing = a => !a.prop && !word(a.name).test(from)
      const last = args.reduce((j, a, i) => missing(a) ? i : j, -1)
      if (last < 0) return null
      const norm = t => t.replace(/\bENNReal\b/g, 'ℝ≥0∞').replace(/\bNat\b/g, 'ℕ').replace(/^↑/, '').trim()
      const vs = this.vars()
      let combos = [[]]
      for (const a of args.slice(0, last + 1)) {
        if (!missing(a)) { combos = combos.map(c => [...c, '_']); continue }
        const c = vs.filter(x => usable(x.name) && norm(x.type) === norm(a.type)).map(x => x.name)
        if (!c.length) return null
        combos = combos.flatMap(x => c.map(y => [...x, y])).slice(0, 6)
      }
      return combos.map(c => `${name} ${c.join(' ')}`)
    }
    tapRule(it) {
      const v = this.input?.value ?? '', n = it.name, t = v.replace(/\s+$/, '')
      // (the caret inside the line, as in the brackets of an argument (Nat.le_add_right k ▏)): the name there)
      // (only a name of the goal, ih hl' hx: a rule of the inventory goes on at the end, rw [… (…), next])
      // (and any rule when the caret stands in open parentheses, rw [foo (▏)], from the key (…))
      // (also in an open tuple, exact ⟨▏⟩ from the key ⟨…⟩: there the rule went behind ⟩, the user 2026-12-26)
      const open = h => { let d = 0; for (const ch of h) { if (ch === '(' || ch === '⟨') d++; else if (ch === ')' || ch === '⟩') d-- } return d > 0 }
      if (this.caret != null && this.caret < v.length && v.trim() && (this.vars().some(x => x.name === n) || open(v.slice(0, this.caret)))) return this.putTerm(n)
      this.choice = null; this.caret = null
      // (after ␣ in a line with a rule: the tapped rule is an argument of the one before, in parentheses,
      // with the caret inside for its own arguments, rw [← Nat.choose_mul_factorial_mul_factorial
      // (Nat.le_add_right k m)], exact Finset.mem_of_mem_erase (ih hl' hx); the agent who played it through)
      const arg = (head, tail) => { this.around(`${head} (${n}`, `)${tail}`) }
      if (/ $/.test(v) && t) {
        const closed = /^(.*\S)\s*\]$/.exec(t)
        if (closed && /\[[^\]]*\S/.test(t) && !/[\[,←]$/.test(closed[1])) return arg(closed[1], ']')
        if (/^(apply|exact|have\b.*:=|exists)\s+\S/.test(t.replace(/^.*<;>\s*/, '')) && !/:=$/.test(t)) return arg(t, '')
      }
      // (a theorem about a distribution, `measure: true`: the name alone, or with one of them)
      const ms = it.measure ? this.measures() : []
      let names = [n, ...ms.map(m => `${n} ${m}`)]
      // (an assumption h : A ∧ B or A ↔ B: also its parts, h.1 and h.2, as in exact h.2, Hypergeometric)
      const hv = this.vars().find(x => x.name === n)
      if (hv && /∧|↔/.test(hv.type)) names = projections(n, hv.type)
      // (a theorem at a point too, `point: true`, mass_not P b: the places P {b} of the goal, so that the
      // player says where it goes; plain rw [mass_not] takes the first it finds)
      if (it.point) {
        const goal = String(this.goals?.[0] ?? ''), i = goal.indexOf('⊢'), tgt = i < 0 ? '' : goal.slice(i)
        const at = ms.flatMap(m => ['true', 'false'].filter(b => tgt.includes(`${m} {${b}}`)).map(b => `${n} ${m} ${b}`))
        if (at.length) names = [n, ...at]
      }
      // (a theorem about one step of binomial, `binom: true`, binomial_succ p n: the places binomial p (n + 1) of
      // the goal, with their arguments, so that the player says where it goes without a keyboard; plain
      // rw [binomial_succ] takes the first it finds, the user)
      if (it.binom) {
        const goal = String(this.goals?.[0] ?? ''), i = goal.indexOf('⊢'), tgt = i < 0 ? '' : goal.slice(i)
        const prev = a => {
          const s = a.replace(/^\((.*)\)$/, '$1').trim()
          if (/^\d+$/.test(s)) return +s > 0 ? String(+s - 1) : null
          const m = /^(.*\S)\s*\+\s*1$/.exec(s)
          return m ? (/\s/.test(m[1]) ? `(${m[1]})` : m[1]) : null
        }
        const at = [...tgt.matchAll(/\bbinomial (\w+|\([^()]*\)) (\w+|\([^()]*\))/g)].map(m => [m[1], prev(m[2])]).filter(([, k]) => k !== null).map(([q, k]) => `${n} ${q} ${k}`)
        if (at.length) names = [n, ...new Set(at)]
      }
      // (add_comm, mul_comm: which sum or product of the goal turns; plain rw [add_comm] turns the first,
      // add_comm a turns the one with a on the left, the agent who played it through)
      if (/^(add_comm|mul_comm)$/.test(n)) {
        const goal = String(this.goals?.[0] ?? ''), i = goal.indexOf('⊢'), tgt = i < 0 ? goal : goal.slice(i + 1)
        const at = [...new Set(lefts(tgt, n === 'add_comm' ? '+' : '*'))].slice(0, 5).map(a => `${n} ${a}`)
        if (at.length) names = [n, ...at]
      }
      // (Nat.choose_mul_factorial_mul_factorial needs k ≤ n: for each (x + y).choose x of the goal, with
      // (Nat.le_add_right x y), so that rw [← …] can be tapped; the user, Hypergeometric 22)
      if (n === 'Nat.choose_mul_factorial_mul_factorial' && this.available(INVENTORY.find(i => i.name === 'Nat.le_add_right'))) {
        const goal = String(this.goals?.[0] ?? ''), i = goal.indexOf('⊢'), tgt = i < 0 ? goal : goal.slice(i + 1)
        const at = [...tgt.matchAll(/\((\w+) \+ (\w+)\)\.choose (\w+)/g)].filter(m => m[1] === m[3]).map(m => `${n} (Nat.le_add_right ${m[1]} ${m[2]})`)
        if (at.length) names = [...new Set(at)]
      }
      // (a theorem that needs a lemma as its argument, `withArg: [lemma, types]`, sum_lists (mass_of_count
      // p k m): with the lemma and the names of the goal of those types; the name alone would leave Lean
      // a hole it cannot fill, the user)
      if (it.withArg) {
        const vs = this.vars(), withs = []
        for (const [lem, types] of it.withArg) {
          const used = new Set()
          const args = types.map(ty => { const x = vs.find(v => v.type.replace(/^↑/, '') === ty && !used.has(v.name)); if (x) used.add(x.name); return x?.name })
          if (this.available(INVENTORY.find(i => i.name === lem)) && args.every(Boolean)) withs.push(`${n} (${lem} ${args.join(' ')})`)
        }
        if (withs.length) names = withs
      }
      // (the rule alone, no other choice: with the arguments a rewrite cannot find, see fills)
      const plain = names.length === 1 && names[0] === n && !hv
      const fill = back => (plain && this.fills(n, back)) || names
      const set = make => {
        if (names.length > 1) { this.choice = { from: n, options: names.map(x => ({ label: x, text: make(x), set: true })) }; return this.render() }
        this.input.value = this.typed = make(names[0]); this.render()
      }
      if (/\[[^\]]*$/.test(v)) {
        if (/^\s*(rw|simp_rw|rewrite)\b/.test(t.replace(/^.*<;>\s*/, ''))) names = fill(t.endsWith('←'))
        if (/[\[←]$/.test(t)) return set(x => t + (t.endsWith('←') ? ' ' : '') + x)
        if (/,$/.test(t)) return set(x => t + ' ' + x)
        if (/ $/.test(v)) return set(x => v + x)
        return set(x => t + ', ' + x)
      }
      // (after `t <;>`: the tactic that follows it counts, as at the start of a line)
      const seg = t.replace(/^.*<;>\s*/, '')
      // (exact with the rule alone: one _ for each explicit argument, when none is a statement; exact
      // ENNReal.natCast_ne_top failed, the n missing, while apply worked, a bot 2026-12-19)
      const holes = x => { const a = x === n && explicitArgs(n); return a?.length && !a.some(y => y.prop) ? ' _'.repeat(a.length) : '' }
      if (/^(apply|exact)$/.test(seg)) return set(x => `${t} ${x}${seg === 'exact' ? holes(x) : ''}`)
      if (seg === 'simp') return this.put(`${t} [${n}]`, '')
      if (/\[[^\]]*\S[^\]]*\]$/.test(t)) {
        // (an assumption, hl: an argument of the rule before, rw [card_isLeft_mem hl], or a rule of its
        // own, rw [x, h] with h : a = b; the player chooses, the user)
        if (hv) {
          const last = t.replace(/\s*\]$/, '').split(/[\[,]\s*/).pop()
          this.choice = { from: n, options: names.flatMap(x => [{ label: `${last} ${x}`, text: t.replace(/\s*\]$/, ` ${x}]`), set: true }, { label: x, text: t.replace(/\s*\]$/, `, ${x}]`), set: true }]) }
          return this.render()
        }
        return set(x => t.replace(/\s*\]$/, `, ${x}]`))
      }
      if (/:=$/.test(t) || /^(apply|exact)\b/.test(seg)) return set(x => t + ' ' + x)
      // (simp [rule]: here, since a tapped simp runs right away)
      const ways = [['rw', x => `rw [${x}]`], ['simp_rw', x => `simp_rw [${x}]`], ['simp', x => `simp [${x}]`], ['apply', x => `apply ${x}`], ['exact', x => `exact ${x}${holes(x)}`]]
        .filter(([k]) => { const i = INVENTORY.find(x => x.name === k); return i && this.available(i) })
      // (and backwards, rw [← x] and simp_rw [← x], right after each: without a keyboard, the key ← only
      // starts a rw, the user)
      for (const [k, mk] of [['simp_rw', x => `simp_rw [← ${x}]`], ['rw', x => `rw [← ${x}]`]]) {
        const j = ways.findIndex(([w]) => w === k)
        if (j >= 0) ways.splice(j + 1, 0, [`${k} ←`, mk])
      }
      // (rw at an assumption of the goal, `rw [prob_bool] at h`: one way for each named assumption that
      // is a statement, not a thing such as `P : Measure Bool`)
      if (ways.some(([k]) => k === 'rw')) {
        const facts = this.vars().filter(v => usable(v.name) && isFact(v.type))
        // (and backwards, rw [← h] at h2, right after each, the user; not at the tapped fact itself)
        ways.splice(1, 0, ...facts.filter(f => f.name !== n).flatMap(f => [[`rw at ${f.name}`, x => `rw [${x}] at ${f.name}`], [`rw ← at ${f.name}`, x => `rw [← ${x}] at ${f.name}`]]))
      }
      // (and simp [x] at h, right after simp [x], the same way)
      { const j = ways.findIndex(([k]) => k === 'simp')
        if (j >= 0) ways.splice(j + 1, 0, ...this.vars().filter(v => usable(v.name) && isFact(v.type)).map(f => [`simp at ${f.name}`, x => f.name === n ? `simp at ${f.name}` : `simp [${x}] at ${f.name}`])) }
      // (first the tactic, then, for a theorem about a distribution, which one)
      const opt = ([label, make]) => {
        const nm = /^(rw|simp_rw)\b/.test(label) ? fill(/ ←(\s|$)/.test(label)) : names
        return nm.length > 1 ? { label, next: nm.map(x => ({ label: x, text: make(x) })) } : { label, text: make(nm[0]) }
      }
      if (ways.length > 1) { this.choice = { from: n, options: ways.map(opt) }; return this.render() }
      const o = opt(ways[0] ?? ['rw', x => `rw [${x}]`])
      if (o.next) { this.choice = { from: n, options: o.next }; return this.render() }
      this.put(o.text)
    }

    // the choice of a tapped theorem or fact, right at it: rw, apply, exact, …
    choicePop() {
      hoverHide()
      const pop = el('span', 'pg-chip-pop')
      for (const o of this.choice.options) {
        const c = el('button', 'pg-chip pg-chip-choice', o.label); c.type = 'button'; c.title = o.text
        // (an option with a second choice: `f`, then `true` or `false`)
        onTap(c, c.pgTap = () => {
          if (!this.choice) return
          if (o.next) {
            const v = this.input?.value ?? '', base = this.choice.base ?? (/<;>\s*$/.test(v) ? v.replace(/\s*$/, ' ') : '')
            if (o.text) this.input.value = this.typed = base + o.text
            this.choice = { from: this.choice.from, options: o.next, base }; this.render()
          }
          // (in an open line, rw [← …: the input as it is, with the choice)
          else if (o.set) { this.choice = null; this.input.value = this.typed = o.text; this.render() }
          else this.put(o.text, this.choice.base)
        })
        pop.append(c)
      }
      const x = el('button', 'pg-chip-x', '✕'); x.type = 'button'; x.setAttribute('aria-label', tr('Close')); x.addEventListener('click', () => { this.choice = null; this.render() })
      pop.append(x)
      return pop
    }

    // A name into the input: after a word with a space (rw [mass_not P false]), after [ or ← right away.
    // (at the caret: the chips and ⌫ work on what is before it and keep what is after it, so that a word
    // can go into the middle of a line, `induction' l with y l ih generalizing w b`, the agent who played
    // it through; no caret set, or at the end: at the end)
    atCaret() { const v = this.input?.value ?? '', c = this.caret; return c == null || c >= v.length ? [v, ''] : [v.slice(0, c), v.slice(c)] }
    around(head, tail) {
      const glue = tail && head && !/\s$/.test(head) && !/^[\s\]),⟩]/.test(tail) ? ' ' : ''
      this.input.value = this.typed = head + glue + tail; this.caret = tail ? head.length : null
      this.render(); if (tail) this.input?.focus({ preventScroll: true })
    }
    // (the key (…): parentheses for an argument after the last rule, rw [foo (▏)], exact foo (▏), the caret
    // inside, so that what is tapped next goes in there; it replaced ␣, whose parentheses came only with
    // a rule tapped after it, the user 2026-12-19)
    openArg() {
      const [v, tail] = this.atCaret(), r = v.replace(/\s+$/, '')
      this.choice = null
      if (!r) return
      const closed = !tail && /^(.*\S)\s*\]$/.exec(r)
      if (closed && /\[[^\]]*\S/.test(r) && !/[\[,←]$/.test(closed[1])) return this.around(`${closed[1]} (`, ')]')
      this.around(`${r} (`, `)${tail}`)
    }
    putTerm(t) {
      const [v, tail] = this.atCaret(), r = v.replace(/\s+$/, '')
      this.choice = null
      const set = x => this.around(x, tail)
      // ← (backwards, in rw): before the next rule
      if (t === '←') {
        if (!r) return set('rw [← ')
        if (/\[[^\]]*$/.test(v)) return set(/[\[,]$/.test(r) ? r + (r.endsWith(',') ? ' ' : '') + '← ' : r + ', ← ')
        if (/\]$/.test(r)) return set(r.replace(/\s*\]$/, ', ← '))
        return
      }
      // (after rw [x] or simp_rw [x], put together by taps: an argument of x, inside the brackets)
      if (!tail && /^(rw|simp_rw|simp) \[[^\]]*\S\]$/.test(r)) return set(r.replace(/\]$/, ` ${t}]`))
      // (the next part of a tuple ⟨x, hx, rfl⟩, from the key ,)
      if (t === ',') return set(r + ', ')
      set(/(^|[\[(⟨]|←)$/.test(r) ? r + (r.endsWith('←') ? ' ' : '') + t : /,$/.test(r) ? r + ' ' + t : r + ' ' + t)
    }
    // the last word (or sign) of the input away
    erase() {
      const [h, tail] = this.atCaret(), rest = h.replace(/\s+$/, '').replace(/(<;>|[\w.'₀-₉!?]+|.)$/u, '').replace(/\s+$/, '')
      this.choice = null
      this.around(rest, !tail ? '' : rest ? tail.replace(/^\s*/, ' ') : tail.replace(/^\s+/, ''))
    }
    // The keys of a phone, under the input: the names of the goal (its variables and hypotheses),
    // true and false (where the goal is about Bool), ←, and ⌫, clear, ⌨ (the keyboard after all).
    keys() {
      const box = el('div', 'pg-keys')
      const key = (label, title, f, cls = '') => { const b = el('button', 'pg-key' + cls, label); b.type = 'button'; b.title = title; b.setAttribute('aria-label', title); b.disabled = this.busy; b.addEventListener('click', f); box.append(b); return b }
      // (a gap open: the names of the statement, and signs to put a term together)
      const binders = () => [...this.template.matchAll(/\(([^():]+?)\s*:\s*([^()]*)\)/g)].filter(m => !/^Type\b/.test(m[2].trim())).flatMap(m => m[1].trim().split(/\s+/))
      // (the choices for a gap: in a bubble at the statement, gapPop, not here)
      if (this.gapsOpen && this.gapChoices) return box
      if (this.gapsOpen) {
        for (const n of [...new Set(binders()), '*', 'σ', '(', ')']) key(n, n, () => this.putTerm(n), ' pg-key-name')
        key('⌫', tr('Delete the last word'), () => this.erase(), ' pg-key-op')
        key('✕', tr('Clear the input'), () => { this.input.value = this.typed = ''; this.render() }, ' pg-key-op')
        if (TOUCH()) key('⌨', tr(KEYBOARD ? 'No keyboard' : 'Keyboard'), () => { KEYBOARD = !KEYBOARD; this.render(); if (KEYBOARD) this.input?.focus() }, ' pg-key-op' + (KEYBOARD ? ' pg-on' : ''))
        return box
      }
      const names = [...new Set(this.vars().map(v => v.name).filter(usable))]
      // (true and false only where the goal is about Bool: a coin, a map on Bool, …)
      const bool = /\b(Bool|true|false|Ber)\b/.test(String(this.goals?.[0] ?? this.statement ?? ''))
      // (in the real numbers: the numbers of the goal and ×, for a factor as in linear_combination 2 * h)
      const goal = String(this.goals?.[0] ?? this.statement ?? '')
      const nums = /ℝ/.test(goal) ? [...new Set(goal.match(/(?<![\w₀-₉.])\d+(?![\w₀-₉])/g) ?? [])].slice(0, 4) : []
      // (a name of a fact, a hypothesis as h : P true = Q true, is used as a theorem of the inventory:
      // at the start of a line it asks with which tactic; a name of a thing, P or true, goes in as it is)
      // (and an assumption about a predicate, hq : Q x with Q : ℕ → Prop: no sign in it, it went in as a name, the user 2027-01-01)
      const preds = new Set(this.vars().filter(v => /(^|→\s*)Prop\s*$/.test(String(v.type).trim())).map(v => v.name))
      const isPred = t => { const h = String(t).trim().replace(/^¬\s*/, '').split(/[\s(]/)[0]; return preds.has(h) }
      const facts = new Set(this.vars().filter(v => isFact(v.type) || isPred(v.type)).map(v => v.name))
      for (const n of [...names, ...(bool ? ['true', 'false'] : []), ...nums, ...(nums.length ? ['*'] : [])]) {
        if (!facts.has(n)) { key(n, n, () => this.putTerm(n), ' pg-key-name'); continue }
        const kb = key(n, n, () => this.tapRule({ name: n }), ' pg-key-name pg-key-fact')
        // (its choice: on a phone a line of its own under the keys; else over what is below, as at an item
        // of the inventory, so that nothing moves, an agent who played it through by mouse)
        if (this.choice?.from === n) {
          const pop = this.choicePop(); box.append(pop)
          if (!PHONE()) {
            pop.classList.add('pg-chip-pop-above')
            requestAnimationFrame(() => {
              pop.style.left = `${Math.max(0, Math.min(kb.offsetLeft, box.clientWidth - pop.offsetWidth))}px`
              pop.style.top = `${kb.offsetTop + kb.offsetHeight + 4}px`
              pop.style.visibility = 'visible'
            })
          }
        }
      }
      key('←', tr('backwards (in rw)'), () => this.putTerm('←'), ' pg-key-name pg-key-back')
      key('(…)', tr('An argument in parentheses'), () => this.openArg(), ' pg-key-name')
      // (a tuple, exact ⟨x, hx, rfl⟩ for a goal ∃ x, x ∈ s ∧ f x = y, where the goal has ∃, ∧ or an image f '' s:
      // without them, Galois Connections 7 needed the keyboard, the user 2026-12-26)
      if (/∃|∧|''/.test(goal)) {
        key('⟨…⟩', tr('A tuple ⟨…, …⟩'), () => { const [v, tail] = this.atCaret(), r = v.replace(/\s+$/, ''); this.choice = null; this.around(r ? `${r} ⟨` : '⟨', `⟩${tail}`) }, ' pg-key-name')
        key(',', tr('The next part of the tuple'), () => this.putTerm(','), ' pg-key-name')
        key('rfl', 'rfl', () => this.putTerm('rfl'), ' pg-key-name')
      }
      key('⌫', tr('Delete the last word'), () => this.erase(), ' pg-key-op')
      key('✕', tr('Clear the input'), () => { this.choice = null; this.input.value = this.typed = ''; this.render() }, ' pg-key-op')
      // (the keyboard: on a touch screen only; elsewhere one types anyway)
      if (TOUCH()) key('⌨', tr(KEYBOARD ? 'No keyboard' : 'Keyboard'), () => { KEYBOARD = !KEYBOARD; this.render(); if (KEYBOARD) this.input?.focus() }, ' pg-key-op' + (KEYBOARD ? ' pg-on' : ''))
      // (the keys never get lower in a level: when a line takes a name away, the inventory under them
      // stays where it is, and a click meant for an item hits it; an agent who played it through by mouse)
      if (this.keysH) box.style.minHeight = `${this.keysH}px`
      requestAnimationFrame(() => { if (box.isConnected && !box.querySelector(':scope > .pg-chip-pop:not(.pg-chip-pop-above)')) this.keysH = Math.max(this.keysH ?? 0, box.offsetHeight) })
      return box
    }

    render() {
      if (HOVER && this.box.contains(HOVER.chip)) hoverHide()
      if (this.box.hidden) return
      const head = el('h3', 'pg-proof-head', tr('Proof'))
      // (with a gap open, no name: Set.image_inter_subset said ⊆ before the player chose, the user 2026-12-26)
      const stmt = el('pre', 'pg-proof-statement', `${this.lemma && !this.gapsOpen ? theoremHead(this.lemma) : 'example'} `)
      // (on large screens a label above it: the statement is what to read first, the user)
      stmt.dataset.label = tr('To prove')
      // (the gaps: filled ones marked, the one to fill now ringed; a tap on a filled one opens it again)
      let gi = 0
      // (the words of the statement that a tip points at, `:::hint (anchor := "word:do_draw")`)
      const words = [...(this.root.querySelectorAll(':scope > .pg-text > .pg-hint') ?? [])].map(h => h.dataset.at).filter(a => a?.startsWith('word:')).map(a => a.slice(5))
      const plain = part => {
        part = part.replace(HIDDEN_INST, '')
        if (!words.length) { stmt.append(part); return }
        const re = new RegExp('(' + words.map(w => w.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')).join('|') + ')')
        for (const t of part.split(re)) {
          if (!words.includes(t)) { stmt.append(t); continue }
          const w = el('span', 'pg-word', t); w.dataset.word = t; stmt.append(w)
        }
      }
      for (const part of this.template.split(/(⟦[^⟧]*⟧)/)) {
        if (!part.startsWith('⟦')) { plain(part); continue }
        const k = gi++, f = this.fill[k]
        const g = el('span', 'pg-gap' + (f !== undefined ? ' pg-gap-filled' : k === this.fill.length ? ' pg-gap-now' : ''), f === undefined ? '▢' : /\s/.test(f) ? `(${f})` : f)
        if (f !== undefined) { g.title = tr('Fill the gaps anew'); g.addEventListener('click', () => this.reopen(k)) }
        stmt.append(g)
      }
      if (!this.gapsOpen && this.stmtHover) hoverWords(stmt, this.stmtHover)
      // (on a phone: the statement in two lines, a tap shows all of it; the goal below says it anyway,
      // and the room is for the goal, the user)
      if (PHONE() && !this.gapsOpen) {
        if (!this.stmtOpen) stmt.classList.add('pg-clamp')
        stmt.addEventListener('click', e => { if (e.target.closest('.pg-gap, .pg-word')) return; this.stmtOpen = !this.stmtOpen; this.render() })
      }
      // (the statement first, the heading Proof under it, over the lines)
      const parts = [stmt]
      if (this.gapCount && !this.gapsOpen) {
        const again = el('button', 'pg-tool pg-gap-again', '✎ ' + tr('Fill the gaps anew')); again.type = 'button'; again.disabled = this.busy
        again.addEventListener('click', () => this.reopen(0))
        // (a wrong filling with a sentence of its own: said at once, in red, under the statement)
        const w = this.wrongHint()
        if (w) { const box = el('div', 'pg-quiz-warn pg-gap-wrong'); box.append(...[...w.children].map(c => c.cloneNode(true))); parts.push(box) }
        parts.push(again)
      } else if (this.gapsOpen && this.gapChoices) parts.push(this.gapPop())
      else if (this.gapsOpen) parts.push(el('div', 'pg-info pg-gap-info', tr('What belongs in the gap ▢? Put it together below and take it with Run.')))
      if (!BACKEND) {
        parts.push(el('div', 'pg-info pg-warn', tr('The proof needs Lean: open the game with ?backend=… (the address of a bridge).')))
        parts.push(head)
        const main = el('div', 'pg-proof-main'); main.append(...parts); this.box.replaceChildren(main)
        return
      }

      // the lines so far, each with the goal after it, and the goals now
      const hist = el('ol', 'pg-proof-steps')
      const goalLine = g => { const t = leanText(g), i = t.indexOf('⊢'); return i < 0 ? t : t.slice(i) }
      const brief = gs => {
        const b = el('div', 'pg-step-brief')
        if (!gs.length) { b.append(el('span', 'pg-step-qed', tr('no goals'))); return b }
        b.append(el('pre', '', goalLine(gs[0])))
        if (gs.length > 1) b.append(el('span', 'pg-step-more', tr('+ {n} more', { n: gs.length - 1 })))
        return b
      }
      const full = gs => {
        const f = el('div', 'pg-step-full')
        if (!gs.length) f.append(el('span', 'pg-step-qed', tr('no goals')))
        gs.forEach((g, i) => { const b = el('div', 'pg-goal' + (i ? ' pg-goal-later' : '')); if (gs.length > 1) b.append(el('div', 'pg-goal-no', tr('goal {i} of {n}', { i: i + 1, n: gs.length }))); b.append(el('pre', '', leanText(g))); f.append(b) })
        return f
      }
      const sts = this.states ?? []
      const toggle = k => { this.view = this.view === k ? null : k; this.keepScroll = true; this.render(); this.keepScroll = false }
      if (this.lines.length && sts[0]) {
        const li = el('li', 'pg-step pg-step-start' + (this.view === 0 ? ' pg-step-open' : ''))
        const head = el('div', 'pg-step-head'); head.append(el('span', 'pg-step-no', '0'), el('span', 'pg-step-start-label', tr('the statement')))
        head.addEventListener('click', () => toggle(0))
        const b0 = this.view === 0 ? full(sts[0]) : brief(sts[0]); b0.addEventListener('click', () => toggle(0)); li.append(head, b0)
        hist.append(li)
      }
      for (const s of this.steps()) {
        const last = s.k === this.lines.length
        const li = el('li', 'pg-step' + (last ? ' pg-step-last' : '') + (this.view === s.k ? ' pg-step-open' : ''))
        li.style.setProperty('--pg-depth', String(s.depth))
        const head = el('div', 'pg-step-head')
        head.append(el('span', 'pg-step-no', String(s.k)))
        const code = el('code', 'pg-step-code', (s.bullet ? '· ' : '') + s.line)
        head.append(code)
        // where it worked: on which goal (its case), and what became of the goals
        if (s.tag) head.append(el('span', 'pg-step-tag', s.tag))
        else if (s.of) head.append(el('span', 'pg-step-tag', tr('goal 1 of {n}', { n: s.of })))
        if (s.after > s.before) head.append(el('span', 'pg-step-note', tr('→ {n} goals', { n: s.after })))
        else if (s.after < s.before && s.after > 0) head.append(el('span', 'pg-step-note pg-step-closed', tr('✓ goal closed, {n} left', { n: s.after })))
        else if (s.after === 0 && sts.length > s.k) head.append(el('span', 'pg-step-note pg-step-closed', '✓'))
        const x = el('button', 'pg-step-x', '✕'); x.type = 'button'; x.disabled = this.busy
        x.title = tr('Remove the proof from this line on'); x.setAttribute('aria-label', x.title)
        x.addEventListener('click', ev => { ev.stopPropagation(); this.cut(s.k) })
        head.append(x)
        li.append(head)
        // (the last line: its goals are the goals now, below)
        if (!last && sts[s.k]) { head.addEventListener('click', () => toggle(s.k)); const b = this.view === s.k ? full(sts[s.k]) : brief(sts[s.k]); b.addEventListener('click', () => toggle(s.k)); li.append(b) }
        hist.append(li)
      }
      hideHover()  // (its part is drawn anew)
      const goals = el('div', 'pg-goals')
      // (the other goals come below the input: the line works on the one above it)
      const later = el('div', 'pg-goals pg-goals-later')
      if (this.done) goals.append(el('div', 'pg-proof-done', tr('goals accomplished 🎉') + (this.lemma ? ' ' + tr(this.lemma.includes(',') ? 'Your lemmas {x} are now in your inventory.' : 'Your lemma {x} is now in your inventory.', { x: this.lemma }) : '')))
      // (once proved: a closing text, `::::hint (anchor := "solved")` in the level, as the end of the game)
      if (this.done) for (const h of this.root.querySelectorAll(':scope > .pg-text > .pg-hint[data-at="solved"]')) {
        const end = el('div', 'pg-quiz-why pg-proof-end'); end.append(...[...h.children].map(c => c.cloneNode(true))); typeset(end); goals.append(end)
      }
      if (this.done) {
        const next = el('button', 'pg-next', tr('Next ›')); next.type = 'button'
        next.addEventListener('click', () => this.level.onNextLevel?.())
        goals.append(next)
      }
      else if (this.goals) this.goals.forEach((g, i) => {
        // the goal now; the others folded, one line each
        const box = el(i ? 'details' : 'div', 'pg-goal' + (i ? ' pg-goal-later' : this.goals.length > 1 ? ' pg-goal-now' : ''))
        if (this.goals.length > 1) box.append(el(i ? 'summary' : 'div', 'pg-goal-no', i ? tr('goal {i} of {n}', { i: i + 1, n: this.goals.length }) : tr('goal 1 of {n}: the next line works on this one', { n: this.goals.length })))
        box.append(hoverPre(g, this.hoverInfo, i) ?? el('pre', '', leanText(g)))
        ;(i ? later : goals).append(box)
      })
      if (this.busy) goals.append(el('div', 'pg-info', tr('Lean is thinking …')))
      // (no word when a line uses a tactic that no solution uses: whether it is a detour, the player finds
      // out alone, the user 2026-12-13)
      // an error: our sentence, and Lean's message (folded when there is a sentence)
      const err = el('div', 'pg-proof-error')
      err.hidden = !this.error
      if (this.error && this.failed) err.append(el('code', 'pg-proof-failed', this.failed))
      if (this.error) {
        const msg = leanText(this.error), say = bound(msg, this.goals?.[0]) || advice(msg)
        if (say) {
          const d = el('details'), sm = el('summary', '', tr('What Lean says'))
          d.append(sm, el('pre', '', msg))
          err.append(el('div', 'pg-proof-advice', say), d)
        } else err.append(el('pre', '', msg))
      }

      // the input
      const row = el('div', 'pg-proof-input')
      // (a text field that grows with what is typed, so that all of it stays in sight; Enter runs it)
      this.input = el('textarea'); this.input.rows = 1; this.input.spellcheck = false; this.input.autocapitalize = 'off'; this.input.autocomplete = 'off'; this.input.enterKeyHint = 'go'; this.input.setAttribute('autocorrect', 'off')
      this.input.placeholder = this.gapsOpen ? (this.gapChoices ? tr('what goes into ▢: choose it above') : tr('what goes into ▢, e.g. p')) : tr('a tactic, e.g. {t}', { t: this.example() })
      this.input.value = this.typed ?? ''
      // (the caret where it was: the chips put their word there)
      if (this.caret != null && this.caret < this.input.value.length) { const c = this.caret, i = this.input; i.setSelectionRange(c, c); requestAnimationFrame(() => { if (i === this.input) i.setSelectionRange(c, c) }) } else this.caret = null
      for (const ev of ['click', 'keyup', 'select', 'input']) this.input.addEventListener(ev, () => { const i = this.input; this.caret = i.selectionStart != null && i.selectionStart < i.value.length ? i.selectionStart : null })
      // (on a phone in one line: without the example)
      if (PHONE()) this.input.placeholder = this.input.placeholder.replace(/, (e\.g\.|z\. ?B\.) .*$/, '')
      // (on a phone: no keyboard, unless asked for with ⌨)
      if (TOUCH() && !KEYBOARD) { this.input.readOnly = true; this.input.inputMode = 'none' }
      // (the abbreviations of Lean's editors: \l becomes ← as in VS Code)
      const grow = () => { const i = this.input; if (!i.offsetParent) return; i.style.height = 'auto'; i.style.height = `${i.scrollHeight + i.offsetHeight - i.clientHeight}px` }
      this.input.addEventListener('input', () => {
        const i = this.input
        // (a line break, pasted: a space; a tactic is one line)
        if (/\n/.test(i.value)) { const at = i.selectionStart; i.value = i.value.replace(/\r?\n/g, ' '); i.setSelectionRange(at, at) }
        const at = i.selectionStart ?? i.value.length, before = i.value.slice(0, at), now = unabbrev(before, false)
        if (now !== before) { const c = now.indexOf('\uE000'), n = now.replace('\uE000', ''); i.value = n + i.value.slice(at); const to = c >= 0 ? c : n.length; i.setSelectionRange(to, to) }
        this.typed = i.value
        grow()
      })
      requestAnimationFrame(grow)
      this.input.addEventListener('keydown', e => { if (e.key === 'Enter') { e.preventDefault(); this.run() } })
      const run = el('button', 'pg-check', tr('Run')); run.type = 'button'; run.disabled = this.busy || this.done
      run.addEventListener('click', () => this.run())
      row.append(this.input, run)

      // the inventory
      const inv = el('div', 'pg-inventory')
      const ihead = el('div', 'pg-moves-head', tr('Inventory'))
      // (what each one does: in the lexicon)
      const lex = [...document.querySelectorAll('#toc a')].find(a => /\/Lexicon\/$/.test(new URL(a.href, location.href).pathname))
      if (lex) { const a = el('a', 'pg-inv-lex', tr('📖 Lexicon')); a.href = lex.href; a.target = '_blank'; ihead.append(' ', a) }
      // (the statements of all items, for every screen: there is no hover on a phone)
      let sigs = false
      try { sigs = localStorage.getItem('pg:sigs') === 'on' } catch {}
      const st = el('button', 'pg-inv-sigs' + (sigs ? ' pg-on' : ''), tr(sigs ? 'Hide statements' : 'Show statements')); st.type = 'button'
      st.addEventListener('click', () => { try { localStorage.setItem('pg:sigs', sigs ? 'off' : 'on') } catch {}; this.render() })
      ihead.append(' ', st)
      inv.append(ihead)
      const sigOf = item => shownSig(item)
      // (a theorem: its whole statement in Lean, as Lean prints it; a tactic: how it is written)
      // (but where Lean states a monad law for every monad m, as the core of Lean does, the game's own form)
      const fullOf = item => LEAN_SIGS[item.name] || sigOf(item)
      const simpOn = this.available(INVENTORY.find(i => i.name === 'simp')), simpNow = new Set(this.simpRules()), isSimp = item => simpOn && simpNow.has(item.name)
      // (a rule of the game's simp that is new here: not yet in it, given by hand; a review of 2026-12-11:
      // "simp did not know Nat.choose_zero_right")
      const simpLater = item => simpOn && SIMP.has(item.name) && !simpNow.has(item.name) && this.newHere.has(item.name)
      const textOf = item => ((this.worldB && item.enb ? (LANG === 'de' ? item.deb : item.enb) : (LANG === 'de' ? item.de : item.en)) ?? '') + (isSimp(item) ? ' ' + tr('simp: the simplifier uses it by itself.') : simpLater(item) ? ' ' + tr('simp: new here, so not yet by itself; give it: simp [{x}].', { x: item.name }) : '')
      for (const [kind, title] of [['tactic', tr('Tactics')], ['rule', tr('Theorems')]]) {
        const group = el('div', 'pg-inv-group')
        group.append(el('span', 'pg-inv-title', title + ':'))
        // (in alphabetical order: in a large inventory one finds things)
        for (const item of INVENTORY.filter(i => (kind === 'tactic' ? i.kind === 'tactic' : i.kind !== 'tactic') && this.available(i)).sort(byShortName)) {
          const b = el('button', 'pg-chip' + (item.kind === 'lemma' ? ' pg-chip-lemma' : '') + (isSimp(item) ? ' pg-chip-simp' : '') + (this.isNew(item) ? ' pg-chip-new' : '') + (this.busy || this.done ? ' pg-chip-off' : '') + (this.peek === item.name ? ' pg-chip-on' : ''))
          b.append(...nameNodes(item.name))
          b.type = 'button'; b.dataset.item = item.name
          // (a mouse: on hover what it says, as the long press on a phone shows it, in a box over the page)
          b.addEventListener('pointerenter', e => { if (e.pointerType === 'mouse') hoverShow(b, fullOf(item), textOf(item)) })
          b.addEventListener('pointerleave', hoverHide)
          // a long press shows what it says (a phone has no hover); a tap puts it into the input
          let timer = null
          const stop = () => { clearTimeout(timer); timer = null }
          b.addEventListener('pointerdown', () => { stop(); this.pressed = false; timer = setTimeout(() => { timer = null; this.pressed = true; this.peek = this.peek === item.name ? null : item.name; this.render() }, 450) })
          for (const ev of ['pointerup', 'pointerleave', 'pointercancel']) b.addEventListener(ev, stop)
          b.addEventListener('contextmenu', e => e.preventDefault())
          b.addEventListener('click', () => {
            if (this.pressed) { this.pressed = false; return }
            // (an open statement box closes with the next tap: it covered half the inventory, a bot 2026-12-19)
            if (this.peek) this.peek = null
            if (this.gapsOpen) return this.gapFirst()
            if (!this.busy && !this.done) (item.kind === 'tactic' ? this.tapTactic(item) : this.tapRule(item))
          })
          // (tactics stay chips: their row says nothing more; the user)
          if (sigs && kind !== 'tactic') { const r = el('div', 'pg-inv-row'); r.append(b, el('code', 'pg-inv-sig', sigOf(item))); group.append(r) } else group.append(b)
          if (this.peek === item.name) {
            const pk = el('div', 'pg-chip-peek')
            pk.append(el('code', 'pg-inv-sig', fullOf(item)), el('div', '', textOf(item) ?? ''))
            const x = el('button', 'pg-chip-x', '✕'); x.type = 'button'; x.setAttribute('aria-label', tr('Close')); x.addEventListener('click', () => { this.peek = null; this.render() })
            pk.append(x)
            group.append(pk)
          }
          // its choice, right at it: x or y
          // (below the item: the items are mostly high up, and above them the bubble went out of view, the
          // user 2026-12-19; then scrolled into view, so that the choice is always seen)
          if (this.choice?.from === item.name && !this.done) {
            const pop = this.choicePop(); pop.classList.add('pg-chip-pop-above'); group.append(pop)
            requestAnimationFrame(() => {
              pop.style.left = `${Math.max(0, Math.min(b.offsetLeft, group.clientWidth - pop.offsetWidth))}px`
              pop.style.top = `${b.offsetTop + b.offsetHeight + 4}px`
              let sc = pop.parentElement; while (sc && sc !== document.body && getComputedStyle(sc).overflowY === 'visible') sc = sc.parentElement
              if (sc === document.body) sc = null
              pop.style.visibility = 'visible'
              if (sc) { const p = pop.getBoundingClientRect(), q = sc.getBoundingClientRect(); if (p.bottom > q.bottom) sc.scrollTop += p.bottom - q.bottom + 4; else if (p.top < q.top) sc.scrollTop -= q.top - p.top + 4 }
            })
          }
        }
        inv.append(group)
      }
      parts.push(head, hist, goals, err)
      const below = PHONE()
      if (!this.done && !below) parts.push(row)
      // the proof on the left, the inventory in a column on the right (below on phones)
      // The proof scrolls; the input stays where it is, below it (with the keys on a touch screen):
      // on a phone below a fixed line, with the inventory under it; else at the foot of the proof.
      const main = el('div', 'pg-proof-main'), scroll = el('div', 'pg-proof-scroll'), side = el('div', 'pg-proof-side')
      scroll.append(...parts)
      const foot = el('div', 'pg-proof-foot')
      if (!this.done) foot.append(row)
      if (!this.done && later.childElementCount && !below) foot.append(later)
      main.append(scroll)
      // (a phone: only the input stays; the keys scroll with the inventory under it; on a large
      // screen the keys head the inventory column: the same inventory everywhere, all by clicks)
      if (below) { const rest = el('div', 'pg-side-scroll'); if (!this.done) { if (later.childElementCount) rest.append(later); rest.append(this.keys()) } rest.append(inv); side.append(foot, rest) }
      else { if (!this.done) { main.append(foot); side.append(this.keys()) } side.append(inv) }
      // (where the proof and the inventory were scrolled to stays, after a tap)
      const top = this.box.querySelector('.pg-proof-scroll')?.scrollTop, oldInv = this.box.querySelector('.pg-side-scroll, .pg-proof-side .pg-inventory')?.scrollTop, oldSide = this.box.querySelector('.pg-proof-side')?.scrollTop
      // (between the proof and the inventory a line to drag sideways: a wide inventory needs fewer
      // rows; a double click gives the width back; the user)
      const gut = el('div', 'pg-gutter')
      gut.title = tr('Drag to change the width of the inventory')
      gut.addEventListener('pointerdown', e => {
        if (e.button !== 0) return
        e.preventDefault(); gut.setPointerCapture(e.pointerId); gut.classList.add('pg-on')
        const box = this.box.getBoundingClientRect()
        let w = side.getBoundingClientRect().width
        const move = ev => {
          w = Math.round(Math.max(200, Math.min(box.width - 480, box.right - ev.clientX - 4)))
          document.documentElement.style.setProperty('--pg-sidew', w + 'px')
        }
        const up = () => {
          gut.classList.remove('pg-on'); gut.removeEventListener('pointermove', move)
          try { localStorage.setItem('pg:sidew', String(w)) } catch {}
        }
        gut.addEventListener('pointermove', move)
        gut.addEventListener('pointerup', up, { once: true })
        gut.addEventListener('pointercancel', up, { once: true })
      })
      gut.addEventListener('dblclick', () => {
        document.documentElement.style.removeProperty('--pg-sidew')
        try { localStorage.removeItem('pg:sidew') } catch {}
      })
      this.box.replaceChildren(main, gut, side)
      // (the proof scrolled to its end, so that the goal now is in view; only a step opened or
      // closed keeps the place; again when the proof comes into view, or its space changes)
      // (at the start of a level, nothing played yet: its top, the statement, in view)
      const end = () => { scroll.scrollTop = this.atStart() ? 0 : scroll.scrollHeight }
      if (this.keepScroll && top != null) scroll.scrollTop = top; else { end(); requestAnimationFrame(end) }
      new ResizeObserver(() => { if (scroll.clientHeight && !this.keptAt) end() }).observe(scroll)
      scroll.addEventListener('scroll', () => { this.keptAt = scroll.scrollTop + scroll.clientHeight < scroll.scrollHeight - 4 }, { passive: true })
      this.keptAt = false
      if (oldInv) (side.querySelector('.pg-side-scroll') ?? inv).scrollTop = oldInv
      if (oldSide) side.scrollTop = oldSide
      this.level.onRendered?.()
    }
  }

  // ---------------------------------------------------------------- the stage

  // A world's page shows one level at a time, on a stage as high as the screen (as in the
  // Incredible Proof Machine): on top the world, the level and a dot per level (← → also go to the
  // previous and next level); in the middle the board, or the proof once the board is solved; below,
  // a line that says what to do next, and the tool bar: Undo, Start over, Lean, Tips, Proof/Board,
  // Next. No text above the board: the texts are under Tips. A level's text appears once, when the
  // level is first played (with the text of the world at the first level), and the text of its proof
  // when the proof is first opened; the moves and rules new in a level come with it.
  Object.assign(DE, {
    'The distribution lives on {a}, the target on {b}.': 'Die Verteilung lebt auf {a}, das Ziel auf {b}.',
    
    'At {k}: P = {m}, the target has {t}.': 'Bei {k}: P = {m}, das Ziel hat {t}.', 
    
    
    Delete: 'Löschen',
    
    
    
    'Lean did not take the line: see why above the input.': 'Lean hat die Zeile nicht genommen: warum, steht über der Eingabe.',
    'Type a tactic, or tap one in the inventory.': 'Tippe eine Taktik ein, oder tippe eine im Inventar an.', 'One goal left.': 'Noch ein Ziel.', '{n} goals left.': 'Noch {n} Ziele.',
    'Tips': 'Tipps', 'Types at the arrows': 'Typen an den Pfeilen', 'Types': 'Typen', 'Picture': 'Bild', 'constructor splits a goal A ∧ B or A ↔ B, and only such a goal.': 'constructor teilt ein Ziel A ∧ B oder A ↔ B, und nur ein solches.', 'Signature': 'Unterschrift', 'engraving, c. 1865': 'Stich, um 1865', 'after François Quesnel': 'nach François Quesnel', 'Tip': 'Tipp', 'Got it': 'Verstanden', 'Close': 'Schließen', 'Restart': 'Neu', 'Next': 'Weiter', 'Next ›': 'Weiter ›',
    'Next world ›': 'Nächste Welt ›', 'Show statements': 'Aussagen zeigen', 'simp: the simplifier uses it by itself.': 'simp: der Simplifier benutzt es von selbst.', 'simp: new here, so not yet by itself; give it: simp [{x}].': 'simp: neu hier, daher noch nicht von selbst; gib es mit: simp [{x}].', 'Hide statements': 'Aussagen verbergen', 'Tap {x}, then the Output.': 'Tippe {x} an, dann den Ausgang.', 'No variable in this goal to split with cases.': 'In diesem Ziel gibt es keine Variable, die cases aufteilen könnte.', 'No natural number or list in this goal for induction.': 'In diesem Ziel gibt es keine natürliche Zahl und keine Liste für eine Induktion.',  'No variable in this goal to revert.': 'In diesem Ziel gibt es keine Variable für revert.', 'No assumption ∃ …, A ∧ B or A ∨ B to take apart.': 'Keine Annahme ∃ …, A ∧ B oder A ∨ B zum Auseinandernehmen.', 'This wire belongs to the level; it stays.': 'Diese Leitung gehört zum Level; sie bleibt.', '{x} is wired by the level; it stays so.': '{x} ist vom Level verdrahtet; das bleibt so.', 'Board': 'Spielfeld',
    'no goals': 'keine Ziele', '+ {n} more': '+ {n} weitere', 'the statement': 'die Aussage', 'goal 1 of {n}': 'Ziel 1 von {n}',
    '→ {n} goals': '→ {n} Ziele', '✓ goal closed, {n} left': '✓ Ziel geschlossen, noch {n}', 'Remove the proof from this line on': 'Den Beweis ab dieser Zeile entfernen',
    'goal 1 of {n}: the next line works on this one': 'Ziel 1 von {n}: die nächste Zeile arbeitet an diesem',
    'backwards (in rw)': 'rückwärts (in rw)', 'An argument in parentheses': 'Ein Argument in Klammern', 'A tuple ⟨…, …⟩': 'Ein Tupel ⟨…, …⟩', 'The next part of the tuple': 'Der nächste Teil des Tupels', 'Delete the last word': 'Das letzte Wort löschen', 'Clear the input': 'Die Eingabe leeren',
    'Keyboard': 'Tastatur', 'No keyboard': 'Keine Tastatur',
    'Zoom in': 'Vergrößern', 'Zoom out': 'Verkleinern', 'Whole board': 'Ganzes Spielfeld',
    'To prove': 'Zu zeigen', 'Fill the gap ▢ in the statement first.': 'Erst die Lücke ▢ in der Aussage füllen.', 'First, fill in the gaps in the statement.': 'Fülle zuerst die Lücken in der Aussage.', 'Fill the gaps anew': 'Lücken neu füllen',
    'what goes into ▢: choose it above': 'was in ▢ gehört: wähl es oben aus',
    'What belongs in the gap ▢?': 'Was gehört in die Lücke ▢?',
    'Legal notice': 'Impressum', 'Provider': 'Anbieter', 'a program of Renaissance Philanthropy': 'ein Programm von Renaissance Philanthropy',
    'Contact': 'Kontakt', 'Email:': 'E-Mail:', 'Web:': 'Web:',
    'The probability game is a commissioned work for the Mathlib Initiative. © 2026 Mathlib Initiative.': 'Das Wahrscheinlichkeitsspiel ist eine Auftragsarbeit für die Mathlib Initiative. © 2026 Mathlib Initiative.',
    'What belongs in the gap ▢? Put it together below and take it with Run.': 'Was gehört in die Lücke ▢? Setz es unten zusammen und übernimm es mit Ausführen.',
    'what goes into ▢, e.g. p': 'was in ▢ kommt, z. B. p',
    'New in this level': 'Neu in diesem Level', 'New in this proof': 'Neu in diesem Beweis',
  })
  // What the moves and building blocks do, for the tips (by kind of board: level, bool, build, src, walk).
  const MOVE_DOC = {
    'circuit:not': ['One input: true where it is false, and the other way round.', 'Ein Eingang: true, wo er false ist, und umgekehrt.'],
    'circuit:and': ['Two inputs: true when both are true.', 'Zwei Eingänge: true, wenn beide true sind.'],
    'circuit:or': ['Two inputs: true when at least one is true.', 'Zwei Eingänge: true, wenn mindestens einer true ist.'],
    'circuit:toNat': ['From a trial to a number: false is 0, true is 1. Numbers run on blue wires.', 'Von einem Versuch zu einer Zahl: false ist 0, true ist 1. Zahlen laufen auf blauen Drähten.'],
    'circuit:plus': ['Two numbers in: their sum.', 'Zwei Zahlen hinein: ihre Summe.'],
  }
  // A picture of a map Bool → …: the two sides on top, arrows to their images below.
  // the moves and building blocks a level offers: [key, label, picture]
  function movesOf(level) {
    if (level instanceof Circuit) return level.gates.map(g => ['circuit:' + g, tr(GATES[g].label), el('div', 'pg-map-sym', GATES[g].sym)])
    return []
  }
  const moveCard = ([key, label, pic]) => {
    const card = el('div', 'pg-tip-move'), doc = MOVE_DOC[key]
    if (pic) card.append(pic)
    const t = el('div', 'pg-tip-move-text')
    t.append(el('b', '', label), el('div', '', doc ? doc[LANG === 'de' ? 1 : 0] : ''))
    card.append(t)
    return card
  }
  // The names of the inventory: sorted by the name without its namespace, which stands small and grey
  // before it (`ENNReal.add_sub_cancel_left` beside `add_comm`), so that the order follows what a rule
  // says; a tap still inserts the whole name, which Lean needs (the user, 2026-12-16)
  const shortName = n => n.slice(n.lastIndexOf('.') + 1)
  const byShortName = (x, y) => shortName(x.name).localeCompare(shortName(y.name), 'en') || x.name.localeCompare(y.name, 'en')
  const nameNodes = n => n.includes('.') ? [el('span', 'pg-chip-ns', n.slice(0, n.lastIndexOf('.') + 1)), shortName(n)] : [n]
  const itemCard = it => {
    const card = el('div', 'pg-tip-item')
    // (a rule or lemma with its name: `zero_add : 0 + a = a`; a tactic as it is written)
    card.append(el('code', 'pg-inv-sig', shownSig(it)), el('div', '', LANG === 'de' ? it.de ?? '' : it.en ?? ''))
    return card
  }
  // A tip as speech bubbles, one after the other. Nothing is dimmed and the board stays playable: a
  // tap beside the bubble closes it (and still does what it does). A bubble at something of the proof
  // (an item, the gap) stands right below or above it; one at something of the board stands right
  // beside it, the thing ringed (on a large screen); a bubble with nothing to point at, and one at the board
  // on a phone, is a strip in the stage: above the board on a large screen, above the tool bar
  // on a phone; the board makes room for it. ✕ or Escape close them all; Next goes on. (a tip asked
  // for while one is open goes after it: a level in Lean only has its text, then its proof)
  let tour = null
  // (the maths of a text shown elsewhere, a tip or the end of a level: typeset there, as KaTeX did not
  // reach it, raw \infty and \#S in tips, a bot 2026-12-19; the class then pg-math, so that KaTeX's own
  // pass at the start does not typeset it a second time)
  function typeset(root) {
    const k = window.katex
    if (!k) return root
    for (const m of root.querySelectorAll('.math.inline, .math.display')) {
      if (m.querySelector('.katex')) continue
      try { k.render(m.textContent, m, { throwOnError: false, displayMode: m.classList.contains('display') }) } catch {}
      m.classList.replace('math', 'pg-math')
    }
    return root
  }
  function tipBox(head, steps, done = () => {}) {
    steps = steps.filter(s => s.nodes.length)
    if (!steps.length) { done(); return }
    if (tour) { tour.add(steps, done); return }
    const overlay = el('div', 'pg-tip-overlay'), spot = el('div', 'pg-tip-spot'), tail = el('div', 'pg-tip-tail'), card = el('div', 'pg-tip-card')
    const top = el('div', 'pg-tip-top'), title = el('div', 'pg-tip-head'), x = el('button', 'pg-tip-x', '✕'), body = el('div', 'pg-tip-body')
    const foot = el('div', 'pg-tip-foot'), count = el('span', 'pg-tip-count'), ok = el('button', 'pg-tip-ok')
    const stage = document.querySelector('.pg-stage'), strip = el('div', 'pg-tip-strip')
    x.type = ok.type = 'button'; x.setAttribute('aria-label', tr('Close'))
    const dones = [done]
    let i = 0
    const M = 12, GAP = 14, PAD = 4
    const shown = a => !!a && !!(a.offsetParent || (a instanceof SVGElement && a.getClientRects().length))
    let moved = false, scrolledFor = -1
    const place = ev => {
      if (moved || (ev?.target instanceof Node && card.contains(ev.target))) return
      // (the text of a world, before its first level: the whole screen)
      card.classList.toggle('pg-tip-full', !!steps[i].full)
      overlay.classList.toggle('pg-tip-overlay-full', !!steps[i].full)
      if (steps[i].full) {
        strip.remove(); if (card.parentNode !== overlay) overlay.append(card)
        card.classList.remove('pg-tip-in-strip', 'pg-tip-float'); card.style.maxHeight = card.style.maxWidth = card.style.width = ''
        // (it covers the stage below its title and dots: the header, the map of the worlds and the dots of
        // the levels stay visible, to go elsewhere)
        const st = stage?.getBoundingClientRect(), head = stage?.querySelector(':scope > .pg-stage-top')?.getBoundingClientRect()
        // (on a large screen exactly over the stage, its text flush with the level's title; on a phone
        // to the right edge)
        const atStage = !!st && WIDE.matches
        card.classList.toggle('pg-tip-at-stage', atStage)
        // (without a stage, in the lexicon: right of the map of the worlds, which lies above it; with the
        // browser zoomed the text in the middle slid below the map, the user 2026-12-22)
        const map = st ? null : document.querySelector('.pg-has-map'), mr = map?.getBoundingClientRect()
        const side = map && getComputedStyle(map).position === 'fixed' && mr.width > 0 && mr.right > 0 && mr.right < innerWidth / 2 ? Math.round(mr.right) : 0
        card.style.left = st ? `${Math.max(0, atStage ? st.left : st.left - 8)}px` : side ? `${side}px` : ''
        card.style.right = atStage ? `${Math.max(0, document.documentElement.clientWidth - st.right)}px` : ''
        // (without a stage, as on the front page and in the lexicon: below the header of the site, which
        // stays on top and covered its title)
        const siteHead = document.querySelector('header')?.getBoundingClientRect()
        card.style.top = head ? `${Math.max(0, head.bottom + 4)}px` : siteHead && siteHead.bottom > 0 ? `${Math.round(siteHead.bottom)}px` : ''
        spot.hidden = tail.hidden = true
        return
      }
      card.classList.remove('pg-tip-at-stage'); card.style.right = ''
      const a = steps[i].anchor?.(), has = shown(a)
      // (an item of the inventory further down: into view first, once per tip; a review of 2026-12-12:
      // "the frame was an empty box below the inventory")
      if (has && scrolledFor !== i && a.closest('.pg-inventory, .pg-keys')) { scrolledFor = i; a.scrollIntoView({ block: 'nearest', inline: 'nearest' }) }
      // (a tip in the proof, at an item, the gap or the statement: right at it, on a phone too)
      const near = has && !!a.closest('.pg-proof')
      // (the strip: where the bubble goes when it is one)
      // (an item of the inventory or a key on a large screen: the tip in the left column too, the item lit;
      // beside it, the bubble lay over the input line, the user 2026-12-19, Hypergeometric 13)
      const side = has && WIDE.matches && !!a.closest('.pg-inventory, .pg-keys')
      // (the user, 2026-12-27: a tip at a button hangs at that button: in the right column, right below it
      // or above it, with the tail; it covers neither the statement nor the input line. Only when the column
      // has no room for it, in the left column as before)
      const sideCol = side ? a.closest('.pg-proof-side') : null
      if (stage && sideCol) {
        const col = sideCol.getBoundingClientRect(), r = a.getBoundingClientRect()
        const barTop = stage.querySelector('.pg-toolbar')?.getBoundingClientRect().top ?? innerHeight
        const low = Math.min(innerHeight, barTop > 200 ? barTop : innerHeight) - 8, high = Math.max(col.top, 0) + 8
        const w = Math.max(col.width - 16, 260), x0 = Math.max(M, col.right - 8 - w)
        strip.remove()
        if (card.parentNode !== overlay) overlay.append(card)
        card.classList.remove('pg-tip-in-strip', 'pg-tip-float')
        Object.assign(card.style, { width: `${w}px`, maxWidth: `${w}px`, maxHeight: '' })
        const need = card.offsetHeight, below = low - r.bottom - GAP, above = r.top - GAP - high
        const down = below >= need || (below >= above && below >= Math.min(need, 180))
        if (down || above >= Math.min(need, 180)) {
          card.style.maxHeight = `${down ? below : above}px`
          const h = card.offsetHeight, cx = r.left + r.width / 2
          card.style.left = `${x0}px`; card.style.top = `${down ? r.bottom + GAP : r.top - GAP - h}px`
          tail.hidden = false
          tail.style.left = `${Math.min(Math.max(x0 + 18, cx), x0 + w - 18) - 9}px`
          tail.style.top = `${down ? r.bottom + GAP - 9 : r.top - GAP - 9}px`
          spot.hidden = false
          Object.assign(spot.style, { left: `${r.left - PAD}px`, top: `${r.top - PAD}px`, width: `${r.width + 2 * PAD}px`, height: `${r.height + 2 * PAD}px` })
          return
        }
      }
      if (stage && (!has || side || (!WIDE.matches && !near))) {
        // (on a large screen: on top of the left column, the proof or the board, so that the right one, the
        // keys and the inventory, stays where it is, the user; elsewhere below the title and the dots)
        const left = WIDE.matches ? [...stage.querySelectorAll('.pg-level:not([hidden]) .pg-proof-main, .pg-level:not([hidden]) .pg-main')].find(shown) : null
        const at = WIDE.matches ? stage.querySelector(':scope > .pg-stage-top') : stage.querySelector(':scope > .pg-status')
        // (the user, 2026-12-11, after a review "the layout jumps when a tip closes": the strip no longer
        // pushes the column down, it lies over it, right below the statement, so that one sees both: in the
        // proof below "To prove" (and above the input line, where there is room), or, scrolled away, above
        // the current goal; on a board below its goal block, else above it)
        if (left) {
          strip.remove()
          if (card.parentNode !== overlay) overlay.append(card)
          card.classList.add('pg-tip-in-strip', 'pg-tip-float')
          const col = left.getBoundingClientRect(), H = innerHeight
          const ctop = Math.max(col.top, 0) + 8, bottom = Math.min(col.bottom, H) - 8
          const rect = q => { const e = left.querySelector(q); const r = e && shown(e) ? e.getBoundingClientRect() : null; return r && r.bottom > ctop && r.top < bottom ? r : null }
          const stmt = rect('.pg-proof-statement'), foot = rect('.pg-proof-foot'), goal = rect('.pg-goals'), out = rect('.pg-coutput')
          let top = ctop, max = (bottom - ctop) * 0.45, above = null
          // (the statement with what belongs to it: the choices for its gap right below it)
          const pop = rect('.pg-gap-pop')
          // (never over the input line: the tip scrolls in the room above it, the second review of 2026-12-11)
          if (stmt) {
            top = Math.max(stmt.bottom, pop?.bottom ?? 0) + 8
            const end = foot ? foot.top - 8 : bottom
            max = end - top
            // (too little room below a long statement for the whole tip: it moves up over the statement, as
            // far as it needs; a review of 2026-12-12: "half a line of tip, at the boss no text at all")
            Object.assign(card.style, { maxHeight: '', width: `${col.width - 16}px`, maxWidth: `${col.width - 16}px` })
            const need = card.offsetHeight
            if (need > max) {
              // (below the input line, where the column is empty, when there is more room there)
              const under = foot ? bottom - foot.bottom - 8 : 0
              if (under >= Math.min(need, 260) || under > end - ctop) { top = foot.bottom + 8; max = under }
              // (the user, 2026-12-27: never over the statement, which the tip is about: rather over the input
              // line, while the tip is open; over the statement only when below it there is no room at all)
              else if (bottom - top >= Math.min(need, 140)) max = bottom - top
              else { max = end - ctop; top = Math.max(ctop, end - need) }
            }
          }
          else if (goal) { above = goal.top - 8 }
          else if (out) { if (bottom - out.bottom - 8 >= 110) { top = out.bottom + 8; max = bottom - top } else above = out.top - 8 }
          Object.assign(card.style, { left: `${col.left + 8}px`, top: `${top}px`, maxWidth: `${col.width - 16}px`, width: `${col.width - 16}px`, maxHeight: `${Math.max(160, above ? above - ctop : max)}px` })
          if (above) card.style.top = `${Math.max(ctop, above - card.offsetHeight)}px`
          tail.hidden = true
          const r = side ? a.getBoundingClientRect() : null
          spot.hidden = !(r && r.width > 0 && r.bottom > 0 && r.top < innerHeight)
          if (!spot.hidden) Object.assign(spot.style, { left: `${r.left - PAD}px`, top: `${r.top - PAD}px`, width: `${r.width + 2 * PAD}px`, height: `${r.height + 2 * PAD}px` })
          return
        }
        card.classList.remove('pg-tip-float'); card.style.width = ''
        if (at && (WIDE.matches ? at.nextElementSibling !== strip : at.previousElementSibling !== strip)) WIDE.matches ? at.after(strip) : at.before(strip)
        if (card.parentNode !== strip) strip.append(card)
        card.classList.add('pg-tip-in-strip'); card.style.left = card.style.top = card.style.maxHeight = card.style.maxWidth = ''
        tail.hidden = true
      } else {
        strip.remove()
        if (card.parentNode !== overlay) overlay.append(card)
        card.classList.remove('pg-tip-in-strip', 'pg-tip-float'); card.style.width = ''
      }
      const r = has ? a.getBoundingClientRect() : null
      // (above the tool bar, which has the Tips button: a review of 2026-12-12)
      const barTop = stage?.querySelector('.pg-toolbar')?.getBoundingClientRect().top
      const W = document.documentElement.clientWidth, H = barTop > 200 ? Math.min(innerHeight, barTop + M - 4) : innerHeight
      const on = r && r.width > 0 && r.bottom > 0 && r.top < H
      spot.hidden = !on
      if (on) Object.assign(spot.style, { left: `${r.left - PAD}px`, top: `${r.top - PAD}px`, width: `${r.width + 2 * PAD}px`, height: `${r.height + 2 * PAD}px` })
      if (card.parentNode === strip) return
      card.style.maxWidth = ''
      if (!on) {
        // (no stage, or the thing is not on the screen: in the middle)
        tail.hidden = true
        card.style.maxHeight = `${H - 2 * M}px`
        card.style.left = `${Math.max(M, (W - card.offsetWidth) / 2)}px`; card.style.top = `${Math.max(M, (H - card.offsetHeight) / 2)}px`
        return
      }
      tail.hidden = false
      // right beside the thing, where there is more room (it may cover a part of the board); else below
      // or above it
      const cy = r.top + r.height / 2, R = r.right, L = r.left
      const right = W - R - GAP - M, left = L - GAP - M
      if (!near && Math.max(right, left) >= 260) {
        const toRight = right >= left
        card.style.maxWidth = `${Math.min(576, toRight ? right : left)}px`; card.style.maxHeight = `${H - 2 * M}px`
        const w = card.offsetWidth, h = card.offsetHeight
        const y = Math.min(Math.max(M, cy - h / 2), H - M - h)
        card.style.left = `${toRight ? R + GAP : L - GAP - w}px`; card.style.top = `${y}px`
        tail.style.left = `${(toRight ? R + GAP : L - GAP) - 9}px`
        tail.style.top = `${Math.min(Math.max(y + 14, cy - 9), y + h - 32)}px`
        return
      }
      // (at a word of the statement: below or above the whole statement, the tail at the word; it hangs at the
      // statement but covers none of it, the user 2026-12-27)
      const sb = a.closest('.pg-proof-statement')?.getBoundingClientRect()
      const vt = sb ? Math.min(sb.top, r.top) : r.top, vb = sb ? Math.max(sb.bottom, r.bottom) : r.bottom
      const below = H - vb - GAP - M, above = vt - GAP - M
      const down = below >= card.offsetHeight || below >= above
      card.style.maxHeight = `${Math.max(120, down ? below : above)}px`
      const w = card.offsetWidth, h = card.offsetHeight, cx = r.left + r.width / 2
      const l = Math.min(Math.max(M, cx - w / 2), W - M - w)
      card.style.left = `${l}px`; card.style.top = `${down ? vb + GAP : vt - GAP - h}px`
      tail.style.left = `${Math.min(Math.max(l + 18, cx), l + w - 18) - 9}px`
      tail.style.top = `${down ? vb + GAP - 9 : vt - GAP - 9}px`
    }
    // (a bubble beside its thing can be moved, by its title bar: it then stays where it was put, until Next)
    top.addEventListener('pointerdown', ev => {
      if (ev.button !== 0 || x.contains(ev.target) || card.parentNode === strip || card.classList.contains('pg-tip-full')) return
      ev.preventDefault()
      const r = card.getBoundingClientRect(), dx = ev.clientX - r.left, dy = ev.clientY - r.top
      top.setPointerCapture(ev.pointerId)
      const move = e => {
        moved = true; tail.hidden = true
        const W = document.documentElement.clientWidth, H = innerHeight
        card.style.left = `${Math.min(Math.max(0, e.clientX - dx), W - 40)}px`
        card.style.top = `${Math.min(Math.max(0, e.clientY - dy), H - 40)}px`
      }
      const up = () => { top.removeEventListener('pointermove', move); top.removeEventListener('pointerup', up); top.removeEventListener('pointercancel', up) }
      top.addEventListener('pointermove', move); top.addEventListener('pointerup', up); top.addEventListener('pointercancel', up)
    })
    const show = k => {
      i = k; moved = false
      const s = steps[i]
      title.textContent = '💡 ' + (s.head ?? head)
      body.replaceChildren(...s.nodes); typeset(body); body.scrollTop = 0
      count.textContent = steps.length > 1 ? `${i + 1} / ${steps.length}` : ''
      ok.textContent = i < steps.length - 1 ? tr('Next ›') : tr('Got it')
      place()
      s.anchor?.()?.scrollIntoView?.({ block: 'nearest', inline: 'nearest' })
      place(); requestAnimationFrame(() => closed || place()); setTimeout(() => closed || place(), 250)
    }
    let closed = false
    const close = () => {
      closed = true; tour = null; overlay.remove(); back.disconnect(); strip.remove()
      document.removeEventListener('keydown', esc); document.removeEventListener('pointerdown', beside, true)
      removeEventListener('resize', place); document.removeEventListener('scroll', place, true)
      dones.forEach(f => f())
    }
    const esc = ev => { if (ev.key === 'Escape') close() }
    const beside = ev => { if (!card.contains(ev.target)) close() }
    x.addEventListener('click', close)
    ok.addEventListener('click', () => (i < steps.length - 1 ? show(i + 1) : close()))
    document.addEventListener('keydown', esc); addEventListener('resize', place); document.addEventListener('scroll', place, true)
    // (a new render of the level replaces its columns, and the strip with them: put it back)
    // (and a floating tip follows the column when the goal arrives and moves the input line down; the
    // user, 2026-12-19: "Der Tip sitzt falsch", it lay over the goal and the input)
    let queued = false
    const back = new MutationObserver(() => {
      if (!strip.isConnected && card.parentNode === strip) place()
      else if (card.classList.contains('pg-tip-float') && !queued) { queued = true; requestAnimationFrame(() => { queued = false; place() }) }
    })
    if (stage) back.observe(stage, { childList: true, subtree: true })
    top.append(title, x)
    foot.append(count, ok)
    card.append(top, body, foot)
    overlay.append(spot, tail)
    document.body.append(overlay)
    tour = { add: (more, d) => { steps.push(...more); dones.push(d); show(i) } }
    show(0)
    // (the tap that opened the tip is over; from now on a tap beside it closes it)
    setTimeout(() => document.addEventListener('pointerdown', beside, true), 0)
    // (a review of 2026-12-11: "tips steal the focus: what one types after a new tactic lands nowhere
    // until one closes the tip and clicks the field again": while one types in the proof, the focus
    // stays there (Escape or a tap beside closes the tip); else on the tip's button, and back after it)
    const typing = () => document.activeElement?.matches?.('textarea, input:not([type=button])')
    if (!typing()) ok.focus({ preventScroll: true })
    const inputLine = () => [...document.querySelectorAll('.pg-proof-input textarea')].find(b => b.offsetParent && !b.disabled)
    // (a second review of 2026-12-11: "typing while a tip is open swallows the first characters: rw
    // [add_comm] came in as [add_comm]": the space pressed the focused button. A character typed while
    // the focus is on the tip, or nowhere, goes to the proof's input line; Enter and Escape stay the tip's)
    const redirect = ev => {
      if (ev.key.length !== 1 || ev.ctrlKey || ev.metaKey || ev.altKey || typing()) return
      const f = document.activeElement
      if (f && f !== document.body && !card.contains(f)) return
      inputLine()?.focus({ preventScroll: true })
    }
    document.addEventListener('keydown', redirect, true)
    dones.push(() => document.removeEventListener('keydown', redirect, true))
    dones.push(() => {
      if (typing() || document.activeElement && document.activeElement !== document.body && !card.contains(document.activeElement)) return
      inputLine()?.focus({ preventScroll: true })
    })
  }
  // a button of the tool bar: a word on large screens, a symbol over a short word on phones
  // A part of a board from the keyboard: Tab reaches it, Enter or Space taps it, Delete removes it, the
  // arrows move it. (`fk` names the part: after the board is drawn anew, the same part has the focus.)
  function keyed(e, fk, label, tap, del = null, move = null) {
    e.setAttribute('tabindex', '0'); e.setAttribute('role', 'button'); e.setAttribute('aria-label', label); e.setAttribute('data-fk', fk)
    e.addEventListener('keydown', ev => {
      if (ev.target !== e || ev.ctrlKey || ev.metaKey || ev.altKey) return
      const arrow = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1] }[ev.key]
      const f = ev.key === 'Enter' || ev.key === ' ' ? tap : ev.key === 'Delete' || ev.key === 'Backspace' ? del : arrow && move ? () => move(...arrow) : null
      if (!f) return
      ev.preventDefault(); ev.stopPropagation(); f()
    })
    return e
  }
  function barButton(cls, icon, label, short = label) {
    const b = el('button', `pg-button ${cls}`)
    b.type = 'button'; b.title = label
    b.append(el('span', 'pg-ico', icon), el('span', 'pg-lbl', label), el('span', 'pg-short', short))
    return b
  }
  // The parts of a board, on the stage: the gates in a column of their own, the rest beside them.
  function showBoard(level, parts) {
    // drawn anew after each tap: where the board and its parts were scrolled to stays (no jump)
    const scrolled = [level.board, ...level.board.querySelectorAll('.pg-main, .pg-palette')]
      .map(e => [e === level.board ? null : e.classList[0], e.scrollTop, e.scrollLeft])
    const y = window.scrollY
    // (and the part that has the focus of the keyboard keeps it)
    const fk = level.board.contains(document.activeElement) ? document.activeElement.getAttribute('data-fk') : null
    const keep = () => {
      for (const [c, t, l] of scrolled) { const e = c ? level.board.querySelector('.' + c) : level.board; if (e) { e.scrollTop = t; e.scrollLeft = l } }
      if (fk) level.board.querySelector(`[data-fk="${CSS.escape(fk)}"]`)?.focus({ preventScroll: true })
      if (window.scrollY !== y) window.scrollTo(window.scrollX, y)
    }
    const m = el('div', 'pg-main'), pal = el('div', 'pg-palette')
    for (const p of parts) (p.classList?.contains('pg-moves-head') || p.classList?.contains('pg-moves') ? pal : m).append(p)
    level.board.replaceChildren(m, pal)
    keep()
    level.onRendered?.()
  }

  function stage() {
    const roots = [...document.querySelectorAll('.pg-level')]
    if (!roots.length) return
    const ids = levelIds(roots)
    roots.forEach((r, i) => { r.dataset.id = ids[i] })
    moveKeys(location.pathname, ids)
    // (a level whose saved state no longer fits it, after the level changed: started afresh, its state forgotten)
    const make = (r, i) => new (r.classList.contains('pg-circuit') ? Circuit : r.classList.contains('pg-quiz') ? Quiz : r.classList.contains('pg-fill') ? Fill : LeanOnly)(r, i, () => refresh())
    const levels = roots.map((r, i) => {
      try { return make(r, i) } catch (e) {
        console.warn('level', i + 1, 'started afresh:', e)
        try { const k = keyOf(r); for (const key of Object.keys(localStorage)) if (key.startsWith(k + ":")) localStorage.removeItem(key) } catch {}
        r.querySelector('.pg-board')?.replaceChildren()
        return make(r, i)
      }
    })
    levels.forEach(l => { if (l.root.dataset.proof) l.proof = new Proof(l, () => refresh()) })
    const done = l => l.solved && (!l.proof || l.proof.proved)

    // the stage, in place of the heading, the text of the world and the levels
    const stg = el('div', 'pg-stage'), top = el('div', 'pg-stage-top'), titles = el('div', 'pg-stage-titles'), dots = el('div', 'pg-dots')
    const h1 = roots[0].parentElement?.querySelector('h1')
    // (the name of the world only, without Verso's number in front, `2. Binomial`, the user)
    const worldTitle = el('div', 'pg-stage-title', (h1?.textContent ?? '').replace('🔗', '').trim().replace(/^\d+(\.\d+)*\.?\s+/, '')), levelTitle = el('div', 'pg-level-title')
    titles.append(worldTitle, levelTitle)
    // the two halves of a level, equal in rank: the board and the Lean proof
    const tabs = el('div', 'pg-tabs'), tabBoard = el('button', 'pg-tab'), tabLean = el('button', 'pg-tab')
    tabBoard.type = tabLean.type = 'button'
    tabs.append(tabBoard, tabLean)
    top.append(titles, tabs, dots)
    roots[0].before(stg)
    // the text of the world: between the heading and the first level
    const intro = []
    for (let n = stg.previousSibling; n && n !== h1; n = n.previousSibling) intro.unshift(n)
    const world = el('div', 'pg-world-text'); world.append(...intro); world.hidden = true
    const status = el('div', 'pg-status'), bar = el('div', 'pg-toolbar')
    // (read out when it changes: what the last tap did, and what comes next)
    status.setAttribute('role', 'status'); status.setAttribute('aria-live', 'polite')
    stg.append(top, ...roots, status, bar, world)
    if (h1) h1.hidden = true
    document.documentElement.classList.add('pg-playing')

    let current = 0
    const view = () => (levels[current].proof && roots[current].classList.contains('pg-view-proof') ? 'proof' : 'board')
    const setView = v => {
      const l = levels[current]
      roots.forEach(r => r.classList.remove('pg-view-proof'))
      if (v === 'proof' && l.proof) { roots[current].classList.add('pg-view-proof'); l.proof.update(); showProofTip(current) }
      refresh()
      // (at once, not after a pause: what one types right after "To the proof ›" lands in the line)
      const toLine = () => { if (view() === 'proof' && !document.querySelector('.pg-tip-overlay') && !document.activeElement?.matches?.('textarea, input:not([type=button])')) l.proof?.input?.focus({ preventScroll: true }) }
      if (v === 'proof') { toLine(); setTimeout(toLine, 50) }
    }
    // the name of a level: the words in italics at the start of its text
    const levelName = k => {
      const t = [...roots[k].querySelectorAll(':scope > .pg-text > .pg-lang')].find(e => e.lang === LANG)
      const em = t?.querySelector('p > :is(em, strong):first-child')
      if (!em) return ''
      const c = em.cloneNode(true); c.querySelectorAll('.katex-mathml, annotation').forEach(e => e.remove())
      // (a title that runs on into its sentence, *The same with filters,* …: without its comma in the header, a playtest 2026-12-27)
      return c.textContent.trim().replace(/[.:,;]$/, '')
    }
    const clone = nodes => nodes.map(n => n.cloneNode(true))
    // (a text that is only the name of the level, `*At most one.*`, is no tip)
    const nameOnly = k => {
      const t = [...roots[k].querySelectorAll(':scope > .pg-text > .pg-lang')].find(e => e.lang === LANG)
      // (without the hidden copy of the maths, as in levelName: `*$k$ times true.*`, the user 2026-12-19)
      const c = t?.cloneNode(true); c?.querySelectorAll('.katex-mathml, annotation').forEach(e => e.remove())
      return !!c && !!levelName(k) && c.textContent.trim().replace(/[.:]$/, '') === levelName(k)
    }
    const levelText = k => nameOnly(k) ? [] : clone([...roots[k].querySelectorAll(':scope > .pg-text > .pg-lang')])
    // the hints (`:::hint`, ProbGame/Level.lean): of a level, bubbles at a part of its board
    const HINT_AT = { output: '.pg-coutput', input: '.pg-cinput' }
    const hintText = h => clone([...h.children])
    // (`:::hint (anchor := "intro")` of a world: its opening text, the first tip of its first level, on the whole screen)
    const introHint = () => world.querySelector(':scope > .pg-hint[data-at="intro"]')
    const introSteps = k => k === 0 && introHint() ? [{ head: worldTitle.textContent, nodes: introNodes(hintText(introHint())), full: true }] : []
    // (`move:not`: at the move or building block not, in place of its card)
    // (hints in the proof: at an item, `item:rfl`; at the gap to fill, `gap`; at the keys, `keys`; at the statement, `statement`)
    // (`goal`: at the goals; and `lean`: a tip of the proof at nothing, in the middle)
    // (`back`: at the key ←)
    const PROOF_AT = { gap: '.pg-gap-now', keys: '.pg-keys', back: '.pg-key-back', statement: '.pg-proof-statement', goal: '.pg-goals', types: '.pg-types-button', lean: null }
    // (`word:do_draw`: at this word of the statement)
    const proofHint = h => h.dataset.at.startsWith('item:') || h.dataset.at.startsWith('word:') || h.dataset.at in PROOF_AT
    const boardHints = k => [...roots[k].querySelectorAll(':scope > .pg-text > .pg-hint:not([data-at="none"])')].filter(h => !proofHint(h) && !/^(after|old|wrong|hyp|goal):/.test(h.dataset.at) && h.dataset.at !== 'solved')
    // (a hint in between: `after:cases`, once a line of the proof with the tactic cases is taken, at the
    // goals; the button Tips shows it again when the proof has such a line)
    const tacOf = line => line.trim().split(/[\s\[]/)[0]
    const afterTips = (k, tac) => [...roots[k].querySelectorAll(':scope > .pg-text > .pg-hint')].filter(h => h.dataset.at === `after:${tac}`)
      .map(h => ({ nodes: hintText(h), anchor: () => visible(roots[k].querySelector('.pg-goal-now')) ?? visible(roots[k].querySelector('.pg-goals')) }))
    const afterTipsNow = k => [...new Set((levels[k].proof?.lines ?? []).map(tacOf))].flatMap(t => afterTips(k, t))
    // (a hint when an assumption of this form first stands there: `hyp:∃`, `hyp:∧`, at the goals; the
    // user: obtain is taught where the first ∃ comes, not at the start)
    // (also `goal:False`: the goal is exactly that; and several at once, `goal:False & hyp:≠`: all of them;
    // the user: a tip when the goal is False and an assumption a ≠ b stands there)
    const hypTips = k => {
      const types = (levels[k].proof?.vars?.() ?? []).map(v => v.type)
      const g = String(levels[k].proof?.goals?.[0] ?? ''), target = g.includes('⊢') ? g.slice(g.indexOf('⊢') + 1).replace(/\s+/g, ' ').trim() : null
      // (`hyp:a≠b&a=b`: an assumption a ≠ b and one a = b, or b = a, with the same a and b)
      const contra = () => types.some(t => { const m = /^(.+?) ≠ (.+)$/.exec(t); return m && types.some(u => u === `${m[1]} = ${m[2]}` || u === `${m[2]} = ${m[1]}`) })
      const holds = c => c === 'hyp:a≠b&a=b' ? contra() : c.startsWith('hyp:') ? types.some(t => t.includes(c.slice(4))) : c.startsWith('goal:') ? target === c.slice(5).trim() : false
      return [...roots[k].querySelectorAll(':scope > .pg-text > .pg-hint')].filter(h => /^(hyp|goal):/.test(h.dataset.at) && h.dataset.at.split(' & ').every(holds))
        .map(h => ({ key: h.dataset.at, nodes: hintText(h), anchor: () => visible(roots[k].querySelector('.pg-goal-now')) ?? visible(roots[k].querySelector('.pg-goals')) }))
    }
    const levelHints = k => boardHints(k).map(h => ({
      nodes: hintText(h), anchor: h.dataset.at.startsWith('move:') ? atMove(k, h.dataset.at) : () => visible(roots[k].querySelector(HINT_AT[h.dataset.at] ?? h.dataset.at)) }))
    // the moves new in a level: not offered by a level before it on this page
    // (the gates and, or, not come in the world Bool: in the worlds after it they are known, not new)
    const fromBool = k => levels[k] instanceof Circuit && levels[k].root.dataset.group !== 'bool' ? ['circuit:and', 'circuit:or', 'circuit:not'] : []
    const newMoves = k => {
      const before = new Set([...levels.slice(0, k).flatMap(l => movesOf(l).map(m => m[0])), ...fromBool(k)])
      const seen = new Set()
      return movesOf(levels[k]).filter(m => !before.has(m[0]) && !seen.has(m[0]) && seen.add(m[0]))
    }
    const newItems = k => { const p = levels[k].proof; return p ? INVENTORY.filter(i => p.isNew(i) && i.kind !== 'lemma') : [] }
    // what a bubble of a tip points at: a new move or gate on the board (on a phone the gates may be
    // behind ＋), a new item in the inventory
    const visible = e => (e?.offsetParent || (e instanceof SVGElement && e.getClientRects().length) ? e : null)
    const atMove = (k, key) => () => {
      const name = key.slice(key.indexOf(':') + 1)
      return visible([...roots[k].querySelectorAll('[data-move]')].find(b => b.dataset.move.split(/\s+/)[0] === name && b.offsetParent))
        ?? (levels[k] instanceof Circuit ? visible(add) : null)
    }
    const atItem = (k, name) => () => visible([...roots[k].querySelectorAll('.pg-chip[data-item]')].find(b => b.dataset.item === name))
    // (the tip of a board, which comes by itself: no text of the level when it has bubbles at the board,
    // never the text of the world: `:::hint (anchor := "intro")` is its opening)
    const boardTip = k => {
      // (`:::hint (anchor := "old:not")`, without text: `not` is not new here, though new on this page)
      const old = [...roots[k].querySelectorAll(':scope > .pg-text > .pg-hint')].map(h => h.dataset.at).filter(a => a.startsWith('old:')).map(a => a.slice(4))
      const hinted = new Set([...boardHints(k).map(h => h.dataset.at).filter(a => a.startsWith('move:')).map(a => a.slice(5)), ...old])
      const at = [...levelHints(k), ...newMoves(k).filter(m => !hinted.has(m[0].slice(m[0].indexOf(':') + 1))).map(m => ({ head: tr('New in this level'), nodes: [moveCard(m)], anchor: atMove(k, m[0]) }))]
      return [...(packed(k) || at.length ? [] : [{ nodes: levelText(k) }]), ...at]
    }
    // (hints at an item of the inventory: `:::hint (anchor := "item:rfl")`; the tip that comes by
    // itself: no text of the proof when it has bubbles at the inventory)
    const proofTip = k => {
      const all = [...roots[k].querySelectorAll(':scope > .pg-text > .pg-hint')].filter(proofHint)
      const hints = all.filter(h => h.dataset.at.startsWith('item:')), hinted = new Set(hints.map(h => h.dataset.at.slice(5)))
      const at = h => () => (h.dataset.at.startsWith('word:') ? visible(roots[k].querySelector(`.pg-proof-statement .pg-word[data-word="${CSS.escape(h.dataset.at.slice(5))}"]`)) ?? visible(roots[k].querySelector('.pg-proof-statement'))
        : PROOF_AT[h.dataset.at] ? visible(roots[k].querySelector(PROOF_AT[h.dataset.at]) ?? document.querySelector(PROOF_AT[h.dataset.at])) : null)
      // (a new item with a hint of its own: the hint alone, without the card of the item)
      const steps = [...all.filter(h => !h.dataset.at.startsWith('item:')).map(h => ({ nodes: hintText(h), anchor: at(h) })), ...hints.filter(h => h.children.length).map(h => { const it = INVENTORY.find(i => i.name === h.dataset.at.slice(5)); return { head: it && newItems(k).includes(it) ? tr('New in this proof') : undefined, nodes: hintText(h), anchor: atItem(k, h.dataset.at.slice(5)) } }),
        ...cards(newItems(k).filter(it => !hinted.has(it.name)), k)]
      return steps
    }
    // (the new items as cards, one each; a package of four or more: one card with all of them)
    // (an empty hint at an item, `:::hint (anchor := "item:prob_iff")` with no text: no card for it)
    // (many new at once: one tip of the level, not pinned to one of them)
    // (in a level in Lean only, its text goes on top of that one card: one tip, not two)
    const itemHinted = k => new Set([...roots[k].querySelectorAll(':scope > .pg-text > .pg-hint')].map(h => h.dataset.at).filter(a => a.startsWith('item:')).map(a => a.slice(5)))
    const packed = k => levels[k] instanceof LeanOnly && newItems(k).filter(it => !itemHinted(k).has(it.name)).length >= 4
    const cards = (its, k) => its.length >= 4 ? [{ head: tr('New in this proof'), nodes: [...(packed(k) ? levelText(k) : []), ...[...its].sort(byShortName).map(itemCard)] }]
      : its.map(it => ({ head: tr('New in this proof'), nodes: [itemCard(it)], anchor: atItem(k, it.name) }))
    const tipsOff = () => { try { return localStorage.getItem('pg:tips') === 'off' } catch { return false } }
    const once = (key, f) => {
      if (tipsOff()) return
      try { if (localStorage.getItem(key)) return } catch {}
      f(() => { try { localStorage.setItem(key, '1') } catch {} })
    }
    // (a level with `:::hint (anchor := "none")`: no tip comes by itself on the board (in a level in Lean
    // only: none at all; in the proof of a board: only its anchored hints, not its text); the button
    // Tips still shows them)
    const quiet = k => !!roots[k].querySelector(':scope > .pg-text > .pg-hint[data-at="none"]')
    const pointing = k => levels[k] instanceof LeanOnly && proofTip(k).some(s => s.anchor)
    const showBoardTip = k => (quiet(k) || pointing(k)) ? (introSteps(k).length && once(`${levels[k].key}:intro`, mark => tipBox(tr('Tip'), introSteps(k), mark)))
      : once(`${levels[k].key}:tip`, mark => tipBox(tr('Tip'), [...introSteps(k), ...boardTip(k)], mark))
    const showProofTip = k => (quiet(k) && (levels[k] instanceof LeanOnly || !proofTip(k).some(s => s.anchor))) || once(`${levels[k].key}:proof-tip`, mark => tipBox(tr('Tip'), proofTip(k), mark))

    // the tool bar
    const undo = barButton('pg-undo', '↶', tr('Undo')), restart = barButton('pg-restart', '⟲', tr('Start over'), tr('Restart'))
    const tips = barButton('pg-tips-button', '💡', tr('Tips'))
    const next = barButton('pg-next-button', '›', tr('Next ›'), tr('Next'))
    const types = barButton('pg-types-button', '↑:', tr('Types at the arrows'), tr('Types'))
    // (the page after the last world is the Lexicon: no world, and so no Next at the last level, the user 2026-12-19)
    const nextWorld = [document.querySelector('nav.prev-next-buttons a[rel="next"]')].find(a => a && !/(^|\/)Lexicon\/?(#.*)?$/.test(a.getAttribute('href')))
    // On phones the gates of a circuit are behind ＋ (as in the IPM): a popover above the tool bar;
    // a tap takes a gate, a finger held on one drags it onto the board.
    const add = barButton('pg-add-button', '＋', tr('Add a gate'), tr('Gate')), pop = el('div', 'pg-popover')
    pop.hidden = true
    const closePop = () => { pop.hidden = true; pop.classList.remove('pg-pop-dragging'); add.setAttribute('aria-expanded', 'false') }
    const openPop = () => {
      const l = levels[current]
      const head = el('div', 'pg-pop-head'), close = el('button', 'pg-pop-close', '✕'), list = el('div', 'pg-pop-list')
      close.type = 'button'; close.setAttribute('aria-label', tr('Close')); close.addEventListener('click', closePop)
      head.append(el('span', 'pg-pop-title', tr('Add a gate')), close)
      for (const kind of l.paletteKinds) {
        const b = el('button', 'pg-move pg-gate-item')
        b.append(gateIcon(kind)); b.title = kind.startsWith('dist:') ? distName(kind.slice(5)) : tr(GATES[kind].label)
        b.type = 'button'; b.dataset.move = kind
        l.makePaletteDraggable(b, kind)
        list.append(b)
      }
      l.picked = closePop
      pop.replaceChildren(head, list)
      pop.hidden = false; add.setAttribute('aria-expanded', 'true')
    }
    add.addEventListener('click', () => (pop.hidden ? openPop() : closePop()))
    document.addEventListener('pointerdown', ev => { if (!pop.hidden && !pop.contains(ev.target) && !add.contains(ev.target)) closePop() })
    document.addEventListener('keydown', ev => { if (ev.key === 'Escape' && !pop.hidden) closePop() })
    undo.addEventListener('click', () => { const l = levels[current]; if (view() === 'proof') l.proof.back(); else l.undo() })
    restart.addEventListener('click', () => { const l = levels[current]; if (view() === 'proof') l.proof.restart(); else l.reset() })
    types.addEventListener('click', () => { try { localStorage.setItem('pg:types', typesOn() ? '0' : '1') } catch {}; refresh(); levels[current].proof?.update() })
    // (the button Tips: exactly the tips that come by themselves, in a quiet level too (where none
    // come by themselves); greyed out in a level without any)
    // (exactly what comes by itself, no more, the user: a tip that comes by itself can be had again
    // with the button, and there is no tip that only the button has; a quiet level has none)
    const autoBoard = k => (quiet(k) || pointing(k)) ? introSteps(k) : [...introSteps(k), ...boardTip(k)]
    const autoProof = k => (quiet(k) && (levels[k] instanceof LeanOnly || !proofTip(k).some(s => s.anchor))) ? [] : proofTip(k)
    const sameTips = k => (view() !== 'proof' ? autoBoard(k)
      : [...(levels[k] instanceof LeanOnly ? autoBoard(k) : []), ...autoProof(k), ...afterTipsNow(k), ...hypTips(k)]).filter(s => s.nodes.length)
    tips.addEventListener('click', () => { const t = sameTips(current); if (t.length) { tipBox(tr('Tips'), t); track('tips', roots[current], { view: view() }) } })
    tabBoard.addEventListener('click', () => setView('board'))
    // (the Lean proof of a board: open also before the board is solved, as every level is, the user)
    tabLean.addEventListener('click', () => setView('proof'))
    // Next: from the board to the Lean proof of the same level, from there to the next level
    const toLean = () => { const l = levels[current]; return !!l.proof && view() === 'board' && l.solved }
    const goNext = () => {
      if (toLean()) setView('proof')
      else if (current < levels.length - 1) show(current + 1)
      // (from the boss: the next world at its first level, with the world's tip, also when it was seen before, the user 2027-01-02)
      else if (nextWorld) { try { sessionStorage.setItem('worldTip', '1') } catch {} location.href = nextWorld.getAttribute('href').replace(/#.*$/, '') + '#level-1' }
    }
    next.addEventListener('click', goNext)
    // (the Lean line of a board is gone, the user: the inventory of a board are its gates)
    // (the slider for p, in the tool bar: in a board with coins p; the picture for this p)
    const pBox = el('label', 'pg-slider pg-bar-slider'), pIn = el('input'), pVal = el('span', 'pg-slider-val')
    pIn.type = 'range'; pIn.min = '0.05'; pIn.max = '0.95'; pIn.step = '0.05'
    pIn.addEventListener('input', () => {
      P = Number(pIn.value); try { localStorage.setItem('pg:p', pIn.value) } catch {}
      levels[current].render(); refresh()
    })
    pBox.title = tr('(only an example; the masses hold for every p)')
    pBox.append(pVal, pIn)
    const qBox = el('label', 'pg-slider pg-bar-slider'), qIn = el('input'), qVal = el('span', 'pg-slider-val')
    qIn.type = 'range'; qIn.min = '0.05'; qIn.max = '0.95'; qIn.step = '0.05'
    qIn.addEventListener('input', () => {
      QV = Number(qIn.value); try { localStorage.setItem('pg:q', qIn.value) } catch {}
      levels[current].render(); refresh()
    })
    qBox.title = tr('(only an example; the masses hold for every q)')
    qBox.append(qVal, qIn)
    // (the sliders together: on a phone one above the other, so that the buttons keep their room)
    const sliders = el('div', 'pg-sliders'); sliders.append(pBox, qBox)
    bar.append(undo, restart, sliders, add, types, tips, next)
    bar.before(pop)

    // (a boss or a mid-boss, by its text: it begins with *Boss…* or *Mid-boss…*; its dot has a thicker
    // rim, the user)
    const isBoss = x => /^(Mid-)?boss\b/i.test(x.root?.querySelector(':scope > .pg-text > .pg-lang-en > p:first-child > strong:first-child')?.textContent?.trim() ?? '')
    const refresh = () => {
      const l = levels[current], v = view()
      const dotAt = [...dots.children].indexOf(document.activeElement)
      dots.replaceChildren(...levels.map((x, k) => {
        // (half: the board solved, the proof not yet; a level in Lean only has no board, so no half)
        const half = !done(x) && x.solved && !(x instanceof LeanOnly)
        const d = el('button', 'pg-dot' + (done(x) ? ' pg-dot-done' : half ? ' pg-dot-half' : '') + (k === current ? ' pg-dot-current' : '') + (isBoss(x) ? ' pg-dot-boss' : ''))
        d.type = 'button'
        d.title = tr('Level {i} of {n}', { i: k + 1, n: levels.length })
        d.setAttribute('aria-label', d.title + (done(x) ? `, ${tr('solved')}` : half ? `, ${tr('board solved')}` : ''))
        if (k === current) d.setAttribute('aria-current', 'step')
        d.addEventListener('click', () => show(k))
        return d
      }))
      if (dotAt >= 0) dots.children[dotAt]?.focus({ preventScroll: true })
      levels.forEach(x => x.proof?.update())
      levelTitle.textContent = levelName(current)
      // (the part shown solved: the status line and the frame of the level green)
      // (what is on the screen now: after Start over no longer, though the level stays solved, ✓)
      const shownDone = v === 'proof' ? !!l.proof?.done : !!l.done
      // (a board solved, its proof in Lean still to do: the status says so; a circuit does itself)
      let st = (v === 'proof' ? l.proof.status() : l.status?.()) ?? ''
      if (toLean() && shownDone && !(l instanceof Circuit)) st = `${st} ${tr('Now prove it in Lean.')}`.trim()
      // (on a phone the task line is not shown: while the status has nothing to say, it says the task)
      if (!st && v === 'board' && PHONE()) st = roots[current].querySelector('.pg-task')?.textContent.trim() ?? ''
      if (status.textContent !== st) status.textContent = st
      status.classList.toggle('pg-status-done', shownDone)
      for (const x of levels) x.root.classList.toggle('pg-level-done', x === l && shownDone)
      undo.disabled = v === 'proof' ? !l.proof.canUndo : !l.canUndo
      tips.disabled = !sameTips(current).length
      restart.disabled = v === 'proof' ? !l.proof.canUndo : !(l.canReset ?? l.canUndo)
      types.hidden = v !== 'proof' || !typesHere(); types.setAttribute('aria-pressed', String(typesOn()))
      add.hidden = !(l instanceof Circuit) || v === 'proof'
      pBox.hidden = !(l instanceof Circuit && l.random) || v === 'proof'
      pIn.value = String(P); pVal.textContent = `p = ${P.toFixed(2)}`
      qBox.hidden = pBox.hidden || !l.coins?.some(c => /q/.test(c))
      qIn.value = String(QV); qVal.textContent = `q = ${QV.toFixed(2)}`
      if (add.hidden || pop.dataset.level !== String(current)) { closePop(); pop.dataset.level = String(current) }
      tabs.hidden = !l.proof || l instanceof LeanOnly
      tabBoard.textContent = `▦ ${tr('Board')}${l.solved ? ' ✓' : ''}`
      tabLean.textContent = `∀ Lean${l.proof?.proved ? ' ✓' : ''}`
      tabBoard.classList.toggle('pg-tab-on', v === 'board'); tabLean.classList.toggle('pg-tab-on', v === 'proof')
      tabBoard.classList.toggle('pg-tab-done', !!l.solved); tabLean.classList.toggle('pg-tab-done', !!l.proof?.proved)
      const last = current === levels.length - 1, lean2 = toLean()
      next.disabled = last && !nextWorld && !lean2
      next.style.display = next.disabled ? 'none' : ''
      // (Next names where it goes: to the proof of the board just solved, else on; and it is green only
      // when this level, or its board, is solved: before, it is a button like the others)
      const nextLabel = tr(lean2 ? 'To the proof ›' : last ? 'Next world ›' : 'Next ›')
      for (const e of next.querySelectorAll('.pg-lbl')) e.textContent = nextLabel
      for (const e of next.querySelectorAll('.pg-short')) e.textContent = tr(lean2 ? 'Proof' : 'Next')
      next.title = nextLabel
      next.classList.toggle('pg-next-ready', (lean2 || done(l)) && !next.disabled)
      next.classList.toggle('pg-glow', (lean2 || done(l)) && !next.disabled)
      const n = levels.filter(done).length
      if (n !== doneBefore) { doneBefore = n; worldMap() }
      progress()
    }
    let doneBefore = -1
    // (for the statistics: the time played at a level, counted while one taps or types, with pauses of
    // at most two minutes; sent when one leaves the level or the page; board and proof when first solved)
    let since = Date.now(), active = 0, playing = null
    const solvedNow = levels.map(l => [!!l.solved, done(l)])
    const tick = () => { const t = Date.now(); active += Math.min(t - since, 120000); since = t }
    const spent = () => {
      if (playing === null) return
      tick()
      if (active >= 1000) track('time', roots[playing], { secs: Math.round(active / 1000) })
      active = 0
    }
    for (const t of ['pointerdown', 'keydown']) document.addEventListener(t, tick, true)
    document.addEventListener('visibilitychange', () => { if (document.hidden) spent(); else since = Date.now() })
    window.addEventListener('pagehide', spent)
    const progress = () => levels.forEach((l, k) => {
      const [b, d] = solvedNow[k]
      if (l.solved && !b && !(l instanceof LeanOnly)) track('board', roots[k])
      if (done(l) && !d) track('solved', roots[k])
      solvedNow[k] = [!!l.solved, done(l)]
    })
    levels.forEach(l => { l.onRendered = () => { if (l === levels[current]) refresh() } })
    const show = k => {
      spent()
      current = Math.max(0, Math.min(levels.length - 1, k))
      playing = current; since = Date.now(); active = 0
      track('open', roots[current], { done: done(levels[current]) })
      roots.forEach((r, i) => { r.hidden = i !== current; r.classList.remove('pg-view-proof') })
      history.replaceState(null, '', `${location.pathname}${location.search}#level-${current + 1}`)
      try { localStorage.setItem(`pg:last:${siteRoot()}`, JSON.stringify({ href: `${location.pathname}#level-${current + 1}`, title: `${worldTitle.textContent} · ${levelName(current) || current + 1}` })) } catch {}
      levels[current].onShow?.()
      levels[current].render()
      if (levels[current] instanceof LeanOnly) { showBoardTip(current); setView('proof'); return }
      refresh()
      showBoardTip(current)
    }
    levels.forEach((l, k) => {
      l.onNextLevel = () => { if (levels[current] === l) goNext() }
      if (l.proof) l.proof.onLine = line => {
        const t = tacOf(line), steps = afterTips(k, t)
        if (steps.length && levels[current] === l) once(`${l.key}:after:${t}`, mark => tipBox(tr('Tip'), steps, mark))
        for (const h of hypTips(k)) if (levels[current] === l) once(`${l.key}:${h.key}`, mark => tipBox(tr('Tip'), [h], mark))
      }
    })
    // (in the proof, a character typed while the focus is on a button or nowhere goes to the input line,
    // not lost: after "To the proof ›" or a tap on a key; Enter and Space on a button stay the button's
    // only where there is no line to type in)
    document.addEventListener('keydown', ev => {
      if (ev.key.length !== 1 || ev.ctrlKey || ev.metaKey || ev.altKey || view() !== 'proof' || document.querySelector('.pg-tip-overlay')) return
      const f = document.activeElement
      if (f && f !== document.body && !f.matches('button, a')) return
      const box = levels[current].proof?.input
      if (box && box.offsetParent && !box.disabled) box.focus({ preventScroll: true })
    }, true)
    // ← and → go to the previous and next level (not while typing)
    document.addEventListener('keydown', ev => {
      if (ev.target.closest?.('input, textarea') || ev.altKey || ev.ctrlKey || ev.metaKey || document.querySelector('.pg-tip-overlay')) return
      // → as Next (the Lean proof first); ← back: from the proof to its board, else the level before
      if (ev.key === 'ArrowLeft') { if (view() === 'proof' && !(levels[current] instanceof LeanOnly)) setView('board'); else show(current - 1) }
      if (ev.key === 'ArrowRight' && !next.disabled) goNext()
    })
    try { localStorage.setItem(levelsKey(location.pathname), JSON.stringify(levels.map(l => [l instanceof LeanOnly ? 2 : l.proof ? 1 : 0, l.root.dataset.id]))) } catch {}
    try { if (sessionStorage.getItem('worldTip')) { sessionStorage.removeItem('worldTip'); for (const t of ['intro', 'tip', 'proof-tip']) localStorage.removeItem(`${levels[0].key}:${t}`) } } catch {}
    const fromHash = Number(/^#level-(\d+)$/.exec(location.hash)?.[1] ?? 0) - 1
    show(fromHash >= 0 ? fromHash : Math.max(0, levels.findIndex(l => !done(l))))
    // The stage fills the screen below the header; measured again when the window changes, without
    // scrolling (on phones the window changes when the address bar comes or goes, while one plays).
    let resizing
    const fit = () => {
      const top = stg.getBoundingClientRect().top + window.scrollY
      stg.style.height = `${Math.max(360, window.innerHeight - top - 8)}px`
    }
    window.scrollTo(0, 0)
    fit()
    window.addEventListener('resize', () => { clearTimeout(resizing); resizing = setTimeout(fit, 120) })
  }

  // ---------------------------------------------------------------- the map of the worlds

  // In place of the table of contents: a circle per world, one below the other, with the share of
  // its levels done (board solved, and proof proved where there is one), and lines along the way.
  // How many levels a world has, and which have a proof, is kept when its page is shown, and
  // fetched from its page once otherwise.
  Object.assign(DE, {
    'goals accomplished 🎉': 'Ziele erreicht 🎉', 'Board solved: now prove it in Lean.': 'Spielfeld gelöst: jetzt in Lean beweisen.',
    'Now prove it in Lean.': 'Jetzt in Lean beweisen.', 'To the proof ›': 'Zum Beweis ›',
    'solved': 'gelöst', 'board solved': 'Spielfeld gelöst', 'no answer in time': 'keine Antwort in der Zeit',
    'One tactic a line, from your inventory: no ";", no "<|>", no "by".': 'Eine Taktik pro Zeile, aus deinem Inventar: kein „;“, kein „<|>“, kein „by“.',
    'Wire from {x} to {y}': 'Leitung von {x} nach {y}', 'Output of {x}': 'Ausgang von {x}', 'Input {i} of {x}': 'Eingang {i} von {x}',
    'Field {t} of {x}': 'Feld {t} von {x}', 'Field {t}: {c}': 'Feld {t}: {c}', 'Row {k} on the board': 'Zeile {k} auf dem Spielfeld',
  })
  Object.assign(DE, { 'Start the game over': 'Spiel neu beginnen', 'Yes, delete': 'Ja, löschen', No: 'Nein',
    'Delete all progress in this browser?': 'Allen Fortschritt in diesem Browser löschen?', Worlds: 'Welten', 'Lexicon': 'Lexikon', '📖 Lexicon': '📖 Lexikon', '▶ Start': '▶ Start', '▶ Continue': '▶ Weiterspielen',
    'Continue: {w}': 'Weiter: {w}' })
  const siteRoot = () => new URL('.', document.baseURI).pathname
  const worldLinks = () => [...document.querySelectorAll('#toc .split-toc.book tr')].map(tr => {
    const a = tr.querySelector('a'); if (!a) return null
    return { a, num: tr.querySelector('.num')?.textContent.trim().replace(/\.$/, '') ?? '', path: new URL(a.href).pathname }
  }).filter(w => w && !/\/Lexicon\/$/.test(w.path))
  // (the levels of a world, kept for the map on the other pages: of each its kind and its name; the
  // version: when levels move between worlds, the cached lists are read anew)
  const levelsKey = path => `pg:levels46:${path}`
  // the worlds on a side way: which world they come after (not the one above them on the map)
  // The map as a graph, as in verso-nng: each world with the worlds it needs (else the one before it),
  // a branch in a column of its own, the names to the right of the tree.
  const PREDS = { 'ENNReal': [], 'Discrete': ['Bool', 'ENNReal'], 'Unit-Interval': [], 'Bernoulli': ['Discrete', 'Unit-Interval'], 'Binomial': ['Bernoulli'] }
  // (Hypergeometric under Uniform only, the world before it, the user 2026-12-19)
  const COLUMN = { 'ENNReal': 1, 'Unit-Interval': 1 }
  const fetched = new Set()
  function worldMap() {
    const toc = document.querySelector('#toc'), worlds = worldLinks()
    if (!toc || !worlds.length) return
    const info = w => { try { return JSON.parse(localStorage.getItem(levelsKey(w.path))) } catch { return null } }
    // (and once per visit anew: the levels of a world kept from before were stale after levels came in, Map 7 of 13 until
    // the world was opened, a playthrough 2026-12-30)
    const fresh = w => { try { return sessionStorage.getItem(`pg:fresh:${w.path}`) } catch { return '1' } }
    for (const w of worlds) if ((!info(w) || !fresh(w)) && !fetched.has(w.path)) {
      fetched.add(w.path)
      try { sessionStorage.setItem(`pg:fresh:${w.path}`, '1') } catch {}
      fetch(w.a.href.replace(/#.*$/, '')).then(r => r.text()).then(html => {
        const doc = new DOMParser().parseFromString(html, 'text/html')
        const roots = [...doc.querySelectorAll('.pg-level')], ids = levelIds(roots)
        const levels = roots.map((r, i) => [r.classList.contains('pg-leanonly') ? 2 : r.dataset.proof ? 1 : 0, ids[i]])
        try { localStorage.setItem(levelsKey(w.path), JSON.stringify(levels)) } catch {}
        worldMap()
      }).catch(() => {})
    }
    const ls = k => { try { return localStorage.getItem(k) } catch { return null } }
    const count = w => {
      const levels = info(w)
      if (!levels) return null
      // (a level in Lean only: solved when its proof is; 2 in the list, 1 a level with a proof, 0 one without)
      moveKeys(w.path, levels.map(l => l[1]))
      return [levels.filter(([kind, id]) => (kind === 2 || ls(`pg:${w.path}:${id}`) === '1') && (!kind || ls(`pg:${w.path}:${id}:proofd`) === '1')).length, levels.length]
    }
    const slug = w => /([^/]+)\/$/.exec(w.path)?.[1] ?? ''
    const r = 16, dx = 36, dy = 54, x0 = 22, y0 = 24
    const col = w => COLUMN[slug(w)] ?? 0
    const cols = Math.max(...worlds.map(col)) + 1
    const at = i => ({ x: x0 + col(worlds[i]) * dx, y: y0 + i * dy })
    const lx = x0 + (cols - 1) * dx + r + 9
    const W2 = 250, H = y0 + (worlds.length - 1) * dy + 30
    const map = svg('svg', { viewBox: `0 0 ${W2} ${H}`, class: 'pg-map' })
    const finished = w => { const c = count(w); return !!(c && c[1] && c[0] === c[1]) }
    // the ways: from each world it needs (a straight line in a column, an S between columns)
    worlds.forEach((w, i) => {
      const preds = PREDS[slug(w)] ?? (i > 0 ? [slug(worlds[i - 1])] : [])
      for (const p of preds) {
        const j = worlds.findIndex(v => slug(v) === p)
        if (j < 0) continue
        // (over more than one row: the S in the first row, then straight down in the column of the world, so
        // that the way does not touch the worlds in between)
        const a = at(j), b = at(i), m = a.y + dy / 2, e = a.y + dy
        map.append(svg('path', { class: 'pg-map-edge' + (finished(worlds[j]) ? ' pg-map-edge-done' : ''),
          d: a.x === b.x ? `M${a.x},${a.y}L${b.x},${b.y}` : `M${a.x},${a.y}C${a.x},${m} ${b.x},${m} ${b.x},${e}L${b.x},${b.y}` }))
      }
    })
    worlds.forEach((w, i) => {
      const { x, y } = at(i), c = count(w), frac = c && c[1] ? c[0] / c[1] : 0
      const name = w.a.textContent.trim()
      const g = svg('a', { href: w.a.getAttribute('href').replace(/#.*$/, ''), class: 'pg-map-world' + (w.path === location.pathname ? ' pg-map-here' : '') + (c && c[0] === c[1] && c[1] ? ' pg-map-done' : '') })
      g.append(svg('title', {}, c ? `${name}: ${c[0]}/${c[1]}` : name))
      g.append(svg('circle', { cx: x, cy: y, r, class: 'pg-map-disc' }))
      if (frac > 0 && frac < 1) {
        const t = 2 * Math.PI * frac, ex = x + r * Math.sin(t), ey = y - r * Math.cos(t)
        g.append(svg('path', { d: `M${x},${y - r} A${r},${r} 0 ${frac > 0.5 ? 1 : 0} 1 ${ex},${ey}`, class: 'pg-map-ring' }))
      }
      // (the worlds before chance have no number: a sign of their own)
      const sign = /Bool\/$/.test(w.path) ? '∧' : /Discrete\/$/.test(w.path) ? 'P' : /ENNReal\/$/.test(w.path) ? '∞' : /Unit-Interval\/$/.test(w.path) ? 'I' : '•'
      // (the worlds of chance: a sign of their own too; a ring for the coin)
      const SIGNS = { 'Bernoulli': '€', 'Binomial': 'B', 'Hypergeometric': 'H', 'Uniform': 'U' }
      const ws = slug(w)
      if (ws === 'Bernoulli') g.append(svg('circle', { cx: x, cy: y, r: r - 4, class: 'pg-map-coin' }))
      g.append(svg('text', { x, y: y + 5.5, 'text-anchor': 'middle', class: 'pg-map-n' + (/^Discrete$/.test(ws) ? ' pg-map-bf' : '') }, SIGNS[ws] ?? (/^Discrete$/.test(ws) ? 'P' : w.num || sign)))
      // (a long name in two lines: *Mehrstufige Experimente* does not fit beside the tree)
      const two = name.length > 18 && name.includes(' ') ? [name.slice(0, name.indexOf(' ')), name.slice(name.indexOf(' ') + 1)] : null
      if (two) two.forEach((t, j) => g.append(svg('text', { x: lx, y: y - 8 + 13 * j, class: 'pg-map-name' }, t)))
      else g.append(svg('text', { x: lx, y: y - 1, class: 'pg-map-name' }, name))
      g.append(svg('text', { x: lx, y: two ? y + 18 : y + 13, class: 'pg-map-count' }, c ? `${c[0]}/${c[1]}` : ''))
      map.append(g)
    })
    toc.querySelector('.pg-worlds')?.remove()
    const box = el('div', 'pg-worlds')
    box.append(el('div', 'pg-worlds-title', tr('Worlds')), map)
    const lex = [...document.querySelectorAll('#toc a')].find(a => /\/Lexicon\/$/.test(new URL(a.href).pathname))
    if (lex) {
      const t = el('a', 'pg-map-lexicon' + (new URL(lex.href).pathname === location.pathname ? ' pg-map-here' : ''), tr('📖 Lexicon'))
      t.href = lex.getAttribute('href').replace(/#.*$/, '')
      box.append(t)
    }
    // (reload: an app on the home screen of a phone has no button of its own for it)
    const rl = el('a', 'pg-map-lexicon pg-map-reload', tr('↻ Reload'))
    rl.href = '#'; rl.addEventListener('click', ev => { ev.preventDefault(); location.reload() })
    box.append(rl)
    // (small, under the worlds: who holds the game, and its legal notice, in a box of the game)
    const legal = el('div', 'pg-legal'), imp = el('a', '', tr('Legal notice'))
    imp.href = '#'; imp.addEventListener('click', ev => { ev.preventDefault(); tipBox(tr('Legal notice'), [{ nodes: legalNotice(), full: true }]) })
    // (and who wrote it, for feedback; the user, 2026-12-12)
    const con = el('a', '', tr('Contact'))
    con.href = '#'; con.addEventListener('click', ev => { ev.preventDefault(); tipBox(tr('Contact'), [{ nodes: contactNotice(), full: true }]) })
    legal.append('© 2026 Mathlib Initiative · ', imp, ' · ', con)
    box.append(legal)
    ;(toc.querySelector('.first') ?? toc).prepend(box)
    toc.classList.add('pg-has-map')
  }

  Object.assign(DE, { '↻ Reload': '↻ Neu laden' })
  // A new version of the game, after a deploy: when the page comes back into sight (an app on the home
  // screen has no reload), the game asks the server whether the page has changed; if so, it reloads,
  // in the same level (the progress is in the browser's storage, the level in the address).
  ;(() => {
    if (!/^https?:$/.test(location.protocol)) return
    const stamp = async () => {
      try { const r = await fetch(location.pathname, { method: 'HEAD', cache: 'no-store' }); return r.ok ? (r.headers.get('etag') ?? r.headers.get('last-modified')) : null } catch { return null }
    }
    let first = null, at = Date.now()
    stamp().then(x => { first = x })
    document.addEventListener('visibilitychange', async () => {
      if (document.hidden || !first || Date.now() - at < 30000) return
      at = Date.now()
      const now = await stamp()
      if (now && now !== first && !document.hidden) location.reload()
    })
  })()

  // The legal notice (Impressum): the game is a commissioned work of the Mathlib Initiative (from its
  // site, mathlib-initiative.org: its terms of use and its contact page)
  const legalNotice = () => {
    const link = (href, text) => { const a = el('a', '', text); a.href = href; a.target = '_blank'; a.rel = 'noopener'; return a }
    const p = (...xs) => { const e = el('p'); e.append(...xs); return e }
    return [
      p(el('strong', '', tr('Provider')), el('br'), 'Mathlib Initiative', el('br'), tr('a program of Renaissance Philanthropy'), el('br'),
        '160 Alewife Brook Pkwy #1212', el('br'), 'Cambridge, MA 02138-1121, USA'),
      p(el('strong', '', tr('Contact')), el('br'), tr('Email:') + ' ', link('mailto:info@mathlib-initiative.org', 'info@mathlib-initiative.org'), el('br'),
        tr('Web:') + ' ', link('https://mathlib-initiative.org', 'mathlib-initiative.org')),
      p(tr('The probability game is a commissioned work for the Mathlib Initiative. © 2026 Mathlib Initiative.')),
    ]
  }

  // The contact: the author, and that feedback is welcome
  const contactNotice = () => {
    const p = (...xs) => { const e = el('p'); e.append(...xs); return e }
    const mail = el('a', '', 'Peter.pfaffelhuber@stochastik.uni-freiburg.de'); mail.href = 'mailto:Peter.pfaffelhuber@stochastik.uni-freiburg.de'
    return [
      p(el('strong', '', tr('Author')), el('br'), 'Peter Pfaffelhuber', el('br'), mail),
      p(tr('Feedback is always welcome.')),
    ]
  }
  Object.assign(DE, { 'Author': 'Autor', 'Feedback is always welcome.': 'Rückmeldungen sind immer willkommen.' })

  // The whole game from scratch: all that this browser stored of it (the levels solved, the boards, the
  // proofs) goes; the settings (language, tips, the p of the picture) stay. Asked on the page first.
  function resetControl() {
    const wipe = el('div', 'pg-start-reset'), ask = () => {
      const b = el('button', 'pg-start-reset-button', '⟲ ' + tr('Start the game over')); b.type = 'button'
      b.addEventListener('click', () => {
        const yes = el('button', 'pg-start-reset-yes', tr('Yes, delete')), no = el('button', 'pg-start-reset-no', tr('No'))
        yes.type = no.type = 'button'
        yes.addEventListener('click', () => {
          const root = siteRoot()
          try { for (const k of Object.keys(localStorage)) if (k.startsWith(`pg:${root}`) || k === `pg:last:${root}`) localStorage.removeItem(k) } catch {}
          location.href = root
        })
        no.addEventListener('click', ask)
        wipe.replaceChildren(el('div', 'pg-start-reset-q', tr('Delete all progress in this browser?')), yes, ' ', no)
      })
      wipe.replaceChildren(b)
    }
    ask()
    return wipe
  }

  // The front page: one button, which starts at the first world or goes on where one left off.
  function startButton() {
    if (document.querySelector('.pg-level, .pg-lexicon') || location.pathname.replace(/index\.html$/, '') !== siteRoot()) return
    const first = worldLinks()[0], h1 = document.querySelector('main h1')
    if (!first || !h1) return
    let last = null
    try { last = JSON.parse(localStorage.getItem(`pg:last:${siteRoot()}`)) } catch {}
    const box = el('div', 'pg-start')
    const go = el('a', 'pg-start-button', last ? tr('▶ Continue') : tr('▶ Start'))
    go.href = last?.href ?? first.a.getAttribute('href').replace(/#.*$/, '')
    box.append(go)
    if (last) {
      box.append(el('div', 'pg-start-where', tr('Continue: {w}', { w: last.title })))
      box.append(resetControl())
    }
    // (title and button on the left, the Galton board on the right of them; on phones without the board)
    const hero = el('div', 'pg-hero'), text = el('div', 'pg-hero-text')
    h1.before(hero)
    text.append(h1, box)
    hero.append(text, galtonBoard())
    document.documentElement.classList.add('pg-front')
  }

  // The logo of the front page (the user): a Galton board. Balls fall through 8 rows of pegs, at each
  // peg left or right with probability ½, and pile up in the bins as the binomial distribution, the
  // goal of the game; the dashed line is the expected pile. When a bin is full, the board empties and
  // starts again. A tap drops some balls more. Without motion (reduced motion): the piles, at rest.
  Object.assign(DE, { 'A Galton board: balls fall through rows of pegs and pile up as a binomial distribution':
    'Ein Galtonbrett: Kugeln fallen durch Reihen von Nägeln und häufen sich zur Binomialverteilung' })
  function galtonBoard() {
    const N = 8, W = 240, HT = 272, dx = 24, cx = W / 2, top = 30, dy = 18
    const binsTop = top + (N - 1) * dy + 14, floor = HT - 4, br = 4.4, step = 9
    const fits = Math.floor((floor - binsTop) / step), full = fits - 2
    const pmf = [...Array(N + 1)].map((_, k) => { let c = 1; for (let i = 0; i < k; i++) c = c * (N - i) / (i + 1); return c / 2 ** N })
    const cv = el('canvas', 'pg-galton'), dpr = Math.min(window.devicePixelRatio || 1, 3)
    cv.width = W * dpr; cv.height = HT * dpr
    cv.setAttribute('role', 'img')
    cv.setAttribute('aria-label', tr('A Galton board: balls fall through rows of pegs and pile up as a binomial distribution'))
    const g = cv.getContext('2d'); g.scale(dpr, dpr)
    const node = (r, k) => [cx + (k - r / 2) * dx, top + r * dy - 7.5]
    const binX = k => cx + (k - N / 2) * dx
    const ball = (x, y) => { g.beginPath(); g.arc(x, y, br, 0, 2 * Math.PI); g.fill() }
    let balls = [], landed = Array(N + 1).fill(0), taken = Array(N + 1).fill(0), phase = 'run', wait = 0, next = 0, fade = 1
    const draw = () => {
      g.clearRect(0, 0, W, HT)
      g.lineCap = 'round'
      // the funnel, the bins and the pegs
      g.strokeStyle = '#2b3a55'; g.lineWidth = 2
      g.beginPath(); g.moveTo(cx - 24, 1); g.lineTo(cx - 6, 14); g.moveTo(cx + 24, 1); g.lineTo(cx + 6, 14); g.stroke()
      g.strokeStyle = '#92a2c1'; g.lineWidth = 1.5; g.beginPath()
      for (let k = 0; k <= N + 1; k++) { const x = binX(k) - dx / 2; g.moveTo(x, binsTop); g.lineTo(x, floor) }
      g.moveTo(binX(0) - dx / 2, floor); g.lineTo(binX(N) + dx / 2, floor); g.stroke()
      g.fillStyle = '#2b3a55'
      for (let r = 0; r < N; r++) for (let k = 0; k <= r; k++) { g.beginPath(); g.arc(cx + (k - r / 2) * dx, top + r * dy, 2.6, 0, 2 * Math.PI); g.fill() }
      // the expected piles, for as many balls as have landed
      const total = landed.reduce((a, b) => a + b, 0)
      if (total) {
        g.save(); g.globalAlpha = 0.45 * fade; g.setLineDash([3, 3]); g.strokeStyle = '#2b3a55'; g.lineWidth = 1.2; g.beginPath()
        pmf.forEach((p, k) => { const y = Math.max(binsTop - 4, floor - total * p * step); k ? g.lineTo(binX(k), y) : g.moveTo(binX(k), y) })
        g.stroke(); g.restore()
      }
      g.fillStyle = '#3f5378'
      g.globalAlpha = fade
      landed.forEach((c, k) => { for (let h = 0; h < Math.min(c, fits); h++) ball(binX(k), floor - br - h * step) })
      g.globalAlpha = 1
      for (const b of balls) {
        const s = b.s, x = b.x0 + (b.x1 - b.x0) * s
        const y = b.fall ? b.y0 + (b.y1 - b.y0) * s * s : b.y0 + (b.y1 - b.y0) * s - (b.r > 0 ? 5 * Math.sin(Math.PI * s) : 0)
        ball(x, y)
      }
    }
    if (matchMedia('(prefers-reduced-motion: reduce)').matches) {
      landed = pmf.map(p => Math.round(p / pmf[N / 2] * full)); draw(); return cv
    }
    const hop = (b, r, k, from) => { const [x1, y1] = node(r, k); Object.assign(b, { r, k, x0: from[0], y0: from[1], x1, y1, s: 0, dur: r ? 170 : 240, fall: false }) }
    const spawn = () => { const b = {}; hop(b, 0, 0, [cx, 3]); balls.push(b) }
    const arrive = b => {
      if (b.fall) { landed[b.k]++; b.done = true }
      else if (b.r < N) hop(b, b.r + 1, b.k + (Math.random() < 0.5 ? 0 : 1), [b.x1, b.y1])
      else {
        const h = taken[b.k]++
        if (h >= fits) { b.done = true; return }
        if (h + 1 >= full) phase = 'full'
        const y = floor - br - h * step
        Object.assign(b, { x0: b.x1, y0: b.y1, y1: y, s: 0, dur: 110 + (y - b.y1) * 2.4, fall: true })
      }
    }
    cv.addEventListener('click', () => { if (phase === 'run') for (let i = 0; i < 6; i++) setTimeout(spawn, i * 80) })
    let last = 0
    const frame = t => {
      if (!cv.isConnected) return
      // (not shown, on a phone: nothing to do)
      if (!cv.offsetWidth) { last = 0; requestAnimationFrame(frame); return }
      const dt = Math.min(50, last ? t - last : 16); last = t
      for (const b of balls) { b.s = Math.min(1, b.s + dt / b.dur); if (b.s >= 1) arrive(b) }
      balls = balls.filter(b => !b.done)
      if (phase === 'run' && (next -= dt) <= 0) { spawn(); next = 220 + Math.random() * 140 }
      if (phase === 'full' && !balls.length && (wait += dt) > 1600) phase = 'fade'
      if (phase === 'fade' && (fade -= dt / 700) <= 0) {
        landed.fill(0); taken.fill(0); fade = 1; wait = 0; phase = 'run'
      }
      draw()
      requestAnimationFrame(frame)
    }
    requestAnimationFrame(frame)
    return cv
  }

  // ---------------------------------------------------------------- the lexicon

  // Every building block of the circuits (with its picture), and every tactic and rule that a level
  // brings; the same texts as in the tips.
  Object.assign(DE, {
    'Building blocks of the circuits': 'Bausteine der Schaltpläne', 'Tactics and rules': 'Taktiken und Regeln',
    'Rules': 'Regeln', 'Your lemmas': 'Deine Lemmas',
  })
  function lexicon() {
    const box = document.querySelector('.pg-lexicon')
    if (!box) return
    const parts = []
    const group = (title, cards) => { if (cards.length) parts.push(el('h2', '', title), ...cards.map(moveCard)) }
    // the gates of the circuits (all worlds of coins and circuits are played as circuits)
    group(tr('Building blocks of the circuits'), ['not', 'and', 'or', 'toNat', 'plus']
      .map(g => ['circuit:' + g, tr(GATES[g].label), gateIcon(g)]))
    {
      parts.push(el('h2', '', tr('Tactics and rules')))
      // what the levels bring (ProbGame/Level.lean)
      let items = new Set()
      try { items = new Set(JSON.parse(box.dataset.items ?? '[]')) } catch {}
      const shown = INVENTORY.filter(i => items.has(i.name))
      for (const [kind, title] of [['tactic', tr('Tactics')], ['rule', tr('Rules')], ['lemma', tr('Your lemmas')]]) {
        const items = shown.filter(i => i.kind === kind)
        if (!items.length) continue
        parts.push(el('h3', '', title))
        for (const it of items) {
          const card = el('div', 'pg-tip-item')
          const text = LANG === 'de' ? it.de ?? it.deb : it.en ?? it.enb
          card.append(el('b', '', it.name + ' '), el('code', 'pg-inv-sig', it.sig ?? ''), el('div', '', text ?? ''))
          parts.push(card)
        }
      }
    }
    box.replaceChildren(...parts)
  }

  function init() {
    try {
      applyLang()
      translatePage()
      languageSwitch()
      homeButton()
      stage()
      lexicon()
      startButton()
      worldMap()
    } finally { requestAnimationFrame(booted) }
  }
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init)
  else init()
})()
