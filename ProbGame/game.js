// The probability game: distributions as bar charts, moves as maps, the result as the image measure.
//
// Each `.pg-level` (from `::::level` in ProbGame/Level.lean) has a start distribution, a target and
// the moves offered. A distribution is a space ('bool', 'nat', 'int') with masses on its points that
// are polynomials in p (with exact fractions: the same for every p); the picture draws them for an example p,
// which a slider changes; a move is a map, and applying it pushes the distribution forward: the mass of each
// point goes to its image (animated), where it adds up with the masses of the other points of the
// same image. A tapped bar shows its preimage. The level is solved when the distribution is the
// target; its Lean statement (for every p) is then shown. A world page shows one level at a time,
// with a dot per level above it; progress is kept in the browser.
(function () {
  'use strict'

  // ---------------------------------------------------------------- language

  // English, unless the player chose German with the switch EN | DE (not the browser's language).
  let LANG = 'en'
  try { LANG = localStorage.getItem('pg:lang') ?? 'en' } catch {}
  // (the world *Coins that Wait* is called *Multi-Stage Experiments* since 2026-11-26: its progress moves along)
  try {
    const o = '/Coins-that-Wait/', n = '/Multi-Stage-Experiments/'
    for (const k of Object.keys(localStorage)) {
      const v = localStorage.getItem(k)
      if (!k.startsWith('pg:') || !(k.includes(o) || v?.includes(o))) continue
      const k2 = k.split(o).join(n)
      if (k2 === k || localStorage.getItem(k2) === null) localStorage.setItem(k2, v.split(o).join(n))
      if (k2 !== k) localStorage.removeItem(k)
    }
  } catch {}
  // (*Masses* has a new level 8, `map_bool`, since 2026-11-27: the progress of the levels from 8 on moves one up)
  try {
    if (!localStorage.getItem('pg:moved:masses-map-bool')) {
      const re = /^pg:(\/[^/]+\/Masses\/):(\d+)((?::.*)?)$/
      const keys = Object.keys(localStorage).map(k => [k, re.exec(k)]).filter(([, m]) => m && Number(m[2]) >= 7)
      for (const [k, m] of keys.sort((a, b) => b[1][2] - a[1][2])) { localStorage.setItem(`pg:${m[1]}:${Number(m[2]) + 1}${m[3]}`, localStorage.getItem(k)); localStorage.removeItem(k) }
      localStorage.setItem('pg:moved:masses-map-bool', '1')
    }
  } catch {}
  // (*Bool* has a new level 12, `(b == b) = true`, since 2026-11-27: the progress of the levels from 12 on moves one up)
  try {
    if (!localStorage.getItem('pg:moved:bool-beq')) {
      const re = /^pg:(\/[^/]+\/Circuits\/):(\d+)((?::.*)?)$/
      const keys = Object.keys(localStorage).map(k => [k, re.exec(k)]).filter(([, m]) => m && Number(m[2]) >= 11)
      for (const [k, m] of keys.sort((a, b) => b[1][2] - a[1][2])) { localStorage.setItem(`pg:${m[1]}:${Number(m[2]) + 1}${m[3]}`, localStorage.getItem(k)); localStorage.removeItem(k) }
      localStorage.setItem('pg:moved:bool-beq', '1')
    }
  } catch {}
  // (since 2026-11-28: the rules that simp and the later worlds use are proved first. New levels in Bool
  // (four truth tables after `cond_false`, De Morgan `Bool.not_and` before `or_eq`), One Coin (`add_zero`), Two Coins
  // (`one_mul`, `zero_mul`), Laws of do (`dirac_bind`, `bind_bind`, and `eq_symm_of_add` before the boss);
  // Counting loses its levels 5 to 7 and 10, which brought these rules. Per world: [from, by] moves the progress
  // of the levels from `from` on (counted from 0) by `by`; by null drops it.)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-28')) {
      const MOVES = { Circuits: [[10, 4], [13, 1]], 'One-Coin': [[3, 1]], 'Two-Coins': [[3, 2]], 'Laws-of--do': [[3, 2], [12, 1]],
        Counting: [[4, null], [5, null], [6, null], [7, -3], [9, null], [10, -1]] }
      const re = /^pg:(\/[^/]+\/)([^/]+)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), mv = m && MOVES[m[2]]
        if (!mv) continue
        const i = Number(m[3]); let j = i, drop = false
        for (const [from, by] of mv) if (by === null ? i === from : i >= from) { if (by === null) drop = true; else j += by }
        moved.push([k, drop ? null : `pg:${m[1]}${m[2]}/:${j}${m[4]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-28', '1')
    }
  } catch {}
  // (since 2026-11-29: the tests `beq_true`, `Bool.true_beq` (Masses 6, 7) and `Bool.false_beq` (a rule in
  // Maps) are levels in Bool, after `beq_self_eq_true`)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29')) {
      const MOVES = { Circuits: [[16, 3]], Masses: [[5, null], [6, null], [7, -2]] }
      const re = /^pg:(\/[^/]+\/)([^/]+)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), mv = m && MOVES[m[2]]
        if (!mv) continue
        const i = Number(m[3]); let j = i, drop = false
        for (const [from, by] of mv) if (by === null ? i === from : i >= from) { if (by === null) drop = true; else j += by }
        moved.push([k, drop ? null : `pg:${m[1]}${m[2]}/:${j}${m[4]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29', '1')
    }
  } catch {}
  // (since 2026-11-29: `p + σ p = 1` is a rule, given in Masses 3, where the player proves `Ber_total`
  // with it; the level `add_symm_eq_one` in One Coin (8) is gone)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29b')) {
      const MOVES = { Masses: [[2, 1]], 'One-Coin': [[7, null], [8, -1]] }
      const re = /^pg:(\/[^/]+\/)([^/]+)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), mv = m && MOVES[m[2]]
        if (!mv) continue
        const i = Number(m[3]); let j = i, drop = false
        for (const [from, by] of mv) if (by === null ? i === from : i >= from) { if (by === null) drop = true; else j += by }
        moved.push([k, drop ? null : `pg:${m[1]}${m[2]}/:${j}${m[4]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29b', '1')
    }
  } catch {}
  // (since 2026-11-29: Masses 9 (`map_true` for always true) and 11 (`mass_total` after a move) are gone,
  // special cases of the level before; `exact` comes in `mass_le_one`)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29c')) {
      const MOVES = { Masses: [[8, null], [9, -1], [10, null], [11, -1]] }
      const re = /^pg:(\/[^/]+\/)([^/]+)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), mv = m && MOVES[m[2]]
        if (!mv) continue
        const i = Number(m[3]); let j = i, drop = false
        for (const [from, by] of mv) if (by === null ? i === from : i >= from) { if (by === null) drop = true; else j += by }
        moved.push([k, drop ? null : `pg:${m[1]}${m[2]}/:${j}${m[4]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29c', '1')
    }
  } catch {}
  // (since 2026-11-29: Masses is DiscreteMeasure, about any P with [Prob P], with pure; everything about
  // coins is in One Coin. Each old level [world, index] goes to its new place; null: the level is gone.)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29d')) {
      const M = 'DiscreteMeasure', C = 'One-Coin'
      const TO = {
        Masses: [[C, 0], [C, 1], [C, 2], [C, 3], null, [M, 2], [M, 11], [M, 12], [M, 3], [M, 5], [M, 6], [C, 7]],
        'One-Coin': [[M, 4], [M, 7], null, [M, 8], [M, 9], [M, 10], [C, 4], [M, 0], null, [M, 1], null, [M, 13], [C, 6], [C, 8]] }
      const re = /^pg:(\/[^/]+\/)([^/]+)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), to = m && TO[m[2]]
        if (!to) continue
        const t = to[Number(m[3])]
        moved.push([k, t ? `pg:${m[1]}${t[0]}/:${t[1]}${m[4]}` : null, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29d', '1')
    }
  } catch {}
  // (since 2026-11-29: the sums over Bool (`Fintype.sum_bool`, new: `tsum_bool`) are in Bool, after
  // `Bool.false_beq`; DiscreteMeasure starts with `mass_total`, the levels of `pure` come after `bool_ext`)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29e')) {
      const M = 'DiscreteMeasure', B = 'Circuits'
      const TO = { DiscreteMeasure: [[M, 8], [M, 9], [B, 19], [M, 0], [M, 1], [M, 2], [M, 3], [M, 4], [M, 5], [M, 6], [M, 7], [M, 10], [M, 11], [M, 12], [M, 13]] }
      const re = /^pg:(\/[^/]+\/)([^/]+)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k)
        if (!m) continue
        const i = Number(m[3])
        let t = null
        if (m[2] === 'Circuits') { if (i < 19) continue; t = [B, i + 2] }
        else if (TO[m[2]]) t = TO[m[2]][i] ?? null
        else continue
        moved.push([k, t ? `pg:${m[1]}${t[0]}/:${t[1]}${m[4]}` : null, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29e', '1')
    }
  } catch {}
  // (since 2026-11-29: a world ENNReal, between Bool and DiscreteMeasure, for computing with masses; it
  // takes `tsub_self`/`tsub_zero` and `add_zero` from DiscreteMeasure, `one_mul` and `zero_mul` from Two Coins)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29f')) {
      const E = 'ENNReal', M = 'DiscreteMeasure', T = 'Two-Coins'
      const TO = {
        DiscreteMeasure: [[M, 0], [M, 1], [M, 2], [M, 3], [E, 6], [E, 1], [M, 4], [M, 5], [M, 6], [M, 7], [M, 8], [M, 9], [M, 10], [M, 11]],
        'Two-Coins': [[T, 0], [T, 1], [T, 2], [E, 3], [E, 4], [T, 3], [T, 4], [T, 5], [T, 6], [T, 7]] }
      const re = /^pg:(\/[^/]+\/)([^/]+)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), to = m && TO[m[2]]
        if (!to) continue
        const t = to[Number(m[3])]
        moved.push([k, t ? `pg:${m[1]}${t[0]}/:${t[1]}${m[4]}` : null, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29f', '1')
    }
  } catch {}
  // (since 2026-11-29: ENNReal 8, `∞ + b - ∞ = 0`, is gone; `top_add` comes with the next level)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29g')) {
      const MOVES = { ENNReal: [[7, null], [8, -1]] }
      const re = /^pg:(\/[^/]+\/)([^/]+)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), mv = m && MOVES[m[2]]
        if (!mv) continue
        const i = Number(m[3]); let j = i, drop = false
        for (const [from, by] of mv) if (by === null ? i === from : i >= from) { if (by === null) drop = true; else j += by }
        moved.push([k, drop ? null : `pg:${m[1]}${m[2]}/:${j}${m[4]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29g', '1')
    }
  } catch {}
  // (since 2026-11-29: `map_id` (Maps 3) is in DiscreteMeasure, after `map_true`; `map_dirac` is the boss there)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29h')) {
      const M = 'DiscreteMeasure', A = 'Maps'
      const TO = { DiscreteMeasure: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 11].map(j => [M, j]), Maps: [[A, 0], [A, 1], [M, 10], [A, 2], [A, 3], [A, 4], [A, 5], [A, 6]] }
      const re = /^pg:(\/[^/]+\/)([^/]+)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), to = m && TO[m[2]]
        if (!to) continue
        const t = to[Number(m[3])]
        moved.push([k, t ? `pg:${m[1]}${t[0]}/:${t[1]}${m[4]}` : null, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29h', '1')
    }
  } catch {}
  // (since 2026-11-29: ENNReal has a level for `add_symm_eq_one` and `mass_one` (before from One Coin), before its boss)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29i')) {
      const re = /^pg:(\/[^/]+\/)ENNReal\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k)
        if (m && Number(m[2]) >= 10) moved.push([k, `pg:${m[1]}ENNReal/:${Number(m[2]) + 1}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29i', '1')
    }
  } catch {}
  // (since 2026-11-29: One Coin 4, both masses with `∧`, is gone; `constructor` comes in Binomial 2)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29j')) {
      const re = /^pg:(\/[^/]+\/)One-Coin\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), i = m && Number(m[2])
        if (m && i >= 3) moved.push([k, i === 3 ? null : `pg:${m[1]}One-Coin/:${i - 1}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29j', '1')
    }
  } catch {}
  // (since 2026-11-29: One Coin 7, `Ber_not_true` on the board, is gone; the boss `Ber_not` has its board)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29k')) {
      const re = /^pg:(\/[^/]+\/)One-Coin\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), i = m && Number(m[2])
        if (m && i >= 6) moved.push([k, i === 6 ? null : `pg:${m[1]}One-Coin/:${i - 1}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29k', '1')
    }
  } catch {}
  // (since 2026-11-29: Bool has two levels of composition after the sums: always true after f, f after always true)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29l')) {
      const re = /^pg:(\/[^/]+\/)Circuits\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k)
        if (m && Number(m[2]) >= 21) moved.push([k, `pg:${m[1]}Circuits/:${Number(m[2]) + 2}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29l', '1')
    }
  } catch {}
  // (since 2026-11-29: Maps 1, `Bool.apply_apply_apply` with `revert` and `decide`, is in Bool after the two
  // levels of composition)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29m')) {
      const re = /^pg:(\/[^/]+\/)(Circuits|Maps)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k)
        if (!m) continue
        const i = Number(m[3])
        if (m[2] === 'Circuits' && i >= 23) moved.push([k, `pg:${m[1]}Circuits/:${i + 1}${m[4]}`, localStorage.getItem(k)])
        if (m[2] === 'Maps') moved.push([k, i === 0 ? `pg:${m[1]}Circuits/:23${m[4]}` : `pg:${m[1]}Maps/:${i - 1}${m[4]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29m', '1')
    }
  } catch {}
  // (since 2026-11-29: Maps 4 and 5, a test `f true` with `cases f true` and `cond_add_cond`, are in Bool
  // (on Bool and on ℕ) after `Bool.apply_apply_apply`)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29n')) {
      const re = /^pg:(\/[^/]+\/)(Circuits|Maps)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k)
        if (!m) continue
        const i = Number(m[3])
        if (m[2] === 'Circuits' && i >= 24) moved.push([k, `pg:${m[1]}Circuits/:${i + 2}${m[4]}`, localStorage.getItem(k)])
        if (m[2] === 'Maps' && i >= 3) moved.push([k, i <= 4 ? `pg:${m[1]}Circuits/:${i + 21}${m[4]}` : `pg:${m[1]}Maps/:${i - 2}${m[4]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29n', '1')
    }
  } catch {}
  // (since 2026-11-29: Maps 1, the quiz for every map with `revert f b; decide`, is in Bool after `Bool.apply_apply_apply`)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29o')) {
      const re = /^pg:(\/[^/]+\/)(Circuits|Maps)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k)
        if (!m) continue
        const i = Number(m[3])
        if (m[2] === 'Circuits' && i >= 24) moved.push([k, `pg:${m[1]}Circuits/:${i + 1}${m[4]}`, localStorage.getItem(k)])
        if (m[2] === 'Maps') moved.push([k, i === 0 ? `pg:${m[1]}Circuits/:24${m[4]}` : `pg:${m[1]}Maps/:${i - 1}${m[4]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29o', '1')
    }
  } catch {}
  // (since 2026-11-29: the world Maps is gone; its rw quiz, simp_rw and map_map are in DiscreteMeasure,
  // before and after map_not_true and map_dirac, with a new boss: three times the same move)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29p')) {
      const M = 'DiscreteMeasure'
      const TO = { DiscreteMeasure: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14], Maps: [11, 12, 15] }
      const re = /^pg:(\/[^/]+\/)([^/]+)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), to = m && TO[m[2]]
        if (!to) continue
        const j = to[Number(m[3])]
        moved.push([k, j === undefined ? null : `pg:${m[1]}${M}/:${j}${m[4]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29p', '1')
    }
  } catch {}
  // (since 2026-11-29: One Coin and Two Coins are one world, Coins; Laws of do 2 and 3 (bind_dirac_eq_map and its
  // board) are in it, after the quiz of simp)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29q')) {
      const C = 'Coins', L = 'Laws-of--do'
      const TO = { 'One-Coin': [0, 1, 2, 3, 4, 5, 6].map(j => [C, j]), 'Two-Coins': [7, 8, 9, 10, 11, 14, 15, 16].map(j => [C, j]),
        'Laws-of--do': [[L, 0], [C, 12], [C, 13], ...[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].map(j => [L, j - 2])] }
      const re = /^pg:(\/[^/]+\/)([^/]+)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), to = m && TO[m[2]]
        if (!to) continue
        const t = to[Number(m[3])]
        moved.push([k, t ? `pg:${m[1]}${t[0]}/:${t[1]}${m[4]}` : null, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29q', '1')
    }
  } catch {}
  // (since 2026-11-29: ENNReal ends with probabilities: mass_mul and mass_zero, symm_twice and one_sub_symm,
  // mass_finite, and a new boss with I)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29r')) {
      const re = /^pg:(\/[^/]+\/)ENNReal\/:11((?::.*)?)$/
      for (const k of Object.keys(localStorage)) { const m = re.exec(k); if (m) localStorage.removeItem(k) }
      localStorage.setItem('pg:moved:2026-11-29r', '1')
    }
  } catch {}
  // (since 2026-11-29: quizzes in Bool (rfl), ENNReal (rw [add_comm]) and DiscreteMeasure (exact mass_total _);
  // the two levels of ∘ gone from Bool; cond_add_cond back in DiscreteMeasure on masses; map_map is its boss)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29s')) {
      const B = 'Circuits', E = 'ENNReal', M = 'DiscreteMeasure'
      const bool = i => i < 14 ? [B, i] : i <= 20 ? [B, i + 1] : i <= 22 ? null : i <= 25 ? [B, i - 1] : i === 26 ? [M, 16] : [B, i - 2]
      const TO = { Circuits: bool, ENNReal: i => [E, i < 3 ? i : i + 1], DiscreteMeasure: i => i === 0 ? [M, 0] : i <= 14 ? [M, i + 1] : i === 15 ? [M, 17] : null }
      const re = /^pg:(\/[^/]+\/)([^/]+)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), to = m && TO[m[2]]
        if (!to) continue
        const t = to(Number(m[3]))
        moved.push([k, t ? `pg:${m[1]}${t[0]}/:${t[1]}${m[4]}` : null, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29s', '1')
    }
  } catch {}
  // (since 2026-11-29: Balance 5 proves the rule add_symm_eq_one with real numbers)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29t')) {
      const re = /^pg:(\/[^/]+\/)Balance\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k)
        if (m && Number(m[2]) >= 4) moved.push([k, `pg:${m[1]}Balance/:${Number(m[2]) + 1}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29t', '1')
    }
  } catch {}
  // (since 2026-11-29: Laws of do and Multi-Stage Experiments are one world, Multi-Stage Experiments: first the
  // laws, then the stages (without its levels 2 and 3); Counting comes after it)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29u')) {
      const M = 'Multi-Stage-Experiments'
      const TO = { 'Laws-of--do': i => i, 'Multi-Stage-Experiments': i => i === 0 ? 14 : i <= 2 ? null : i + 12 }
      const re = /^pg:(\/[^/]+\/)([^/]+)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), to = m && TO[m[2]]
        if (!to) continue
        const j = to(Number(m[3]))
        moved.push([k, j === null ? null : `pg:${m[1]}${M}/:${j}${m[4]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29u', '1')
    }
  } catch {}
  // (since 2026-11-29: Balance is the training world Real Numbers (no number, beside ENNReal); its boss
  // Ber_stays is in Multi-Stage Experiments, after the coin that stays)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29v')) {
      const M = 'Multi-Stage-Experiments', R = 'Real-Numbers'
      const TO = { [M]: i => [M, i < 24 ? i : i + 1], Balance: i => i < 10 ? [R, i] : i === 10 ? [M, 24] : null }
      const re = /^pg:(\/[^/]+\/)([^/]+)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), to = m && TO[m[2]]
        if (!to) continue
        const t = to(Number(m[3]))
        moved.push([k, t ? `pg:${m[1]}${t[0]}/:${t[1]}${m[4]}` : null, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29v', '1')
    }
  } catch {}
  // (since 2026-11-29: Multi-Stage Experiments 25 (Ber_stays) is back, after a short time without it:
  // its levels from 25 on move up again where they had moved down; Bool 25 (a test is true or false) is gone)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29y')) {
      const back = !!localStorage.getItem('pg:moved:2026-11-29w')
      const re = /^pg:(\/[^/]+\/)([^/]+)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k); if (!m) continue
        const i = Number(m[3])
        if (back && m[2] === 'Multi-Stage-Experiments' && i >= 24) moved.push([k, `pg:${m[1]}${m[2]}/:${i + 1}${m[4]}`, localStorage.getItem(k)])
        if (m[2] === 'Circuits' && i >= 24) moved.push([k, i === 24 ? null : `pg:${m[1]}${m[2]}/:${i - 1}${m[4]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29y', '1')
    }
  } catch {}
  // (since 2026-11-29: conditioning in the distributions: von Neumann in Conditioning (before Bayes),
  // memoryless in Geometric (before its boss), rejection at the end of Uniform)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29x')) {
      const TO = { Conditioning: 7, Geometric: 10 }
      const re = /^pg:(\/[^/]+\/)([^/]+)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), at = m && TO[m[2]]
        if (at === undefined || at === null || Number(m[3]) < at) continue
        moved.push([k, `pg:${m[1]}${m[2]}/:${Number(m[3]) + 1}${m[4]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29x', '1')
    }
  } catch {}
  // (since 2026-11-29: Bool, eight levels fewer: not true and not false, bif true and bif false, the four
  // rules of && and ||, the four tests == are one level each, with several gaps)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29z')) {
      const TO = [0, 1, 1, 2, 3, 4, 5, 6, 7, 5, 8, 8, 8, 8, 9, 10, 11, 11, 11, 11]
      const re = /^pg:(\/[^/]+\/)Circuits\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k); if (!m) continue
        const i = Number(m[2]), j = i < TO.length ? TO[i] : i - 8
        moved.push([k, `pg:${m[1]}Circuits/:${j}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29z', '1')
    }
  } catch {}
  // (since 2026-11-29: Bool 3 (not twice on true) gone, rw comes with not_not; ENNReal 12 gone,
  // add_symm_eq_one is proved in Real Numbers, push_cast and mass_one come in ENNReal 12)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29aa')) {
      const TO = { Circuits: 2, ENNReal: 11 }
      const re = /^pg:(\/[^/]+\/)([^/]+)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), at = m && TO[m[2]]
        if (at === undefined || at === null) continue
        const i = Number(m[3])
        if (i >= at) moved.push([k, i === at ? null : `pg:${m[1]}${m[2]}/:${i - 1}${m[4]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29aa', '1')
    }
  } catch {}
  // (since 2026-11-29: Bool 18, or from and (or_eq), gone; De Morgan, Bool 17, is a board)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29ab')) {
      const re = /^pg:(\/[^/]+\/)Circuits\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), i = m && Number(m[2])
        if (m && i >= 17) moved.push([k, i === 17 ? null : `pg:${m[1]}Circuits/:${i - 1}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29ab', '1')
    }
  } catch {}
  // (since 2026-11-29: Conditioning on sets and finite spaces; its levels on Bool (conditioned on true) gone)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29ac')) {
      const TO = [0, 1, 2, null, null, 4, 5, 6, 7]
      const re = /^pg:(\/[^/]+\/)Conditioning\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k); if (!m) continue
        const j = TO[Number(m[2])]
        moved.push([k, j === null || j === undefined ? null : `pg:${m[1]}Conditioning/:${j}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29ac', '1')
    }
  } catch {}
  // (since 2026-11-29: pairs of levels are one level with a tuple: ENNReal 5+6, DiscreteMeasure 8+9,
  // Multi-Stage Experiments 22+23, Sequences 3+4, Geometric 1+2 and 3+4, Hypergeometric 3+4 and 6+8)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29ad')) {
      const pair = j => i => i < j ? i : i - 1
      const TO = { ENNReal: pair(5), DiscreteMeasure: pair(8), 'Multi-Stage-Experiments': pair(22), Sequences: pair(3),
        Geometric: i => [0, 0, 1, 1][i] ?? i - 2, Hypergeometric: i => [0, 1, 2, 2, 3, 4, 5, 4][i] ?? i - 2 }
      const re = /^pg:(\/[^/]+\/)([^/]+)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), to = m && TO[m[2]]
        if (!to) continue
        moved.push([k, `pg:${m[1]}${m[2]}/:${to(Number(m[3]))}${m[4]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29ad', '1')
    }
  } catch {}
  // (since 2026-11-29: a world [0, 1] (Unit-Interval) after ℝ, before Coins: the levels with I from ℝ≥0∞
  // (12–14 and its boss) and from ℝ (1–5); ℝ≥0∞ has a boss without I, ℝ a first level with ring)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29ae')) {
      const U = 'Unit-Interval'
      const TO = { ENNReal: i => i < 10 ? ['ENNReal', i] : i <= 12 ? [U, i - 10] : i === 13 ? [U, 8] : null,
        'Real-Numbers': i => i < 5 ? [U, i + 3] : ['Real-Numbers', i - 4] }
      const re = /^pg:(\/[^/]+\/)([^/]+)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), to = m && TO[m[2]]
        if (!to) continue
        const w = to(Number(m[3]))
        moved.push([k, w ? `pg:${m[1]}${w[0]}/:${w[1]}${m[4]}` : null, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29ae', '1')
    }
  } catch {}
  // (since 2026-11-29: [0, 1] has the statements about I that the game needs: mass_symm and
  // one_sub_symm, eq_symm_of_add (from Multi-Stage Experiments 13), mass_mul_div; its levels in a new order)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29af')) {
      const U = 'Unit-Interval', M = 'Multi-Stage-Experiments'
      const TO = { [U]: i => [U, [0, 9, 1, 2, 3, 4, 5, 6, 11][i]], [M]: i => i < 12 ? [M, i] : i === 12 ? [U, 8] : [M, i - 1] }
      const re = /^pg:(\/[^/]+\/)([^/]+)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), to = m && TO[m[2]]
        if (!to) continue
        const w = to(Number(m[3]))
        moved.push([k, w && w[1] !== undefined ? `pg:${m[1]}${w[0]}/:${w[1]}${m[4]}` : null, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29af', '1')
    }
  } catch {}
  // (since 2026-11-29: ℝ shows the way from ℝ≥0∞: three levels after ring)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29ag')) {
      const re = /^pg:(\/[^/]+\/)Real-Numbers\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), i = m && Number(m[2])
        if (m && i >= 1) moved.push([k, `pg:${m[1]}Real-Numbers/:${i + 3}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29ag', '1')
    }
  } catch {}
  // (since 2026-11-29: ℝ 4 is ENNReal.ofReal_sub)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29ah')) {
      const re = /^pg:(\/[^/]+\/)Real-Numbers\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), i = m && Number(m[2])
        if (m && i >= 3) moved.push([k, `pg:${m[1]}Real-Numbers/:${i + 1}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29ah', '1')
    }
  } catch {}
  // (since 2026-11-29: [0, 1] 3 is lift)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29ai')) {
      const re = /^pg:(\/[^/]+\/)Unit-Interval\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), i = m && Number(m[2])
        if (m && i >= 2) moved.push([k, `pg:${m[1]}Unit-Interval/:${i + 1}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29ai', '1')
    }
  } catch {}
  // (since 2026-11-29: ℝ≥0∞ 11 is lift)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29aj')) {
      const re = /^pg:(\/[^/]+\/)ENNReal\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), i = m && Number(m[2])
        if (m && i >= 10) moved.push([k, `pg:${m[1]}ENNReal/:${i + 1}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29aj', '1')
    }
  } catch {}
  // (since 2026-11-29: the lift level goes from ℝ≥0∞ 11 to ℝ 11)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29ak')) {
      const re = /^pg:(\/[^/]+\/)ENNReal\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), i = m && Number(m[2])
        if (m && i === 10) moved.push([k, `pg:${m[1]}Real-Numbers/:10${m[3]}`, localStorage.getItem(k)])
        else if (m && i > 10) moved.push([k, `pg:${m[1]}ENNReal/:${i - 1}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29ak', '1')
    }
  } catch {}
  // (since 2026-11-29: lift is gone again, ℝ 11 and [0, 1] 3)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29al')) {
      const re = /^pg:(\/[^/]+\/)(Real-Numbers|Unit-Interval)\/:(\d+)((?::.*)?)$/
      const gone = [], moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), i = m && Number(m[3]), at = m && (m[2] === 'Real-Numbers' ? 10 : 2)
        if (m && i === at) gone.push(k)
        else if (m && i > at) moved.push([k, `pg:${m[1]}${m[2]}/:${i - 1}${m[4]}`, localStorage.getItem(k)])
      }
      for (const k of gone) localStorage.removeItem(k)
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29al', '1')
    }
  } catch {}
  // (since 2026-11-29: [0, 1] proves p + σ p = 1 from the definitions; kept: the levels that stay)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29am')) {
      const re = /^pg:(\/[^/]+\/)Unit-Interval\/:(\d+)((?::.*)?)$/
      const to = { 0: 0, 3: 7, 4: 8, 8: 9, 9: 10, 10: 11, 11: 12 }
      const all = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k); if (m) all.push([k, m, localStorage.getItem(k)])
      }
      for (const [k] of all) localStorage.removeItem(k)
      for (const [, m, v] of all) if (to[m[2]] !== undefined) localStorage.setItem(`pg:${m[1]}Unit-Interval/:${to[m[2]]}${m[3]}`, v)
      localStorage.setItem('pg:moved:2026-11-29am', '1')
    }
  } catch {}
  // (since 2026-11-29: ℝ 6 is a quiz, what ring proves)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29an')) {
      const re = /^pg:(\/[^/]+\/)Real-Numbers\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), i = m && Number(m[2])
        if (m && i >= 5) moved.push([k, `pg:${m[1]}Real-Numbers/:${i + 1}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29an', '1')
    }
  } catch {}
  // (since 2026-11-29: [0, 1] 3 is 0 ≤ p ∧ p ≤ 1 in I)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29ao')) {
      const re = /^pg:(\/[^/]+\/)Unit-Interval\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k), i = m && Number(m[2])
        if (m && i >= 2) moved.push([k, `pg:${m[1]}Unit-Interval/:${i + 1}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29ao', '1')
    }
  } catch {}
  // (since 2026-11-29: Bool 9, the quiz on which side && and || look at, is gone)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29ap')) {
      const re = /^pg:(\/[^/]+\/)Circuits\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k); if (!m) continue
        const i = Number(m[2])
        if (i >= 8) moved.push([k, i === 8 ? null : `pg:${m[1]}Circuits/:${i - 1}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29ap', '1')
    }
  } catch {}
  // (since 2026-11-29: Bool 12, the sum ∑' over Bool (tsum_bool), is gone: DiscreteMeasure 1 takes prob_iff, a ∑)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29aq')) {
      const re = /^pg:(\/[^/]+\/)Circuits\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k); if (!m) continue
        const i = Number(m[2])
        if (i >= 11) moved.push([k, i === 11 ? null : `pg:${m[1]}Circuits/:${i - 1}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29aq', '1')
    }
  } catch {}
  // (since 2026-11-29: ℝ 7, linear_combination, is gone)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29ar')) {
      const re = /^pg:(\/[^/]+\/)Real-Numbers\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k); if (!m) continue
        const i = Number(m[2])
        if (i >= 6) moved.push([k, i === 6 ? null : `pg:${m[1]}Real-Numbers/:${i - 1}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29ar', '1')
    }
  } catch {}
  // (since 2026-11-29: balance is proved in Multi-Stage Experiments, right before Ber_stays (its level 23);
  // ℝ 7 is an example in its place)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29as')) {
      const re = /^pg:(\/[^/]+\/)(Real-Numbers|Multi-Stage-Experiments)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k); if (!m) continue
        const i = Number(m[3])
        if (m[2] === 'Real-Numbers' && i === 6) moved.push([k, null, null])
        if (m[2] === 'Multi-Stage-Experiments' && i >= 22) moved.push([k, `pg:${m[1]}${m[2]}/:${i + 1}${m[4]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29as', '1')
    }
  } catch {}
  // (since 2026-11-29: [0, 1] 4, the same as 3 in ℝ, is gone: 3 unlocks real_nonneg and real_le_one too)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-29at')) {
      const re = /^pg:(\/[^/]+\/)Unit-Interval\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k); if (!m) continue
        const i = Number(m[2])
        if (i >= 3) moved.push([k, i === 3 ? null : `pg:${m[1]}Unit-Interval/:${i - 1}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-29at', '1')
    }
  } catch {}
  // (since 2026-11-30: [0, 1] leads up to its boss, p + σ p = 1 and 1 - σ p = p, two levels at the end;
  // the levels in a new order, the rest of the rest without one_sub_symm)
  try {
    if (!localStorage.getItem('pg:moved:2026-11-30a')) {
      const TO = [0, 1, 3, 6, 7, 8, null, 4, 5, 9, null, 10, 11]
      const re = /^pg:(\/[^/]+\/)Unit-Interval\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k); if (!m) continue
        const j = TO[Number(m[2])]
        moved.push([k, j === null || j === undefined ? null : `pg:${m[1]}Unit-Interval/:${j}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-30a', '1')
    }
    if (!localStorage.getItem('pg:moved:2026-11-30b')) {
      // [0, 1] 3 now proves symm_twice: progress on the old level 3 is dropped
      for (const k of Object.keys(localStorage)) if (/^pg:\/[^/]+\/Unit-Interval\/:2(:.*)?$/.test(k)) localStorage.removeItem(k)
      localStorage.setItem('pg:moved:2026-11-30b', '1')
    }
    if (!localStorage.getItem('pg:moved:2026-11-30c')) {
      // [0, 1] 12 (taking back with a condition) removed: 12 is dropped, 13 and 14 move up
      const re = /^pg:(\/[^/]+\/)Unit-Interval\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k); if (!m) continue
        const i = Number(m[2]); if (i < 11) continue
        moved.push([k, i === 11 ? null : `pg:${m[1]}Unit-Interval/:${i - 1}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-11-30c', '1')
    }
    if (!localStorage.getItem('pg:moved:2026-12-01a')) {
      // [0, 1]: 5 now proves mass_mul_real (its progress is dropped), a new 7 (ofReal_eq_mass): 7 and later move down
      const re = /^pg:(\/[^/]+\/)Unit-Interval\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k); if (!m) continue
        const i = Number(m[2]); if (i < 4 || i === 5) continue
        moved.push([k, i === 4 ? null : `pg:${m[1]}Unit-Interval/:${i + 1}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-12-01a', '1')
    }
    if (!localStorage.getItem('pg:moved:2026-12-01b')) {
      // [0, 1] 3 (σ (σ p) = p) and 4 (p.2) removed, their lemmas are given: 3 and 4 are dropped, the rest moves up two
      const re = /^pg:(\/[^/]+\/)Unit-Interval\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k); if (!m) continue
        const i = Number(m[2]); if (i < 2) continue
        moved.push([k, i < 4 ? null : `pg:${m[1]}Unit-Interval/:${i - 2}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-12-01b', '1')
    }
    if (!localStorage.getItem('pg:moved:2026-12-01c')) {
      // [0, 1] stays in ℝ≥0∞: the levels through ℝ (2-6, 8) are gone, their facts given; 7, 9-12 become 2-6
      const TO = [0, null, null, null, null, null, 1, null, 2, 3, 4, 5]
      const re = /^pg:(\/[^/]+\/)Unit-Interval\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k); if (!m) continue
        const j = TO[Number(m[2])]
        moved.push([k, j === null || j === undefined ? null : `pg:${m[1]}Unit-Interval/:${j}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-12-01c', '1')
    }
    if (!localStorage.getItem('pg:moved:2026-12-01d')) {
      // Multi-Stage 23 (balance, in ℝ) gone: Ber_stays asks for the balance of the masses; Hypergeometric
      // has a new 12 (balance_of_real): its 12 and later move down one
      const re = /^pg:(\/[^/]+\/)(Multi-Stage-Experiments|Hypergeometric)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k); if (!m) continue
        const i = Number(m[3])
        if (m[2] === 'Multi-Stage-Experiments' && i >= 22) moved.push([k, i === 22 ? null : `pg:${m[1]}${m[2]}/:${i - 1}${m[4]}`, localStorage.getItem(k)])
        if (m[2] === 'Hypergeometric' && i >= 11) moved.push([k, `pg:${m[1]}${m[2]}/:${i + 1}${m[4]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-12-01d', '1')
    }
    if (!localStorage.getItem('pg:moved:2026-12-01e')) {
      // Counting has a new 8 (majority_count, instead of congr, which Lean now takes too long for): 8 and later move down one
      const re = /^pg:(\/[^/]+\/)Counting\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k); if (!m) continue
        const i = Number(m[2]); if (i >= 7) moved.push([k, `pg:${m[1]}Counting/:${i + 1}${m[3]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-12-01e', '1')
    }
    if (!localStorage.getItem('pg:moved:2026-12-03a')) {
      // DiscreteMeasure starts with prob_bool (Prob P ↔ two masses), then mass_total; new: prob_dirac after pure,
      // prob_map after simp_rw (which comes before map_id now); Coins: prob_Ber after Ber_total, prob_bind after bind_true
      const DM = [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 15, 12, 13, 16, 17, 18, 19]
      const re = /^pg:(\/[^/]+\/)(DiscreteMeasure|Coins)\/:(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k); if (!m) continue
        const i = Number(m[3])
        const j = m[2] === 'DiscreteMeasure' ? DM[i] : i <= 2 ? i : i <= 9 ? i + 1 : i + 2
        if (j !== undefined && j !== i) moved.push([k, `pg:${m[1]}${m[2]}/:${j}${m[4]}`, localStorage.getItem(k)])
      }
      for (const [k] of moved) localStorage.removeItem(k)
      for (const [, k, v] of moved) if (k) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-12-03a', '1')
    }
  } catch {}
  // (since 2026-12-04: the world Coins is Bernoulli, its page /Bernoulli/: what was solved there goes along)
  try {
    if (!localStorage.getItem('pg:moved:2026-12-04b')) {
      for (const k of Object.keys(localStorage)) {
        const n = k.replace(/^(pg:(?:last:)?\/(?:[^/]+\/)*)Coins\//, '$1Bernoulli/')
        if (n !== k && localStorage.getItem(n) === null) localStorage.setItem(n, localStorage.getItem(k))
      }
      localStorage.setItem('pg:moved:2026-12-04b', '1')
    }
  } catch {}
  // (since 2026-12-04: the world DiscreteMeasure is Discrete, its page /Discrete/)
  try {
    if (!localStorage.getItem('pg:moved:2026-12-04d')) {
      for (const k of Object.keys(localStorage)) {
        const n = k.replace(/^(pg:(?:last:)?\/(?:[^/]+\/)*)DiscreteMeasure\//, '$1Discrete/')
        if (n !== k && localStorage.getItem(n) === null) localStorage.setItem(n, localStorage.getItem(k))
      }
      localStorage.setItem('pg:moved:2026-12-04d', '1')
    }
  } catch {}
  // (since 2026-12-04: Discrete 13, the quiz of rw under fun, is gone; map_id (16) comes before the
  // double negation (14), which now ends in P with it; numbers from 0: 15 -> 12, 12 gone)
  try {
    if (!localStorage.getItem('pg:moved:2026-12-04f')) {
      const re = /^(pg:(?:last:)?\/(?:[^/]+\/)*Discrete\/:)(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k)
        if (!m || (m[2] !== '12' && m[2] !== '15')) continue
        if (m[2] === '15') moved.push([m[1] + '12' + m[3], localStorage.getItem(k)])
        localStorage.removeItem(k)
      }
      for (const [k, v] of moved) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-12-04f', '1')
    }
  } catch {}
  // (since 2026-12-04: cond_add, two sums behind one test, is Discrete 15, before prob_map; cond_add_cond
  // (18) is gone, the boss uses cond_add; numbers from 0: 14 -> 15, 15 -> 16, 16 -> 17, 17 gone)
  try {
    if (!localStorage.getItem('pg:moved:2026-12-04g')) {
      const re = /^(pg:(?:last:)?\/(?:[^/]+\/)*Discrete\/:)(\d+)((?::.*)?)$/, TO = { 14: 15, 15: 16, 16: 17 }
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k)
        if (!m || !['14', '15', '16', '17'].includes(m[2])) continue
        if (TO[m[2]] !== undefined) moved.push([m[1] + TO[m[2]] + m[3], localStorage.getItem(k)])
        localStorage.removeItem(k)
      }
      for (const [k, v] of moved) localStorage.setItem(k, v)
      localStorage.setItem('pg:moved:2026-12-04g', '1')
    }
  } catch {}
  // (since 2026-12-04: cond_add (Discrete 15) is gone, simp comes in prob_map; numbers from 0: 14 gone, 15..17 -> 14..16)
  try {
    if (!localStorage.getItem('pg:moved:2026-12-04i')) {
      const re = /^(pg:(?:last:)?\/(?:[^/]+\/)*Discrete\/:)(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k)
        if (!m || +m[2] < 14) continue
        if (+m[2] > 14) moved.push([m[1] + (+m[2] - 1) + m[3], localStorage.getItem(k)])
        localStorage.removeItem(k)
      }
      for (const [k, v] of moved) localStorage.setItem(k, v)
      for (const k of Object.keys(localStorage).filter(k => k.startsWith('pg:last:'))) {
        const l = JSON.parse(localStorage.getItem(k) ?? 'null'), m = /\/Discrete\/#level-(\d+)$/.exec(l?.href ?? '')
        if (m && +m[1] >= 16) { l.href = l.href.replace(/#level-\d+$/, `#level-${+m[1] - 1}`); localStorage.setItem(k, JSON.stringify(l)) }
      }
      localStorage.setItem('pg:moved:2026-12-04i', '1')
    }
  } catch {}
  // (since 2026-12-04, after the one above: Discrete 15 introduces simp alone; numbers from 0: 14..17 -> 15..18)
  try {
    if (!localStorage.getItem('pg:moved:2026-12-04j')) {
      const re = /^(pg:(?:last:)?\/(?:[^/]+\/)*Discrete\/:)(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k)
        if (!m || +m[2] < 14) continue
        moved.push([m[1] + (+m[2] + 1) + m[3], localStorage.getItem(k)])
        localStorage.removeItem(k)
      }
      for (const [k, v] of moved) localStorage.setItem(k, v)
      for (const k of Object.keys(localStorage).filter(k => k.startsWith('pg:last:'))) {
        const l = JSON.parse(localStorage.getItem(k) ?? 'null'), m = /\/Discrete\/#level-(\d+)$/.exec(l?.href ?? '')
        if (m && +m[1] >= 15) { l.href = l.href.replace(/#level-\d+$/, `#level-${+m[1] + 1}`); localStorage.setItem(k, JSON.stringify(l)) }
      }
      localStorage.setItem('pg:moved:2026-12-04j', '1')
    }
  } catch {}
  // (since 2026-12-04: Bernoulli 3 (Ber_total) and 4 (prob_Ber) are one level, 3; numbers from 0: 3 gone, 4..18 -> 3..17)
  try {
    if (!localStorage.getItem('pg:moved:2026-12-04k')) {
      const re = /^(pg:(?:last:)?\/(?:[^/]+\/)*Bernoulli\/:)(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k)
        if (!m || +m[2] < 3) continue
        if (+m[2] > 3) moved.push([m[1] + (+m[2] - 1) + m[3], localStorage.getItem(k)])
        localStorage.removeItem(k)
      }
      for (const [k, v] of moved) localStorage.setItem(k, v)
      for (const k of Object.keys(localStorage).filter(k => k.startsWith('pg:last:'))) {
        const l = JSON.parse(localStorage.getItem(k) ?? 'null'), m = /\/Bernoulli\/#level-(\d+)$/.exec(l?.href ?? '')
        if (m && +m[1] >= 5) { l.href = l.href.replace(/#level-\d+$/, `#level-${+m[1] - 1}`); localStorage.setItem(k, JSON.stringify(l)) }
      }
      localStorage.setItem('pg:moved:2026-12-04k', '1')
    }
  } catch {}
  // (since 2026-12-04: map_const is Discrete 19, before the boss; numbers from 0: 18 -> 19)
  try {
    if (!localStorage.getItem('pg:moved:2026-12-04l')) {
      const re = /^(pg:(?:last:)?\/(?:[^/]+\/)*Discrete\/:)(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k)
        if (!m || +m[2] < 18) continue
        moved.push([m[1] + (+m[2] + 1) + m[3], localStorage.getItem(k)])
        localStorage.removeItem(k)
      }
      for (const [k, v] of moved) localStorage.setItem(k, v)
      for (const k of Object.keys(localStorage).filter(k => k.startsWith('pg:last:'))) {
        const l = JSON.parse(localStorage.getItem(k) ?? 'null'), m = /\/Discrete\/#level-(\d+)$/.exec(l?.href ?? '')
        if (m && +m[1] >= 19) { l.href = l.href.replace(/#level-\d+$/, `#level-${+m[1] + 1}`); localStorage.setItem(k, JSON.stringify(l)) }
      }
      localStorage.setItem('pg:moved:2026-12-04l', '1')
    }
  } catch {}
  // (since 2026-12-04: Multi-Stage 1 (flipped twice) is Bernoulli 8; numbers from 0)
  try {
    if (!localStorage.getItem('pg:moved:2026-12-04m')) {
      const B = 'Bernoulli', M = 'Multi-Stage-Experiments'
      const to = (w, i) => w === B ? [B, i >= 7 ? i + 1 : i] : i === 0 ? [B, 7] : [M, i - 1]
      const re = /^(pg:(?:last:)?\/(?:[^/]+\/)*?)(Bernoulli|Multi-Stage-Experiments)(\/:)(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k)
        if (!m) continue
        const [w, i] = to(m[2], +m[4])
        moved.push([m[1] + w + m[3] + i + m[5], localStorage.getItem(k)])
        localStorage.removeItem(k)
      }
      for (const [k, v] of moved) localStorage.setItem(k, v)
      for (const k of Object.keys(localStorage).filter(k => k.startsWith('pg:last:'))) {
        const l = JSON.parse(localStorage.getItem(k) ?? 'null'), m = /\/(Bernoulli|Multi-Stage-Experiments)\/#level-(\d+)$/.exec(l?.href ?? '')
        if (!m) continue
        const [w, i] = to(m[1], +m[2] - 1)
        l.href = l.href.replace(/[^/]+\/#level-\d+$/, `${w}/#level-${i + 1}`); localStorage.setItem(k, JSON.stringify(l))
      }
      localStorage.setItem('pg:moved:2026-12-04m', '1')
    }
  } catch {}
  // (since 2026-12-04: Bool.cond_not is Bool 10, after Bool.cond_self; numbers from 0: 9..15 -> 10..16)
  try {
    if (!localStorage.getItem('pg:moved:2026-12-04h')) {
      const re = /^(pg:(?:last:)?\/(?:[^/]+\/)*Circuits\/:)(\d+)((?::.*)?)$/
      const moved = []
      for (const k of Object.keys(localStorage)) {
        const m = re.exec(k)
        if (!m || +m[2] < 9) continue
        moved.push([m[1] + (+m[2] + 1) + m[3], localStorage.getItem(k)])
        localStorage.removeItem(k)
      }
      for (const [k, v] of moved) localStorage.setItem(k, v)
      // (the level last played, as a link: #level-10 and on, one further)
      for (const k of Object.keys(localStorage).filter(k => k.startsWith('pg:last:'))) {
        const l = JSON.parse(localStorage.getItem(k) ?? 'null'), m = /\/Circuits\/#level-(\d+)$/.exec(l?.href ?? '')
        if (m && +m[1] >= 10) { l.href = l.href.replace(/#level-\d+$/, `#level-${+m[1] + 1}`); localStorage.setItem(k, JSON.stringify(l)) }
      }
      localStorage.setItem('pg:moved:2026-12-04h', '1')
    }
  } catch {}
  const DE = {
    Moves: 'Züge', Undo: 'Zurück', 'Add a gate': 'Baustein hinzufügen', Gate: 'Baustein', 'Start over': 'Neu anfangen', 'Next level ›': 'Nächstes Level ›',
    Target: 'Ziel', 'In Lean, for every p:': 'In Lean, für jedes p:', 'proved': 'bewiesen',
    'Tap a bar to see where its mass came from.': 'Tippe eine Säule an, um zu sehen, woher ihre Masse kommt.',
    'This move needs a trial, not a number.': 'Dieser Zug braucht einen Bernoulli-Versuch, keine Zahl.',
    'Level {i} of {n}': 'Level {i} von {n}', 'no mass comes here': 'hierher kommt keine Masse',
    '{b}: the mass comes from {from}, P = {sum}{m}': '{b}: Die Masse kommt aus {from}, P = {sum}{m}',
    'not: swap the sides': 'not: Seiten tauschen', 'always true': 'immer true', 'always false': 'immer false', 'do nothing': 'nichts tun',
    'toNat: false = 0, true = 1': 'toNat: false = 0, true = 1', 'true: win {a}, false: {b}': 'true: {a} gewinnen, false: {b}',
    'the start': 'der Anfang', 'Lean:': 'Lean:',
    'confirmed by Lean, for every p': 'von Lean bestätigt, für jedes p', 'Lean is normalising …': 'Lean normalisiert …',
    'Lean disagrees: the target is': 'Lean widerspricht: Das Ziel ist',
    'Lean is not connected: the board checks for every p by itself, without Lean.': 'Lean ist nicht verbunden: Das Spielfeld prüft selbst, für jedes p, aber ohne Lean.',
    'Task: bring the distribution into the shape of the target': 'Aufgabe: Bring die Verteilung in die Form des Ziels',
    'surely {b}': 'sicher {b}', 'the picture for p =': 'das Bild für p =', '(only an example; the masses hold for every p)': '(nur ein Beispiel; die Massen gelten für jedes p)',
  }
  // a screen large enough for the stage's two columns (as in game.css)
  const WIDE = window.matchMedia('(min-width: 761px) and (min-height: 501px)')
  const tr = (s, vars = {}) => (LANG === 'de' ? DE[s] ?? s : s).replace(/\{(\w+)\}/g, (_, k) => vars[k])
  const applyLang = () => {
    document.documentElement.classList.toggle('pg-de', LANG === 'de')
    document.documentElement.lang = LANG
  }
  // Headings of the site, which come from Verso.
  const DE_TITLES = {
    'The Probability Game': 'Das Wahrscheinlichkeits\u00ADspiel',  // (a soft hyphen, for phones)
    'Thinning': 'Ausdünnen', 'Balance': 'Gleichgewicht', 'Real Numbers': 'Reelle Zahlen', 'Hypergeometric': 'Hypergeometrisch', 'Uniform': 'Gleichverteilung', 'Sequences': 'Folgen', 'Binomial': 'Binomial', 'Geometric': 'Geometrisch', 'Rows and masses': 'Zeilen und Massen', 'One Coin': 'Eine Münze', 'Coins': 'Münzen', 'Maps': 'Abbildungen', 'Draw, then Compute': 'Erst ziehen, dann rechnen', 'Two Coins': 'Zwei Münzen', 'Laws of ': 'Gesetze von ',
    'Counting': 'Zählen', 'Walking on the Grid': 'Gehen auf dem Gitter', 'True and False': 'Wahr und falsch', 'Circuits with Coins': 'Schaltungen mit Münzen', 'Multi-Stage Experiments': 'Mehrstufige Experimente', 'Conditioning': 'Bedingen', 'Circuits': 'Schaltungen', 'Lexicon': 'Lexikon', 'Table of Contents': 'Inhalt', 'Contents': 'Inhalt',
  }
  function translatePage() {
    const walk = document.createTreeWalker(document.body, NodeFilter.SHOW_TEXT)
    for (let n = walk.nextNode(); n; n = walk.nextNode()) {
      if (n.parentElement?.closest('.pg-level, .pg-lang')) continue
      if (LANG === 'de')
        for (const [en, de] of Object.entries(DE_TITLES)) if (n.nodeValue.includes(en)) n.nodeValue = n.nodeValue.replace(en, de)
      // The worlds are numbered anyway (1. …): "1. World 1: One Coin" is shown as "1. One Coin".
      n.nodeValue = n.nodeValue.replace(/(World|Welt) \d+: /g, '')
    }
    if (LANG === 'de') {
      for (const [en, de] of Object.entries(DE_TITLES)) document.title = document.title.replace(en, de.replace('\u00AD', ''))
      document.querySelectorAll('input[placeholder="Search..."]').forEach(i => { i.placeholder = 'Suchen …' })
    }
  }
  // The switch in the header: EN | DE. Changing the language reloads the page; progress is kept.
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
        try { localStorage.setItem('pg:lang', l) } catch {}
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
    b.addEventListener('mousedown', e => e.preventDefault())
    b.addEventListener('pointerdown', e => {
      if (e.button !== 0 || b.disabled) return
      e.preventDefault()
      const x = e.clientX, y = e.clientY
      const off = () => { document.removeEventListener('pointerup', up, true); document.removeEventListener('pointercancel', off, true) }
      const up = ev => { off(); if (Math.hypot(ev.clientX - x, ev.clientY - y) < 16) f(ev) }
      document.addEventListener('pointerup', up, true); document.addEventListener('pointercancel', off, true)
    })
    b.addEventListener('click', e => { if (e.detail === 0) f(e); else e.stopPropagation() })
  }
  const svg = (tag, attrs = {}, text) => {
    const e = document.createElementNS('http://www.w3.org/2000/svg', tag)
    for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, v)
    if (text !== undefined) e.textContent = text
    return e
  }

  // ---------------------------------------------------------------- Lean

  // A backend with Lean (server/bridge.py, with the journal's DiscreteMeasure as base): on a server,
  // `/lean` next to the site; else `?backend=http://127.0.0.1:8091` in the address (kept;
  // `?backend=` switches it off). It checks the proofs line by line.
  let BACKEND = (() => {
    const local = !/^https?:$/.test(location.protocol) || /^(localhost|127\.0\.0\.1|\[::1\])$/.test(location.hostname)
    const served = local ? null : location.origin + '/lean'
    try {
      const q = new URLSearchParams(location.search).get('backend')
      if (q !== null) { if (q) localStorage.setItem('pg:backend', q); else localStorage.setItem('pg:backend', '') }
      const stored = localStorage.getItem('pg:backend')
      return stored === null ? served : stored || null
    } catch { return served }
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
    eq(o) { return this.n === o.n && this.d === o.d }
    get zero() { return this.n === 0 }
    get value() { return this.n / this.d }
    toString() { return this.d === 1 ? String(this.n) : `${this.n}/${this.d}` }
  }
  const neg = q => new Q(-q.n, q.d)

  // A mass: a polynomial in p with exact fractions as coefficients (c[i] at p^i), the same for every
  // p; two masses are equal for every p exactly when their coefficients are.
  class Poly {
    constructor(c) {
      c = c.slice(); while (c.length && c[c.length - 1].zero) c.pop()
      this.c = c
    }
    coef(i) { return this.c[i] ?? new Q(0) }
    add(o) { return new Poly(Array.from({ length: Math.max(this.c.length, o.c.length) }, (_, i) => this.coef(i).add(o.coef(i)))) }
    neg() { return new Poly(this.c.map(neg)) }
    sub(o) { return this.add(o.neg()) }
    mul(o) {
      const r = Array.from({ length: Math.max(0, this.c.length + o.c.length - 1) }, () => new Q(0))
      this.c.forEach((a, i) => o.c.forEach((b, j) => { r[i + j] = r[i + j].add(new Q(a.n * b.n, a.d * b.d)) }))
      return new Poly(r)
    }
    eq(o) { return this.sub(o).zero }
    get zero() { return this.c.length === 0 }
    value(p) { return this.c.reduce((s, q, i) => s + q.value * p ** i, 0) }
    toString() { return this.text ?? showPoly(this) }
  }
  const SUP = n => (n === 1 ? '' : String(n).replace(/\d/g, d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]))
  const showQ = q => String(q).replace('-', '−')
  // c·p^i·(1 − p)^j, when the mass is of this form (as in the binomial masses); else as a sum
  function showPoly(m) {
    if (m.zero) return '0'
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
      .replace(/(?<=[\dp)²³⁴⁵⁶⁷⁸⁹])-/g, ' − ').replace(/\+/g, ' + ').replace(/-/g, '−')
    return r
  }
  function parsePoly1(str) {
    const t = str.replace(/\s/g, '').match(/\d+|[p+\-*/^()]/g) ?? []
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
        else if (peek() !== undefined && /^(\d+|p|\()$/.test(peek())) r = r.mul(factor())
        else return r
      }
    }
    const factor = () => {
      if (peek() === '-') { take(); return factor().neg() }
      let b
      const x = take()
      if (x === 'p') b = new Poly([new Q(0), new Q(1)])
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
  const pointName = (space, k) => k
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
    g.setAttribute('class', 'pg-coin ' + ({ true: 'pg-coin-true', false: 'pg-coin-false', '?': 'pg-coin-q' }[t] ?? 'pg-coin-num') + ['pg-run-coin', 'pg-start-coin', 'pg-who-0', 'pg-who-1'].filter(c => g.classList.contains(c)).map(c => ' ' + c).join(''))
    text.textContent = face
    text.setAttribute('font-size', Math.round(Number(g.dataset.r) * (face.length === 1 ? 0.95 : face.length === 2 ? 0.7 : 0.5)))
  }
  // an animation: its parts one after the other, each { T: ms, f: t => … } with t from 0 to 1
  function run(parts, done) {
    const T = matchMedia?.('(prefers-reduced-motion: reduce)').matches ? () => 1 : p => p.T
    let i = 0, t0 = performance.now()
    const frame = now => {
      const t = Math.min(1, (now - t0) / T(parts[i]))
      parts[i].f(t)
      if (t >= 1) { i++; t0 = now; if (i === parts.length) { done(); return } }
      requestAnimationFrame(frame)
    }
    if (parts.length) requestAnimationFrame(frame); else done()
  }

  // The target, small, beside the board: a chart of each distribution (one, or one per row, for b = …).
  function targetChart(charts, title = tr('Target'), cls = '') {
    const t0 = charts[0].dist, ks = axis(t0.space, charts.flatMap(c => [...c.dist.mass.keys()]))
    const gap = Math.max(46, ...charts.flatMap(c => ks.map(k => String(c.dist.mass.get(k) ?? ZERO).length * 7 + 8)))
    const w = Math.max(200, gap * ks.length + 16), x0 = w / 2 - (gap * (ks.length - 1)) / 2, bw = Math.min(40, gap - 10)
    const one = charts.length === 1, bh = one ? 95 : 60, base = j => (one ? 120 : 108 + 118 * j)
    const g = svg('svg', { viewBox: `0 0 ${w} ${base(charts.length - 1) + 30}`, class: 'pg-target-svg' + (cls ? ' ' + cls : ''), width: w })
    g.append(svg('text', { x: 6, y: 16, class: 'pg-target-title' }, title))
    g.append(svg('text', { x: w - 8, y: 16, 'text-anchor': 'end', class: 'pg-space' }, spaceName(t0.space)))
    charts.forEach((c, j) => {
      const b = base(j)
      if (c.label) g.append(svg('text', { x: 6, y: b - bh - 18, class: 'pg-target-point' }, c.label))
      g.append(svg('line', { x1: 6, x2: w - 6, y1: b, y2: b, class: 'pg-axis' }))
      ks.forEach((k, i) => {
        const m = c.dist.mass.get(k) ?? ZERO, x = x0 + i * gap, hh = m.value(P) * bh
        if (hh > 0) g.append(svg('rect', { class: 'pg-target-mass', x: x - bw / 2, y: b - hh, width: bw, height: hh, rx: 3 }))
        g.append(svg('text', { x, y: b - hh - 5, 'text-anchor': 'middle', class: 'pg-target-mass' }, m.toString()))
        g.append(svg('text', { x, y: b + 16, 'text-anchor': 'middle', class: 'pg-target-point' }, pointName(t0.space, k)))
      })
    })
    return g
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
    xor: { n: 2, f: ([a, b]) => a !== b, lean: ([a, b]) => `${arg(a)} ^^ ${arg(b)}`, sym: '⊕', label: 'xor' },
    // a gate of your own: for `true` the one value, for `false` the other (`if c then a else b`)
    if: { n: 3, ports: ['c', 'T', 'F'], f: ([c, a, b]) => (c ? a : b), lean: ([c, a, b]) => `bif ${c} then ${a} else ${b}`, sym: 'if', label: 'if' },
    // a gate built of two maps Bool → Bool: `c` chooses the map (the one for true or the one for
    // false), and `v` goes through it: `if c then f v else g v`; the maps are put into its two fields
    // (its inputs: c on top decides which field; v at the right side goes into both)
    bind: { n: 2, inPos: [[0, 0], [51, 42, 'right']], h: 104, slots: 2, sym: 'bind', label: 'bind',
      f: ([c, v], gate) => { const m = gate?.maps?.[c ? 0 : 1]; return m ? MAPS[m].f(v) : null },
      lean: ([c, v], gate) => `bif ${c} then ${gate?.maps?.[0] ? MAPS[gate.maps[0]].lean(v) : '?'} else ${gate?.maps?.[1] ? MAPS[gate.maps[1]].lean(v) : '?'}` },
    // an unknown map f: one field for one of the four maps, the same in every f on the board
    f: { n: 1, h: 84, slots: 1, shared: true, sym: 'f', label: 'f',
      f: ([v], gate) => { const m = gate?.maps?.[0]; return m ? MAPS[m].f(v) : null }, lean: ([v]) => `f ${arg(v)}` },
    // the constant maps (the moves heads and tails of a coin): whatever comes in, the same comes out
    alwaysT: { n: 1, f: () => true, lean: () => 'true', sym: 'T', label: 'always T' },
    alwaysF: { n: 1, f: () => false, lean: () => 'false', sym: 'F', label: 'always F' },
    nand: { n: 2, f: ([a, b]) => !(a && b), lean: ([a, b]) => `!(${arg(a)} && ${arg(b)})`, sym: '⊼', label: 'nand' },
    // counting: a coin becomes a number, numbers are added (wires of numbers are blue)
    toNat: { n: 1, ins: ['bool'], out: 'nat', f: ([a]) => (a ? 1 : 0), lean: ([a]) => `${arg(a)}.toNat`, sym: '#', label: 'toNat' },
    plus: { n: 2, ins: ['nat', 'nat'], out: 'nat', f: ([a, b]) => a + b, lean: ([a, b]) => `${a} + ${b}`, sym: '+', label: 'plus' },
  }
  // the four maps Bool → Bool, for the fields of bind
  const MAPS = {
    id: { f: v => v, lean: v => v, label: 'id' },
    not: { f: v => !v, lean: v => `!${arg(v)}`, label: 'not' },
    true: { f: () => true, lean: () => 'true', label: 'always T' },
    false: { f: () => false, lean: () => 'false', label: 'always F' },
  }
  const MAP_ORDER = ['id', 'not', 'true', 'false']
  // a map Bool → Bool as a small picture in a box at (x, y) of width w, height h: F and T above,
  // F and T below, a line from each value to its image (not: crossed)
  function mapGlyph(m, x, y, w, h) {
    const g = svg('g', { class: 'pg-mapglyph' }), xs = [x + w * 0.3, x + w * 0.7], y1 = y + h * 0.22, y2 = y + h * 0.78
    if (m) for (const v of [false, true]) g.append(svg('line', { x1: xs[+v], y1, x2: xs[+MAPS[m].f(v)], y2 }))
    for (const yy of [y1, y2]) for (const v of [false, true]) g.append(svg('circle', { class: v ? 'pg-mapdot-t' : 'pg-mapdot-f', cx: xs[+v], cy: yy, r: Math.max(2.5, h * 0.09) }))
    return g
  }
  // the kind of what a port carries: a coin (bool) or a number (nat); the output takes either
  const gateH = kind => GATES[kind]?.h ?? GH2
  const gateIn = (kind, i) => (GATES[kind].ins?.[i] === 'nat' ? 'nat' : 'bool')
  const gateOut = kind => GATES[kind].out ?? 'bool'
  Object.assign(DE, {
    'and': 'und', 'or': 'oder', 'xor': 'xor', 'nand': 'nand', 'plus': 'plus',
    'A number does not fit into an input for a trial.': 'Eine Zahl passt nicht in einen Eingang für einen Bernoulli-Versuch.', 'A trial does not fit into an input for a number (first toNat).': 'Ein Bernoulli-Versuch passt nicht in einen Eingang für eine Zahl (erst toNat).', 'Output': 'Ausgang', 'yours': 'deine', 'Gates': 'Bausteine',
    'Connect the output.': 'Verbinde den Ausgang.', 'An input of a gate is still open.': 'Ein Eingang eines Bausteins ist noch offen.',
    '{k} of {n} rows are right.': '{k} von {n} Zeilen stimmen.', 'Now tap an input (a circle above a block).': 'Tippe jetzt einen Eingang an (ein Kreis oben an einem Baustein).',
    'Now tap an output (a dot below a block).': 'Tippe jetzt einen Ausgang an (ein Punkt unten an einem Baustein).',
    'That would go round in a circle.': 'Das ginge im Kreis.', 'always T': 'immer T', 'always F': 'immer F',
    'Fill bind: a map into the field true, one into false (drag it in, or tap the field).': 'Füll bind: eine Abbildung ins Feld true, eine ins Feld false (hineinziehen, oder das Feld antippen).',
    'Drop the map into a field of bind (true or false).': 'Leg die Abbildung in ein Feld von bind (true oder false).',
    'First take an f; its field takes the map.': 'Nimm erst ein f; sein Feld nimmt die Abbildung.', 'Choose f: drag a map into f, or tap its field.': 'Wähle f: zieh eine Abbildung in f, oder tippe sein Feld an.',
    'Your circuit is {a}; build {b}.': 'Deine Schaltung ist {a}; bau {b}.', 'right for this f. Now the next map in f.': 'richtig für dieses f. Jetzt die nächste Abbildung in f.',
    'right, but this f does not count here. Choose another map in f.': 'richtig, aber dieses f zählt hier nicht. Wähle eine andere Abbildung in f.',
    'not right for this f. Choose another map in f.': 'nicht richtig für dieses f. Wähle eine andere Abbildung in f.', 'First take a bind; its fields take the maps.': 'Nimm erst ein bind; seine Felder nehmen die Abbildungen.', 'value': 'Wert',
    'The trial {y} can only depend on the trials drawn before it.': 'Der Versuch {y} kann nur von Versuchen abhängen, die vor ihm gezogen werden.',
    'Wire the trial {y}: which trial it is depends on a wire into it, from a trial above or a gate.': 'Verdrahte den Versuch {y}: welcher Versuch es ist, hängt von einem Draht in ihn hinein ab, von einem Versuch oben oder einem Baustein.',
    'previous row': 'vorige Zeile', 'next row': 'nächste Zeile', 'row {k} of {n}': 'Zeile {k} von {n}', 'hide': 'ausblenden',
    'Show the values row by row': 'Werte Zeile für Zeile zeigen', 'Or tap a row of the table.': 'Oder tippe eine Zeile der Tafel an.',
    'Now tap where it goes: a gate, or Output.': 'Tippe jetzt an, wohin es geht: einen Baustein oder den Ausgang.',
    'Now tap where it comes from: a trial above, or a gate.': 'Tippe jetzt an, woher es kommt: einen Versuch oben oder einen Baustein.',
    
    'Wire {g}: tap a trial above (or a gate), then {g}. Wires run from a dot ● down to a circle ○.': 'Verdrahte {g}: tippe einen Versuch oben (oder einen Baustein) an, dann {g}. Drähte laufen von einem Punkt ● nach unten zu einem Kreis ○.',
    'Drag gates onto the board, or tap them.': 'Zieh Bausteine aufs Spielfeld, oder tippe sie an.',

    'Task: build a circuit whose output has the distribution of the target.': 'Aufgabe: Bau eine Schaltung, deren Ausgang die Verteilung des Ziels hat.',
    'Tap a row to see its trials on the board.': 'Tippe eine Zeile an, um ihre Versuche auf dem Spielfeld zu sehen.', 'Drag the trial into a field, T or F.': 'Zieh den Versuch in ein Feld, T oder F.', 'Fill {y}: drag a trial into the field T and one into F (or tap a field).': 'Füll {y}: zieh einen Versuch ins Feld T und einen ins Feld F (oder tippe ein Feld an).',
    'P(row)': 'P(Zeile)', 'thrown': 'geworfen', '{n} throws': '{n} Würfe', 'Ber: true with probability': 'Ber: true mit Wahrscheinlichkeit', 'The mass of each output: the sum of P over its rows.': 'Die Masse jedes Ausgangs: die Summe von P über seine Zeilen.',
  })
  // the bin: one for the page, shown while a gate is dragged
  const trashCan = () => document.querySelector('body > .pg-bin') ?? document.body.appendChild(el('div', 'pg-bin', '🗑'))
  const CW = 480, CH = 620, GW = 112, GH2 = 60
  // (a coin that waits: a bind box, its two fields hold the coins for true and for false)
  const CTLW = 160, CTLH = 104
  // the distributions a field of a waiting coin can take, and their picture: a small histogram (false,
  // true, for the p of the picture) and the name
  const DISTS = ['p', '1-p', '1', '0']
  const distName = c => c === 'p' ? 'Ber p' : c === '1-p' ? 'Ber (σ p)' : c === '0' ? 'dirac false' : c === '1' ? 'dirac true' : `Ber (${c})`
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
    if (kind.startsWith('map:')) {
      const m = kind.slice(4), s = svg('svg', { viewBox: '0 0 64 58', class: 'pg-gate-icon pg-map-icon' })
      s.append(svg('rect', { class: 'pg-cslot pg-cslot-full', x: 7, y: 2, width: 50, height: 34, rx: 6 }), mapGlyph(m, 7, 2, 50, 34))
      s.append(svg('text', { class: 'pg-clabel', x: 32, y: 52, 'text-anchor': 'middle' }, tr(MAPS[m].label)))
      return s
    }
    const G = GATES[kind], H = gateH(kind), s = svg('svg', { viewBox: `${-GW / 2 - 3} ${-H / 2 - 11} ${GW + 6} ${H + 20}`, class: 'pg-gate-icon' + (G.slots ? ' pg-gate-icon-tall' : '') })
    const g = svg('g', { class: 'pg-cblock' })
    g.append(svg('rect', { x: -GW / 2, y: -H / 2, width: GW, height: H, rx: 12 }))
    if (G.slots) g.append(bindInside(null, 0, 0, kind))
    else { const pic = gatePicture(kind); pic.setAttribute('transform', 'translate(-14,-2)'); g.append(pic) }
    for (let i = 0; i < G.n; i++) g.append(svg('circle', { class: 'pg-cport' + (gateIn(kind, i) === 'nat' ? ' pg-cport-nat' : ''), cx: G.inPos?.[i][0] ?? -GW / 2 + GW * (i + 1) / (G.n + 1), cy: -H / 2 + (G.inPos?.[i][1] ?? 0), r: 9 }))
    G.ports?.forEach((t, i) => g.append(svg('text', { class: 'pg-cportname', x: -GW / 2 + GW * (i + 1) / (G.n + 1), y: -H / 2 + 21, 'text-anchor': 'middle' }, t)))
    g.append(svg('circle', { class: 'pg-cport' + (gateOut(kind) === 'nat' ? ' pg-cport-nat' : ''), 'data-kind': 'out', cx: 0, cy: H / 2, r: 7 }))
    s.append(g); return s
  }
  // the inside of bind (centre x, y): its two fields, `true` and `false`, each with its map (or empty)
  function bindInside(maps, x, y, kind = 'bind', on = null) {
    if (kind === 'f') {
      const g = svg('g'), H = GATES.f.h, x0 = x - 24, y0 = y - H / 2 + 14, m = maps?.[0] ?? null
      g.append(svg('rect', { class: 'pg-cslot' + (m ? ' pg-cslot-full' : ''), x: x0, y: y0, width: 48, height: 32, rx: 6, 'data-slot': 0 }))
      g.append(mapGlyph(m, x0, y0, 48, 32))
      g.append(svg('text', { class: 'pg-csym pg-csym-f', x, y: y + H / 2 - 12, 'text-anchor': 'middle' }, 'f'))
      return g
    }
    // read from top to bottom: c (on top) chooses, a blue fork with an arrow down into each field,
    // T and F; v comes in on the right side, at the F field, and again at the T field (the same value:
    // a line below the fields joins the two circles). The field chosen applies its map to v. In the row
    // shown (`on`: the value of c) the field not used and its lines fade.
    const g = svg('g'), H = GATES.bind.h, top = y - H / 2
    const off = i => on !== null && on !== undefined && (on ? 1 : 0) === i
    const cx = i => x + (i ? 23 : -33), vx = i => x + (i ? 51 : -5), yf = top + 26, yv = yf + 16, yl = top + 68
    g.append(svg('path', { class: 'pg-cbr pg-cbr-c', d: `M ${x} ${top} V ${top + 10}` }))
    ;[0, 1].forEach(i => {
      g.append(svg('path', { class: 'pg-cbr pg-cbr-c' + (off(i) ? ' pg-cbr-off' : ''), d: `M ${x} ${top + 10} H ${cx(i)} V ${yf} M ${cx(i) - 4} ${yf - 5} L ${cx(i)} ${yf} L ${cx(i) + 4} ${yf - 5}` }))
      g.append(svg('text', { class: 'pg-cbr-label' + (off(i) ? ' pg-cbr-off' : ''), x: cx(i) + (i ? 10 : -10), y: top + 22, 'text-anchor': 'middle' }, i ? 'F' : 'T'))
      const x0 = cx(i) - 19, m = maps?.[i] ?? null
      g.append(svg('rect', { class: 'pg-cslot' + (m ? ' pg-cslot-full' : '') + (off(i) ? ' pg-cbr-off' : ''), x: x0, y: yf, width: 38, height: 32, rx: 6, 'data-slot': i }))
      g.append(mapGlyph(m, x0, yf, 38, 32))
    })
    // (v: the line below the fields from the input at F to its copy at T)
    g.append(svg('path', { class: 'pg-cbr pg-cbr-v', d: `M ${vx(1)} ${yv + 9} V ${yl} H ${x + 8}` }))
    g.append(svg('path', { class: 'pg-cbr pg-cbr-v' + (off(0) ? ' pg-cbr-off' : ''), d: `M ${x + 8} ${yl} H ${vx(0)} V ${yv + 8}` }))
    g.append(svg('circle', { class: 'pg-cport-ghost' + (off(0) ? ' pg-cbr-off' : ''), cx: vx(0), cy: yv, r: 8 }))
    g.append(svg('text', { class: 'pg-clabel', x, y: y + H / 2 - 8, 'text-anchor': 'middle' }, 'bind'))
    return g
  }
  // the picture of a gate: its sign, its name below
  function gatePicture(kind) {
    const G = GATES[kind], g = svg('g', { class: 'pg-gpic' })
    // (a gate with names at its inputs: its name alone, below them)
    if (G.ports) { g.append(svg('text', { class: 'pg-csym', x: 14, y: 18, 'text-anchor': 'middle' }, G.sym)); return g }
    g.append(svg('text', { class: 'pg-csym', x: 0, y: 4, 'text-anchor': 'middle' }, G.sym))
    g.append(svg('text', { class: 'pg-clabel', x: 0, y: 22, 'text-anchor': 'middle' }, tr(G.label)))
    return g
  }

  // A level in Lean only (`::::leanonly`): no board; the stage shows its proof at once.
  // The abbreviations of Lean's editors, for the input of a proof: `\l` for ←, `\to` for →, …
  const ABBREV = { l: '←', leftarrow: '←', '<-': '←', r: '→', to: '→', '->': '→', rightarrow: '→', and: '∧', or: '∨', not: '¬', neg: '¬',
    ne: '≠', '=n': '≠', le: '≤', ge: '≥', top: '⊤', bot: '⊥', infty: '∞', inf: '∞', mu: 'μ', nu: 'ν', sigma: 'σ', all: '∀', forall: '∀', ex: '∃', exists: '∃',
    in: '∈', notin: '∉', circ: '∘', o: '∘', x: '×', times: '×', up: '↑', '_0': '₀', '_1': '₁', '_2': '₂', '_3': '₃', '_4': '₄' }
  // (`final`: the line is sent, an abbreviation at its end counts too; else only one followed by a space, bracket or comma)
  const unabbrev = (text, final) => text.replace(final ? /\\([A-Za-z_0-9<>=-]+)(?=[\s\[\](),]|$)/g : /\\([A-Za-z_0-9<>=-]+)(?=[\s\[\](),])/g, (m, k) => ABBREV[k] ?? m)

  class LeanOnly {
    constructor(root, index) { this.root = root; this.index = index; this.board = root.querySelector('.pg-board'); this.picture = null; this.key = `pg:${location.pathname}:${index}` }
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
      this.lean = simpToLean(this.tactic, simpRulesOf(names('inventory'), names('new')))
      // (t₁; t₂: two lines for Lean, which takes one tactic per line)
        .replace(/(?<!<)\s*;\s*(?!>)/g, '\n')
      this.answer = new Set((d.answer || '').split(',').map(s => Number(s.trim()) - 1).filter(i => i >= 0))
      this.board = root.querySelector('.pg-board'); this.picture = null
      this.key = `pg:${location.pathname}:${index}`
      this.picked = new Set(); this.verdicts = null; this.msg = ''; this.busy = false; this.wrong = false
      try { for (const i of JSON.parse(localStorage.getItem(this.key + ':picked') ?? '[]')) this.picked.add(i) } catch {}
      if (this.solved) this.ask().then(() => this.render())
      this.render()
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
    async post(path, body) {
      const r = await fetch(BACKEND.replace(/\/$/, '') + path, { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify(body) })
      return JSON.parse(await r.text())
    }
    // what Lean says about each statement: proved by the tactic, or the first error
    async ask() {
      if (this.verdicts) return
      if (!BACKEND) { this.verdicts = this.statements.map((_, i) => ({ ok: this.answer.has(i), text: '' })); return }
      this.verdicts = await Promise.all(this.statements.map(async s => {
        const st = await this.post('/start', { context: this.context, statement: leanStatement(s) })
        if (st.error) return { ok: false, text: st.error.message }
        const r = await this.post('/check', { session: st.session, proof: this.lean })
        if (r.error) return { ok: false, text: r.error.message }
        const bad = r.steps.flatMap(x => x.diags.filter(g => g.severity === 1).map(g => g.message.text))
        if (!bad.length && r.completed) return { ok: true, text: '' }
        // (t₁ <;> t₂ that fails: the goals t₂ does not close, with t₁ <;> try (t₂))
        const k = this.lean.lastIndexOf('<;>'), kt = this.tactic.lastIndexOf('<;>')
        if (k >= 0) {
          const st2 = await this.post('/start', { context: this.context, statement: leanStatement(s) })
          const r2 = st2.error ? st2 : await this.post('/check', { session: st2.session, proof: `${this.lean.slice(0, k)}<;> try (${this.lean.slice(k + 3).trim()})` })
          const gs = r2.error ? [] : r2.steps[r2.steps.length - 1].goals.map(g => g.goal.text.split('\n').filter(l => !/^case /.test(l)).join('\n'))
          if (gs.length) return { ok: false, text: tr('{t} does not close:', { t: this.tactic.slice(kt + 3).trim() }) + '\n' + gs.join('\n\n') }
        }
        return { ok: false, text: bad[0] ?? tr('Goals remain.') }
      }))
    }
    async check() {
      this.busy = true; this.msg = tr('Lean is thinking …'); this.render()
      try { await this.ask() } catch (e) { this.verdicts = null; this.busy = false; this.msg = tr('Lean cannot be reached: {e}', { e: String(e) }); this.render(); return }
      this.busy = false
      if (this.same()) {
        this.msg = tr('Right: this is what Lean says.')
        try { localStorage.setItem(this.key, '1') } catch {}
        this.render(); this.onSolved?.()
      } else { this.msg = tr('Not quite: at least one choice is wrong.'); this.wrong = true; this.render() }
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
      const q = el('div', 'pg-quiz-q'); q.append(tr('Tap every statement that '), el('code', '', this.tactic), tr(' proves.'))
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
  const fillText = v => (v === '1-p' ? '1 − p' : v)
  const FILL_BOARDS = {
    // (in DiscreteMeasure, before the coins: the distribution is any P, its masses P true and P false)
    maps: { kind: 'map', trial: 'p', mu: true, cols: [{ map: 'id', answer: ['p'] }, { map: 'not', answer: ['1-p'] }, { map: 'true', answer: ['1'] }, { map: 'false', answer: ['0'] }] },
    // (the coin thrown second: at T when the first draw is true, at F else; its mass at true is what is filled in)
    bind: { kind: 'bind', trial: 'p', cols: [['1', '0'], ['p', '0'], ['1', 'p'], ['1-p', '1-p']].map(k => ({ kern: k, answer: k })) },
  }
  Object.assign(DE, { 'Tap a field of an output to fill in its mass at true.': 'Tippe ein Feld eines Ausgangs an, um seine Masse bei true einzutragen.',
    'Task: fill in the mass at true after each map.': 'Aufgabe: Trag nach jeder Abbildung die Masse bei true ein.',
    'Task: fill in the mass at true after each second trial.': 'Aufgabe: Trag nach jedem zweiten Versuch die Masse bei true ein.',
    'Right: every mass is where the map sends it.': 'Richtig: Jede Masse ist dort, wohin die Abbildung sie schickt.',
    'Right: two ways to true, each weighted with the first draw.': 'Richtig: Zwei Wege zu true, jeder gewichtet mit dem ersten Zug.',
    'Not quite: at least one mass is wrong.': 'Noch nicht: Mindestens eine Masse stimmt nicht.' })
  class Fill {
    constructor(root, index, onSolved) {
      this.root = root; this.index = index; this.onSolved = onSolved
      this.spec = FILL_BOARDS[root.dataset.board] ?? FILL_BOARDS.maps
      this.board = root.querySelector('.pg-board'); this.picture = null
      this.key = `pg:${location.pathname}:${index}`
      // (the values chosen: per output, one per field)
      this.picks = this.empty()
      try { const p = JSON.parse(localStorage.getItem(this.key + ':fill') ?? 'null'); if (Array.isArray(p) && p.length === this.picks.length && p.every((c, k) => Array.isArray(c) && c.length === this.picks[k].length && c.every(v => v === null || FILL_VALUES.includes(v)))) this.picks = p } catch {}
      // (solved before, but nothing to show, as after a change of the board: its solution)
      if (this.solved && !this.picks.some(c => c.some(Boolean))) this.picks = this.spec.cols.map(c => [...c.answer])
      this.wrong = false; this.open = null
      this.render()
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
    status() { return this.right ? this.rightText() : this.wrong ? tr('Not quite: at least one mass is wrong.') : tr('Tap a field of an output to fill in its mass at true.') }
    rightText() { return this.spec.kind === 'bind' ? tr('Right: two ways to true, each weighted with the first draw.') : tr('Right: every mass is where the map sends it.') }
    undo() {}
    reset() { this.picks = this.empty(); this.wrong = false; this.open = null; this.save(); this.render() }
    save() { try { localStorage.setItem(this.key + ':fill', JSON.stringify(this.picks)) } catch {} }
    // the mass at true of output k (null while a field is empty): the value, or p · a + (1 − p) · b
    mass(k) {
      const v = this.picks[k]
      if (v.some(x => x === null)) return null
      return parsePoly1(this.spec.kind === 'bind' ? `p*(${v[0]})+(1-p)*(${v[1]})` : v[0])
    }
    put(c, i, v) {
      this.picks[c][i] = v; this.open = null; this.wrong = false; this.save()
      if (this.picks.every(p => p.every(Boolean))) {
        if (this.right) {
          try { localStorage.setItem(this.key, '1') } catch {}
          this.render(); this.onRendered?.(); this.onSolved?.(); return
        }
        this.wrong = true
      }
      this.render()
    }
    // a field to fill in: dashed while empty; a tap opens the choice
    field(k, j, x, y, w, h) {
      const v = this.picks[k][j], f = svg('g', { class: 'pg-fill-field' + (this.open?.[0] === k && this.open?.[1] === j ? ' pg-fill-open' : ''), 'data-col': k, 'data-i': j, 'data-answer': this.spec.cols[k].answer[j], 'data-value': v ?? '' })
      f.append(svg('rect', { class: 'pg-cslot' + (v ? ' pg-cslot-full' : ''), x, y, width: w, height: h, rx: 6 }))
      f.append(svg('text', { class: v ? 'pg-tmass pg-fill-v' + (this.spec.mu ? ' pg-fill-mu' : '') + (this.right ? ' pg-tmass-ok' : '') : 'pg-cfield pg-cfield-empty', x: x + w / 2, y: y + h / 2 + 5, 'text-anchor': 'middle' }, v ? this.txt(v) : '?'))
      f.addEventListener('click', ev => { ev.stopPropagation(); this.open = this.open?.[0] === k && this.open?.[1] === j ? null : [k, j]; this.render() })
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
        // (the coin with its bars; below, not its Lean name, which is too long here, but its mass at true)
        const d = distGlyph(kern[i], cx(i) - fw / 2, yf, fw, fh); d.querySelector('text')?.remove()
        g.append(svg('rect', { class: 'pg-cslot pg-cslot-full', x: cx(i) - fw / 2, y: yf, width: fw, height: fh, rx: 6 }), d)
        g.append(svg('text', { class: 'pg-cfield', x: cx(i), y: yf + fh - 3, 'text-anchor': 'middle' }, fillText(kern[i])))
      })
      g.append(svg('circle', { class: 'pg-cport', cx: x, cy: top, r: 9 }), svg('circle', { class: 'pg-cport', cx: x, cy: top + h, r: 7 }))
      return g
    }
    render() {
      const bind = this.spec.kind === 'bind', n = this.spec.cols.length, W = CW, xs = this.spec.cols.map((_, k) => W * (2 * k + 1) / (2 * n))
      const gy = 196, gw = bind ? 108 : 100, gh = bind ? 88 : 76, oy = 292, ow = 114, rh = 24, hist = 64
      const oh = bind ? 206 : 132, H = oy + oh + 18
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
          // the map: a block with its picture, as in the fields of bind, and its name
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
        og.append(svg('text', { class: 'pg-tmass pg-fill-auto' + (this.spec.mu ? ' pg-fill-mu' : '') + (this.right ? ' pg-tmass-ok' : ''), x: cx(0), y: fy + rh / 2 + 7, 'text-anchor': 'middle' }, ms[0] ? this.txt(showPoly(ms[0])) : '·'))
        if (!bind) og.append(this.field(k, 0, cx(1) - cw / 2 + 2, fy, cw - 4, rh + 4))
        else {
          og.append(svg('text', { class: 'pg-tmass pg-fill-auto' + (this.right ? ' pg-tmass-ok' : ''), x: cx(1), y: fy + rh / 2 + 7, 'text-anchor': 'middle' }, ms[1] ? showPoly(ms[1]) : '·'))
          // true: the two ways, first draw true (p) and false (1 − p), times the mass at true of the coin then
          const ly = fy + rh + 8, fw = 40, fx = x0 + ow - fw - 6
          og.append(svg('line', { class: 'pg-chist-axis', x1: x0 + 6, y1: ly, x2: x0 + ow - 6, y2: ly }))
          ;[['p ·', 0], ['+ (1−p) ·', 1]].forEach(([t, j]) => {
            const yy = ly + 6 + j * (rh + 8)
            og.append(svg('text', { class: 'pg-fill-eq', x: fx - 5, y: yy + rh / 2 + 6, 'text-anchor': 'end' }, t))
            og.append(this.field(k, j, fx, yy, fw, rh + 4))
          })
        }
        og.append(svg('circle', { class: 'pg-cport', cx: x, cy: oy, r: 9 }))
        s.append(og)
      })
      s.addEventListener('click', () => { if (this.open) { this.open = null; this.render() } })
      const task = el('div', 'pg-task'); task.append(el('b', '', tr(bind ? 'Task: fill in the mass at true after each second trial.' : 'Task: fill in the mass at true after each map.')))
      const wrap = el('div', 'pg-fill-wrap'); wrap.append(s)
      this.picture = wrap
      showBoard(this, [task, wrap, ...(this.wrong ? [el('div', 'pg-quiz-warn', '✗ ' + tr('Not quite: at least one mass is wrong.'))] : [])])
      // the choice at the field tapped: p, 1 − p, 1, 0, as the choice of rw, apply, … at a theorem
      if (this.open) {
        const [k, j] = this.open, pop = el('span', 'pg-chip-pop pg-fill-pop')
        for (const v of FILL_VALUES) {
          const c = el('button', 'pg-chip pg-chip-choice', this.txt(v)); c.type = 'button'; c.dataset.value = v
          onTap(c, ev => { ev.stopPropagation(); this.put(k, j, v) })
          pop.append(c)
        }
        const x = el('button', 'pg-chip-x', '✕'); x.type = 'button'; x.addEventListener('click', ev => { ev.stopPropagation(); this.open = null; this.render() })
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
      // (an input `y:*|0` depends on a wire: `y ∈ if c then {F, T} else {F}`; rows without it fall away)
      const ins = d.inputs.split(/\s+/).filter(Boolean)
      this.names = ins.map(t => t.split(':')[0])
      this.gates = d.gates.split(',').map(g => g.trim()).filter(g => GATES[g])
      // the target: a value per row, `0`/`1` for false/true, or numbers after `nat` (`nat 0112`)
      this.natOut = /^nat\s/.test(d.table ?? '')
      this.table = (d.table ?? '').replace(/^nat\s+/, '').replace(/\s+/g, '')
      this.goal = d.goal ?? ''
      // (an unknown map f: the circuit must be `shape`; with `every`, it is checked for each of these maps)
      this.shape = d.shape ?? ''
      // (the maps there are for the fields: all four, or those of `maps`, as a hypothesis on f allows)
      this.allowed = (d.maps ?? '').split(/[\s,]+/).filter(m => MAPS[m])
      if (!this.allowed.length) this.allowed = MAP_ORDER
      this.every = []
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
      this.ctl0 = this.random ? this.coins.map(c => (c.includes('|') ? c.split('|') : null)) : ins.map(t => (t.includes(':') ? t.split(':')[1].split('|') : null))
      this.binds = this.ctl0.some(Boolean)
      this.openFields = this.ctl0.some(c => c?.includes('?'))
      // (`target := "f bernoulli p"`: the target is the distribution pushed through the map in `f`)
      this.targetF = this.random && /^f\s/.test(d.target)
      this.target0 = this.random ? parseDist(d.target.replace(/^f\s+/, '')) : null
      this.board = root.querySelector('.pg-board')
      this.key = `pg:${location.pathname}:${index}`
      this.row = null; this.sel = null; this.selWire = null; this.selBlock = null
      this.history = []
      // the throws (with coins): how often each row came; they stay when the circuit changes
      this.counts = this.rows.map(() => 0); this.thrown = 0
      this.load()
      this.render()
    }
    get solved() { try { return localStorage.getItem(this.key) === '1' } catch { return false } }

    // ---- the circuit: the fixed blocks (inputs, output) and the gates and wires of the player
    // what lies beside the board: the gates, and with bind the four maps for its fields
    // the coins of a waiting coin: as the level says, or as the player chose (null: still open)
    get ctl() { return this.ctl0.map((c, k) => c && c.map((v, i) => (v === '?' ? (this.picks?.[k]?.[i] ?? null) : v))) }
    get paletteKinds() {
      if (this.openFields) return [...this.gates, ...DISTS.map(d => 'dist:' + d)]
      return this.gates.some(k => GATES[k].slots) || this.fixedGates.some(f => GATES[f.kind].slots) ? [...this.gates, ...this.allowed.map(m => 'map:' + m)] : this.gates }
    // the map in f (the same in every f)
    get target() {
      const t = this.target0, m = this.fmap
      if (!this.targetF || !t || !m) return t
      const mass = new Map()
      for (const [k, q] of t.mass) { const k2 = String(MAPS[m].f(k === 'true')); mass.set(k2, (mass.get(k2) ?? ZERO).add(q)) }
      return { space: t.space, mass }
    }
    get fmap() { return this.gatesOn.find(g => GATES[g.kind].shared)?.maps?.[0] ?? null }
    setMap(id, i, m) {
      const g = this.block(id)
      for (const h of GATES[g.kind].shared ? this.gatesOn.filter(h => h.kind === g.kind) : [g]) { h.maps = [...(h.maps ?? [null, null])]; h.maps[i] = m }
    }
    load() {
      let saved = null
      try { saved = JSON.parse(localStorage.getItem(this.key + ':circuit') ?? 'null') } catch {}
      this.gatesOn = saved?.gates ?? []   // { id, kind, x, y }
      this.wires = saved?.wires ?? []     // { from: id, to: id, i }
      this.putFixed()
      this.seq = saved?.seq ?? 1
      this.seen = saved?.seen ?? []       // (with every) the maps f for which the circuit was right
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
    save() { try { localStorage.setItem(this.key + ':circuit', JSON.stringify({ gates: this.gatesOn, wires: this.wires, seq: this.seq, seen: this.seen, picks: this.picks })) } catch {} }
    inputAt(k) {
      // (a coin thrown after others, which coin depending on a wire: on the left, one below the other)
      // (with coins: below the coin it waits on, when that is a coin of the top row and has a column of its
      // own, as in `p ?|? p ?|?`; else in the middle, one below the other)
      if (this.ctl0?.[k] && this.random) {
        const tops = this.names.filter((_, j) => !this.ctl0[j]), from = this.wires?.find(w => w.to === this.names[k])?.from
        if (tops.length > 1 && tops.includes(from)) {
          const below = this.names.slice(0, k).filter((x, j) => this.ctl0[j] && this.wires.find(w => w.to === x)?.from === from).length
          return { x: this.inputAt(this.names.indexOf(from)).x, y: 185 + 140 * below }
        }
        return { x: this.CW / 2, y: 185 + 140 * this.ctl0.slice(0, k).filter(Boolean).length }
      }
      if (this.ctl0?.[k]) return { x: 110, y: 170 + 115 * this.ctl.slice(0, k).filter(Boolean).length }
      const top = this.names.map((_, j) => j).filter(j => !this.ctl?.[j]), r = top.indexOf(k)
      return { x: this.CW * (r + 1) / (top.length + 1), y: 48 }
    }
    get outAt() { return { x: this.CW / 2, y: this.CH - 46 } }
    // the output box: with a truth table as target, the target drawn in it (a column per row)
    outBox() {
      if (this.random) {
        // the target on the board: a column for each value, its mass in the target and in the output
        const t = this.target, keys = axis(t.space, [...t.mass.keys()])
        const longest = Math.max(...keys.map(k => String(t.mass.get(k) ?? ZERO).length), 3)
        const cols = keys.length, cw = Math.max(46, Math.min(Math.floor((this.CW - 104) / cols), longest * 8 + 14)), rh = 24
        // (above the masses a small histogram: the target dashed, the output filled, for the p of the picture)
        const hist = 64, h = 12 + hist + 3 * rh + 8, w = 84 + cols * cw + 12
        return { x: this.CW / 2, top: this.CH - 12 - h, w, h, cw, rh, keys, hist }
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
        if (open) f.addEventListener('click', ev => { if (this.sel) return; ev.stopPropagation(); this.cycleField(k, i) })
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
      const H = gateH(g.kind)
      const P = GATES[g.kind].inPos?.[i]
      if (kind !== 'out' && P) return { x: g.x + P[0], y: g.y - H / 2 + P[1], side: P[2] }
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
    undo() { const h = this.history.pop(); if (!h) return; const o = JSON.parse(h); this.gatesOn = o.gates; this.wires = o.wires; this.seq = o.seq; this.picks = o.picks ?? {}; this.save(); this.render() }
    // (something on the board beyond what the level starts with: also after a reload, with no history)
    get canReset() { return this.gatesOn.length > this.fixedGates.length || this.wires.length > this.fixedWires.length || this.gatesOn.some(g => g.maps?.some(Boolean)) || Object.values(this.picks ?? {}).some(p => p.some(Boolean)) }
    // (the level from scratch: what is stored of it goes too, also that it was solved)
    reset() {
      if (!this.canReset) return
      this.change(() => { this.gatesOn = []; this.wires = []; this.seq = 1; this.seen = []; this.picks = {}; this.putFixed() })
      try { localStorage.removeItem(this.key) } catch {}
      this.render(); this.onSolved?.(false)
    }
    get canUndo() { return this.history.length > 0 }
    // a gate: where it is dropped, or in the first free place
    addGate(kind, at) {
      if (kind.startsWith('map:')) return this.putMap(kind.slice(4), at)
      if (kind.startsWith('dist:')) return this.putDist(kind.slice(5), at)
      if (!at) {
        const spots = []
        // (one below the other first: a chain of gates runs straight down)
        for (const x of this.big ? [this.CW / 2, this.CW / 2 - 220, this.CW / 2 + 220] : [this.CW / 2, this.CW / 2 - 135, this.CW / 2 + 135]) for (const y of this.binds ? [265, 345, 420, 500, 580] : this.big ? [170, 280, 385, 490] : [160, 260, 360]) spots.push({ x, y })
        // (not on a coin that waits, nor right below it: its output stays free)
        const boxes = this.random ? this.names.map((_, k) => k).filter(k => this.ctl0[k]).map(k => this.inputAt(k)) : []
        const clear = s => !boxes.some(b => Math.abs(b.x - s.x) < (CTLW + GW) / 2 + 10 && s.y - gateH(kind) / 2 < b.y + CTLH / 2 + 40 && s.y + gateH(kind) / 2 > b.y - CTLH / 2 - 10)
        at = spots.filter(s => s.y + gateH(kind) / 2 + 30 <= this.outBox().top && clear(s)).find(s => !this.gatesOn.some(g => Math.abs(g.x - s.x) < GW && Math.abs(g.y - s.y) < (gateH(g.kind) + gateH(kind)) / 2 + 20)) ?? { x: this.CW / 2, y: this.CH / 2 }
      }
      const c = this.clamp(at, kind)
      this.change(() => { this.gatesOn.push({ id: `g${this.seq++}`, kind, x: c.x, y: c.y, ...(GATES[kind].slots ? { maps: GATES[kind].shared ? [this.fmap] : [null, null] } : {}) }) })
    }
    // a map into a field of bind: where it is dropped (the field on that side), or a tap: the first empty field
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
    putMap(m, at) {
      const binds = this.gatesOn.filter(g => GATES[g.kind].slots)
      let gate = null, i = 0
      if (at) {
        gate = binds.find(g => Math.abs(at.x - g.x) <= GW / 2 + 10 && Math.abs(at.y - g.y) <= gateH(g.kind) / 2 + 10)
        i = gate && GATES[gate.kind].slots > 1 && at.x > gate.x ? 1 : 0
      } else {
        gate = [...binds].reverse().find(g => [...Array(GATES[g.kind].slots).keys()].some(i => !g.maps?.[i])); if (gate) i = gate.maps?.[0] ? 1 : 0
      }
      if (!gate && binds.some(g => GATES[g.kind].shared)) gate = binds.find(g => GATES[g.kind].shared)
      if (!gate) { this.flash(tr(binds.length ? 'Drop the map into a field of bind (true or false).' : this.gates.includes('f') ? 'First take an f; its field takes the map.' : 'First take a bind; its fields take the maps.')); return }
      this.change(() => this.setMap(gate.id, i, m))
    }
    // a tap on a field: the next of the four maps
    cycleSlot(id, i) {
      this.change(() => { const g = this.block(id); this.setMap(id, i, this.allowed[(this.allowed.indexOf(g.maps?.[i] ?? null) + 1) % this.allowed.length]) })
    }
    clamp(a, kind) { const H = kind ? gateH(kind) : GH2; return { x: Math.max(GW / 2 + 6, Math.min(this.CW - GW / 2 - 6, a.x)), y: Math.max(90 + H / 2, Math.min(this.outBox().top - H / 2 - 30, a.y)) } }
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
        return (memo[id] = id === 'out' ? ins[0] : GATES[this.block(id).kind].f(ins, this.block(id)))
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
    // a hundred throws of the coins at the inputs, for the p of the picture
    throwMany(n) {
      const ms = this.rows.map(r => this.mass(r)?.value(P) ?? 0)
      for (let j = 0; j < n; j++) {
        let u = Math.random() * ms.reduce((a, b) => a + b, 0), r = 0
        while (r < ms.length - 1 && u >= ms[r]) u -= ms[r++]
        this.counts[r]++
      }
      this.thrown += n; this.render()
    }
    want(k) {
      // (`f`: the target is f itself, for the map now in f)
      if (this.table === 'f') { const m = this.fmap; return m ? MAPS[m].f(this.rows[k][0]) : null }
      const c = this.table[this.table.length - 1 - k]; return c === '-' ? null : this.natOut ? Number(c) : c === '1'
    }
    // (without coins) whether a row is there: a dependent input takes only the values its wire allows
    // (null while a dependent input is not wired)
    present(row) {
      if (!this.binds) return true
      const vals = this.values(row)
      for (let k = 0; k < row.length; k++) {
        if (!this.ctl[k]) continue
        const w = this.wireTo(this.names[k], 0), c = w ? vals[w.from] : null
        if (c === null || c === undefined) return null
        const a = this.ctl[k][c ? 0 : 1]
        if (a !== '*' && (a === '1') !== row[k]) return false
      }
      return true
    }
    rowOk(k, outs) {
      const there = this.present(this.rows[k]), want = this.want(k)
      if (there === null) return false
      if (!there) return want === null
      // (without dependent inputs `-` is a row that does not count)
      if (want === null) return !this.binds && this.table !== 'f'
      return outs[k] === want
    }
    // the circuit as it has to be (with f), every field filled, and right in every row
    get right() {
      const outs = this.outputs()
      if (outs.some(o => o === null)) return false
      if (this.gatesOn.some(g => GATES[g.kind].slots && [...Array(GATES[g.kind].slots).keys()].some(i => !g.maps?.[i]))) return false
      return outs.every((o, k) => this.rowOk(k, outs))
    }
    // (the circuit of the statement: brackets around a single !x do not count)
    get shapeOk() { const n = s => s.replace(/\s+/g, ' ').replace(/\((!\w+)\)/g, '$1'); return !this.shape || n(this.leanExpr()) === n(this.shape) }
    get done() {
      if (this.every.length) return this.every.every(m => this.seen.includes(m)) && !!this.shape && this.leanExpr().replace(/\s+/g, ' ') === this.shape
      const outs = this.outputs()
      if (outs.some(o => o === null)) return false
      if (this.gatesOn.some(g => GATES[g.kind].slots && [...Array(GATES[g.kind].slots).keys()].some(i => !g.maps?.[i]))) return false
      // (every circuit with the right table or distribution solves the board, `!!x && !x` too; the
      // statement in Lean stays the level's, and the status names it when the circuit is another)
      if (this.random) { const d = this.dist(); return !!d && sameDist(d, this.target) }
      return outs.every((o, k) => this.rowOk(k, outs))
    }
    // the circuit as Lean writes it
    leanExpr(id = 'out') {
      if (this.names.includes(id)) return id
      const n = this.inputsOf(id), ins = [...Array(n).keys()].map(i => { const w = this.wireTo(id, i); return w ? this.leanExpr(w.from) : '?' })
      return id === 'out' ? ins[0] : GATES[this.block(id).kind].lean(ins, this.block(id))
    }
    leanCoin(c) { return c === null || c === undefined ? '?' : distName(c) }
    // a dependent input without coins: the values it may take, `if c then {F, T} else {F}`
    setOf(k) {
      const w = this.wireTo(this.names[k], 0), set = a => (a === '*' ? '{F, T}' : a === '1' ? '{T}' : '{F}')
      return `if ${w ? this.leanExpr(w.from) : '?'} then ${set(this.ctl[k][0])} else ${set(this.ctl[k][1])}`
    }
    // the coin of input k in Lean: with a wire into it, `if c then … else …`
    leanCoinOf(k) {
      if (!this.ctl[k]) return this.leanCoin(this.coins[k])
      const w = this.wireTo(this.names[k], 0)
      return `bif ${w ? this.leanExpr(w.from) : '?'} then ${this.leanCoin(this.ctl[k][0])} else ${this.leanCoin(this.ctl[k][1])}`
    }
    leanState() {
      const e = this.leanExpr()
      if (!this.random) return `fun ${this.names.join(' ')} => ${e}`
      return `do_rand ${this.names.map((x, k) => `let ${x} ← ${this.leanCoinOf(k)}`).join('; ')}; dirac (${e})`
    }
    // the target table as a decision by cases, input after input: `bif x then (bif y then true else
    // false) else …` (null with a row that does not count). (Not `fun | … => …`: its auxiliary
    // definition is unknown to the proof states of the REPL.)
    tableFn() {
      const ws = this.rows.map((r, k) => this.want(k))
      if (ws.some(w => w === null)) return null
      const n = this.names.length
      const tree = (k, row) => k === n ? String(ws[this.rows.findIndex(r => r.every((v, j) => v === row[j]))])
        : `(bif ${this.names[k]} then ${tree(k + 1, [...row, true])} else ${tree(k + 1, [...row, false])})`
      return tree(0, [])
    }
    // the statement of a circuit: it is the target table, `(x && y) = (bif x then … else …)`
    // (the level's own statement, `(x : Bool) : (x || !x) = true`, with the circuit built on the side
    // that is not the goal: the goal may stand left, `(x || y) = !(!x && !y)`; else circuit = goal, or table)
    statement() {
      const t = this.tableFn(), xs = this.names.join(' '), e = this.leanExpr()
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
      return `(${xs} : Bool) : (${e}) = ${this.goal ? `(${this.goal})` : t}`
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
      if (this.done) return 'goals accomplished 🎉' + (this.shapeOk ? '' : ' ' + tr('In Lean: {s}.', { s: this.shape }))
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
      const empty = this.gatesOn.find(g => GATES[g.kind].slots && [...Array(GATES[g.kind].slots).keys()].some(i => !g.maps?.[i]))
      if (empty && !open) return tr(empty.kind === 'f' ? 'Choose f: drag a map into f, or tap its field.' : 'Fill bind: a map into the field true, one into false (drag it in, or tap the field).')
      if (open) return tr('Wire {g}: tap a trial above (or a gate), then {g}. Wires run from a dot ● down to a circle ○.', { g: tr(GATES[open.kind].label) })
      if (!this.wireTo('out', 0)) return ''
      const outs = this.outputs()
      if (outs.some(o => o === null)) return tr('An input of a gate is still open.')
      if (this.every.length) {
        const ticks = this.every.map(m => `${tr(MAPS[m].label)} ${this.seen.includes(m) ? '✓' : '·'}`).join('  ')
        return `f: ${ticks} — ` + tr(this.right && this.every.includes(this.fmap) ? 'right for this f. Now the next map in f.' : this.right ? 'right, but this f does not count here. Choose another map in f.' : 'not right for this f. Choose another map in f.')
      }
      if (this.random) {
        const d = this.dist(), t = this.target
        if (!d) return tr('An input of a gate is still open.')
        if (d.space !== t.space) return tr('The distribution lives on {a}, the target on {b}.', { a: spaceName(d.space), b: spaceName(t.space) })
        const k = axis(t.space, [...d.mass.keys(), ...t.mass.keys()]).find(k => !(d.mass.get(k) ?? ZERO).eq(t.mass.get(k) ?? ZERO)) ?? 'true'
        return tr('At {k}: P = {m}, the target has {t}.', { k, m: String(new Poly((d.mass.get(k) ?? ZERO).c)), t: String(t.mass.get(k) ?? ZERO) })
      }
      const k = outs.filter((o, r) => this.rowOk(r, outs)).length
      return tr('{k} of {n} rows are right.', { k, n: outs.length })
    }
    check() {
      // (with every: a map f for which the circuit is right is ticked off)
      if (this.every.length && !this.random && this.right && this.every.includes(this.fmap) && !this.seen.includes(this.fmap)) { this.seen = [...this.seen, this.fmap]; this.save(); this.render() }
      if (!this.done) return
      if (this.shape && !this.shapeOk) this.commute()
      const first = !this.solved
      try { localStorage.setItem(this.key, '1') } catch {}
      this.render()
      this.onSolved?.(first)
    }
    // (the circuit of the statement up to the order of the inputs of and, or, xor, `!x && x` for
    // `x && !x`: their wires swapped, so that the board is the statement as it stands)
    commute() {
      const sym = this.gatesOn.filter(g => ['and', 'or', 'xor'].includes(g.kind) && ![0, 1].some(i => this.wireTo(g.id, i)?.fixed))
      if (!sym.length || sym.length > 8) return
      const n = s => s.replace(/\s+/g, ' ').replace(/\((!\w+)\)/g, '$1')
      const flip = m => sym.forEach((g, j) => { if (m >> j & 1) this.wires.forEach(w => { if (w.to === g.id && w.i < 2) w.i = 1 - w.i }) })
      for (let m = 1; m < 1 << sym.length; m++) {
        flip(m)
        if (n(this.leanExpr()) === n(this.shape)) { this.save(); this.render(); return }
        flip(m)
      }
    }
    flash(text) { if (!this.info) return; this.info.textContent = text; this.info.classList.add('pg-warn'); setTimeout(() => this.info.classList.remove('pg-warn'), 1500) }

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
        const start = this.toSvg(ev), bin = trashCan()
        let moved = false, d = { x: 0, y: 0 }
        const move = e => {
          if (this.pinched) { if (moved) { moved = false; g.removeAttribute('transform'); bin.classList.remove('pg-bin-shown', 'pg-bin-hot'); this.render() } return }
          const now = this.toSvg(e); d = { x: now.x - start.x, y: now.y - start.y }
          if (!moved && Math.hypot(d.x, d.y) < 6) return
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
          if (!moved) { if (e.type === 'pointerup') { const f = ev.target.closest?.('[data-slot]'); if (f && !this.sel) this.cycleSlot(gate.id, Number(f.dataset.slot)); else this.tapGate(gate.id) } return }
          const hot = bin.classList.contains('pg-bin-hot') && e.type === 'pointerup' && !gate.fixed
          bin.classList.remove('pg-bin-shown', 'pg-bin-hot')
          if (hot) return this.change(() => { this.gatesOn = this.gatesOn.filter(x => x.id !== gate.id); this.wires = this.wires.filter(w => w.from !== gate.id && w.to !== gate.id) })
          const c = this.clamp({ x: gate.x + d.x, y: gate.y + d.y }, gate.kind)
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
        const a = this.port(id, kind, i), start = { x: ev.clientX, y: ev.clientY }
        let line = null
        const move = e => {
          if (this.pinched) { line?.remove(); line = null; return }
          if (!line && Math.hypot(e.clientX - start.x, e.clientY - start.y) < 6) return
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
          const t = document.elementFromPoint(e.clientX, e.clientY)?.closest('.pg-cport')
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
      // the wires, with the coin each carries in the row shown
      this.wires.forEach((w, k) => {
        const a = this.port(w.from, 'out'), b = this.port(w.to, 'in', w.i), d = wirePath(a, b)
        const g = svg('g', { class: 'pg-cwire-g' + (this.selWire === k ? ' pg-cwire-sel' : '') })
        const hit = svg('path', { class: 'pg-cwire-hit', d }), path = svg('path', { class: 'pg-cwire' + (this.typeOut(w.from) === 'nat' ? ' pg-cwire-nat' : ''), d, 'data-from': w.from, 'data-to': w.to, 'data-k': k })
        g.append(hit, path)
        g.addEventListener('click', () => { this.selWire = this.selWire === k || w.fixed ? null : k; this.sel = null; this.selBlock = null; this.render() })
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
        this.makePort(c, id, kind, i)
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
        if (this.ctl[k]) g.append(svg('text', { class: 'pg-cname', x: a.x + 30, y: a.y + 5 }, this.random ? `${x} ← ${this.leanCoinOf(k)}` : `${x} ∈ ${this.setOf(k)}`))
        else g.append(svg('text', { class: 'pg-cname', x: a.x, y: a.y - (this.random && this.names.filter((_, j) => !this.ctl[j]).length < 3 ? 26 : 19), 'text-anchor': 'middle' }, this.random && this.names.filter((_, j) => !this.ctl[j]).length < 3 ? `${x} ← ${this.leanCoin(this.coins[k])}` : x))
        // (as in the table below: a circle of the same size with ?, and in the row shown its value, T or F)
        g.append(svg('circle', { class: 'pg-cinput-hit', cx: a.x, cy: a.y, r: 22 }))
        const r = this.random ? 12 : this.outBox().rh <= 20 ? 9 : 12, v = shown ? row[k] : x === 'true' ? true : x === 'false' ? false : null
        const chip = svg('g', { class: 'pg-gchip pg-cinput-chip ' + (v === null ? 'pg-cinput-empty' : 'pg-gchip-' + v) })
        chip.append(svg('circle', { cx: a.x, cy: a.y, r }))
        chip.append(svg('text', { class: r > 9 ? 'pg-gchip-big' : '', x: a.x, y: a.y + (r > 9 ? 4.5 : 3.5), 'text-anchor': 'middle' }, v === null ? '?' : v ? 'T' : 'F'))
        g.append(chip)
        g.append(svg('line', { class: 'pg-cinput-stem', x1: a.x, y1: a.y + r, x2: a.x, y2: a.y + 30 }))
        addPort(g, x, 'out')
        if (this.ctl[k]) addPort(g, x, 'in', 0)
        g.addEventListener('click', ev => { if (!ev.target.closest('.pg-cport')) this.tapOut(x) })
        s.append(g)
      })
      // the gates
      for (const gate of this.gatesOn) {
        const G = GATES[gate.kind], g = svg('g', { class: 'pg-cblock' + (this.selBlock === gate.id ? ' pg-cblock-sel' : '') + (gate.fixed ? ' pg-cblock-fixed' : ''), 'data-id': gate.id, 'data-kind': gate.kind })
        const H = gateH(gate.kind)
        g.append(svg('rect', { x: gate.x - GW / 2, y: gate.y - H / 2, width: GW, height: H, rx: 12 }))
        if (G.slots) g.append(bindInside(gate.maps, gate.x, gate.y, gate.kind, shown && gate.kind === 'bind' ? vals[this.wireTo(gate.id, 0)?.from] : null))
        else { const pic = gatePicture(gate.kind); pic.setAttribute('transform', `translate(${gate.x - 14},${gate.y - 2})`); g.append(pic) }
        G.ports?.forEach((t, i) => { const q = this.port(gate.id, 'in', i); g.append(svg('text', { class: 'pg-cportname', x: q.x, y: q.y + 21, 'text-anchor': 'middle' }, t)) })
        for (let i = 0; i < G.n; i++) addPort(g, gate.id, 'in', i)
        addPort(g, gate.id, 'out')
        // the coin at its output, in the row shown
        const v = vals[gate.id]
        if (v !== null && v !== undefined) { const c = coin(v, 13); pose(c, gate.x + GW / 2 - (G.slots ? 18 : 24), G.slots ? gate.y + H / 2 - 16 : gate.y, 1, v); c.classList.add('pg-cval'); g.append(c) }
        if (this.selBlock === gate.id) {
          const x = svg('g', { class: 'pg-cx' })
          x.append(svg('circle', { cx: gate.x + GW / 2 + 4, cy: gate.y - H / 2 - 4, r: 13 }), svg('text', { x: gate.x + GW / 2 + 4, y: gate.y - H / 2 + 1, 'text-anchor': 'middle' }, '✕'))
          x.addEventListener('pointerdown', ev => ev.stopPropagation())
          x.addEventListener('click', ev => { ev.stopPropagation(); this.change(() => { this.gatesOn = this.gatesOn.filter(y => y.id !== gate.id); this.wires = this.wires.filter(w => w.from !== gate.id && w.to !== gate.id) }) })
          g.append(x)
        }
        this.makeGateDraggable(g, gate)
        s.append(g)
      }
      // the output
      const o = this.outAt, og = svg('g', { class: 'pg-coutput' })
      if (this.random) {
        const b = this.outBox(), x0 = b.x - b.w / 2, t = this.target, d = this.dist(), { cw, rh } = b
        og.append(svg('rect', { class: 'pg-cbox', x: x0, y: b.top, width: b.w, height: b.h, rx: 14 }))
        const cx = k => x0 + 84 + cw / 2 + k * cw, y = i => b.top + 12 + b.hist + rh / 2 + i * rh + 4
        const text = (x, yy, s, cls, anchor = 'middle') => og.append(svg('text', { class: cls, x, y: yy, 'text-anchor': anchor }, s))
        // the histogram
        const base = b.top + 8 + b.hist, hh = b.hist - 6, bw = Math.min(26, cw - 14)
        og.append(svg('line', { class: 'pg-chist-axis', x1: x0 + 80, y1: base, x2: x0 + b.w - 8, y2: base }))
        const val = m => { try { const v = m?.value(P); return Number.isFinite(v) ? Math.max(0, Math.min(1, v)) : null } catch { return null } }
        b.keys.forEach((k, j) => {
          const tv = val(new Poly((t.mass.get(k) ?? ZERO).c)), dmk = d && d.space === t.space ? (d.mass.get(k) ?? ZERO) : null, dv = dmk ? val(new Poly(dmk.c)) : null
          if (dv !== null) og.append(svg('rect', { class: 'pg-chist-out' + (k === 'true' || k === 'false' ? ' pg-chist-' + k : ''), x: cx(j) - bw / 2, y: base - dv * hh, width: bw, height: dv * hh }))
          if (tv !== null) og.append(svg('rect', { class: 'pg-chist-target', x: cx(j) - bw / 2, y: base - tv * hh, width: bw, height: tv * hh }))
        })
        text(x0 + 10, y(0), tr('value'), 'pg-tlabel', 'start')
        text(x0 + 10, y(1), tr('Target'), 'pg-tlabel pg-tlabel-target', 'start')
        text(x0 + 10, y(2), tr('Output'), 'pg-tlabel', 'start')
        og.append(svg('line', { class: 'pg-gsep', x1: x0 + 8, y1: b.top + 12 + b.hist + rh + 2, x2: x0 + b.w - 8, y2: b.top + 12 + b.hist + rh + 2 }))
        // (long masses in narrow columns: a smaller font)
        const longest = Math.max(...b.keys.map(k => String(t.mass.get(k) ?? ZERO).length))
        const fs = Math.max(7, Math.min(12, Math.floor((cw - 4) / (longest * 0.62))))
        const text0 = text
        const textM = (x, yy, s, cls) => { text0(x, yy, s, cls); og.lastChild.style.fontSize = fs + 'px' }
        b.keys.forEach((k, j) => {
          const tm = t.mass.get(k) ?? ZERO
          text(cx(j), y(0), String(k), 'pg-tmass')
          textM(cx(j), y(1), String(tm), 'pg-tmass pg-tmass-target')
          const dm = d && d.space === t.space ? (d.mass.get(k) ?? ZERO) : null
          textM(cx(j), y(2), dm ? String(new Poly(dm.c)) : '·', 'pg-tmass ' + (dm ? (dm.eq(tm) ? 'pg-tmass-ok' : 'pg-tmass-bad') : ''))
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
        // (a row not in the target: a dash; a row that falls away by the wires: faded, no output)
        const dash = (x, y, cls = '') => og.append(svg('text', { class: 'pg-gdash ' + cls, x, y: y + 5, 'text-anchor': 'middle' }, '–'))
        const there = this.rows.map(r => this.present(r))
        this.names.forEach((nm, i) => { label(yIn(i), nm); this.rows.forEach((r, k) => chip(cx(k), yIn(i), r[i], there[k] === false ? 'pg-gchip-gone' : '')) })
        og.append(svg('line', { class: 'pg-gsep', x1: x0 + 8, y1: ySep, x2: x0 + b.w - 8, y2: ySep }))
        label(yT, tr('Target'), 'pg-tlabel-target')
        this.rows.forEach((r, k) => { const w = this.want(k); if (w === null) dash(cx(k), yT, 'pg-gdash-target'); else chip(cx(k), yT, w) })
        label(yO, tr('Output'))
        this.rows.forEach((r, k) => {
          const ok = outs[k] === null || there[k] === null ? '' : this.rowOk(k, outs) ? 'pg-gchip-ok' : 'pg-gchip-bad'
          if (there[k] === false) dash(cx(k), yO, ok); else chip(cx(k), yO, outs[k], ok)
        })
        // (tap a column: its values on the board; again: hidden)
        this.rows.forEach((r, k) => {
          const hit = svg('rect', { class: 'pg-ccol-hit', x: cx(k) - cw / 2, y: b.top + 6, width: cw, height: b.h - 12 })
          // (while the output has no wire, a tap on the box chooses its input, for a wire to it, in either order)
          hit.addEventListener('click', ev => { if (this.sel || !this.wireTo('out', 0)) return; ev.stopPropagation(); this.row = this.row === k ? null : k; this.render() })
          og.append(hit)
        })
      }
      addPort(og, 'out', 'in', 0)
      og.addEventListener('click', ev => { if (!ev.target.closest('.pg-cport')) this.tapIn('out', 0) })
      s.append(og)

      // the truth table (and with coins: the mass of each row, and the distribution)
      const outs = this.outputs()
      const table = el('table', 'pg-truth')
      const head = el('tr')
      for (const x of this.names) head.append(el('th', '', x))
      if (this.random) head.append(el('th', '', tr('P(row)')))
      if (this.random && this.thrown) head.append(el('th', '', tr('thrown')))
      if (!this.random) head.append(el('th', 'pg-truth-target', tr('Target')))
      head.append(el('th', '', tr('Output')))
      table.append(head)
      const chip = v => el('span', 'pg-tf pg-tf-' + (v === null ? 'none' : typeof v === 'number' ? 'num' : v), v === null ? '·' : typeof v === 'number' ? String(v) : v ? 'T' : 'F')
      this.rows.forEach((r, k) => {
        const want = this.want(k), got = outs[k]
        const tr_ = el('tr', (k === this.row ? 'pg-truth-sel ' : '') + (this.random ? (got ? 'pg-truth-true' : '') : got === null ? '' : got === want ? 'pg-truth-ok' : 'pg-truth-bad'))
        for (const v of r) { const td = el('td'); td.append(chip(v)); tr_.append(td) }
        if (this.random) tr_.append(el('td', 'pg-truth-p', String(this.mass(r) ?? '?')))
        if (this.random && this.thrown) tr_.append(el('td', 'pg-truth-count', `${this.counts[k]}×`))
        if (!this.random) { const td = el('td', 'pg-truth-target'); td.append(chip(want)); tr_.append(td) }
        const td = el('td'); td.append(chip(got)); tr_.append(td)
        tr_.addEventListener('click', () => { this.row = this.row === k ? null : k; this.render() })
        table.append(tr_)
      })
      // (the side: the table, and the target; one above the other beside the board, side by side below it)
      // (below the board, closed at first: the board, with the target at its bottom, is what counts —
      // the user)
      const side = el('details', 'pg-cside'), sideA = el('div', 'pg-cside-a'), sideB = el('div', 'pg-cside-b')
      side.open = !!this.sideOpen
      side.addEventListener('toggle', () => { this.sideOpen = side.open; this.fit() })
      const sideBody = el('div', 'pg-cside-body'); sideBody.append(sideA, sideB)
      side.append(el('summary', '', tr('Rows and masses')), sideBody)
      // (the values on the board: tap a row of the table, or a column of the output box)
      if (this.random) sideA.append(table, el('div', 'pg-truth-note', tr('Tap a row to see its trials on the board.')))
      if (this.random) {
        const d = this.dist()
        if (d) {
          // the mass at true: the masses of the rows where the output is true, added up
          // (for each point of the output: the masses of its rows, added up)
          for (const k of axis(d.space, [...d.mass.keys()]).filter(k => d.space === 'bool' ? k === 'true' : true)) {
            const terms = this.rows.filter((r, j) => String(outs[j]) === k).map(r => String(this.mass(r)))
            sideB.append(el('div', 'pg-truth-sum', `P(${tr('Output')} = ${k}) = ${terms.length ? terms.join(' + ') : '0'}${terms.length > 1 ? ' = ' + new Poly((d.mass.get(k) ?? ZERO).c) : ''}`))
          }
          sideB.append(targetChart([{ dist: d }], tr('Output'), 'pg-out-svg'))
        }
        sideB.append(targetChart([{ dist: this.target }]), el('div', 'pg-truth-note', tr('The mass of each output: the sum of P over its rows.')))
        const slider = el('label', 'pg-slider'), input = el('input')
        input.type = 'range'; input.min = '0.05'; input.max = '0.95'; input.step = '0.05'; input.value = String(P)
        input.addEventListener('input', () => { P = Number(input.value); this.counts = this.rows.map(() => 0); this.thrown = 0; try { localStorage.setItem('pg:p', input.value) } catch {}; this.render() })
        slider.append(`${tr('the picture for p =')} ${P.toFixed(2)} `, input)
        sideB.append(slider)
      }
      const rowEl = el('div', 'pg-row pg-crow')
      const zoomed = this.zoomBox(s)
      // (on the stage: no table of rows and masses, the user; the slider for p is in the tool bar)
      if (this.random) rowEl.append(zoomed, ...(STAGE ? [] : [side]))
      else { const col = el('div', 'pg-cboard-col'); col.append(zoomed); rowEl.append(col) }
      this.fitting = { s: zoomed, box: this.random ? zoomed : rowEl.firstChild, bar: null }

      const moves = el('div', 'pg-moves')
      for (const kind of this.paletteKinds) {
        const b = el('button', 'pg-move pg-gate-item')
        b.append(gateIcon(kind)); b.title = kind.startsWith('dist:') ? distName(kind.slice(5)) : tr(kind.startsWith('map:') ? MAPS[kind.slice(4)].label : GATES[kind].label)
        b.type = 'button'; b.dataset.move = kind
        this.makePaletteDraggable(b, kind)
        moves.append(b)
      }
      const tools = el('div', 'pg-tools')
      const undo = el('button', 'pg-tool', '↶ ' + tr('Undo')), reset = el('button', 'pg-tool', '⟲ ' + tr('Start over'))
      undo.type = reset.type = 'button'
      undo.disabled = !this.canUndo; reset.disabled = !this.gatesOn.length && !this.wires.length
      undo.addEventListener('click', () => this.undo()); reset.addEventListener('click', () => this.reset())
      tools.append(undo, reset)
      this.info = el('div', 'pg-info', '')
      const ln = el('div', 'pg-lean-state')
      ln.append(el('span', 'pg-lean-label', tr('Lean:') + ' '), el('code', '', this.leanState()))
      // (with coins: what the target is, a distribution; without: the hint at the game piece says it)
      const task = el('div', 'pg-task')
      if (this.random) task.append(el('b', '', tr('Task: build a circuit whose output has the distribution of the target.')))
      this.picture = rowEl
      const parts = [...(this.random ? [task] : []), rowEl, this.info, ln, el('div', 'pg-moves-head', tr('Gates')), moves, tools]
      // the proof is about the circuit built (without coins)
      if (done && !this.random && this.proof && !this.shape) this.proof.setStatement(this.statement())
      // (on the stage the status line, the green frame and Next say it: nothing new below the board, so
      // that nothing moves when the level is solved)
      if (done && !STAGE) {
        const box = el('div', 'pg-solved')
        box.append(el('div', 'pg-solved-head', 'goals accomplished 🎉'))
        {
          box.append(el('div', 'pg-solved-lean-head', tr(this.random ? 'In Lean, for every p:' : 'In Lean:')))
          box.append(el('pre', 'pg-lean', this.random ? `${this.leanState()}\n  -- ${tr('Ber: true with probability')} ${new Poly(this.target.mass.get('true')?.c ?? [])}` : `${this.proof?.lemma ? theoremHead(this.proof.lemma) : 'example'} ${this.shape ? this.root.dataset.proof.replace(/⟦[^⟧]*⟧/g, '▢') : this.statement()}`))
        }
        const next = el('button', 'pg-next', tr('Next ›'))
        next.type = 'button'
        next.addEventListener('click', () => this.onNext?.())
        box.append(next)
        parts.push(box)
      }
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
      const w = Math.max(180, Math.min(this.CW, Math.floor(avail * this.CW / this.CH)))
      f.box.style.maxWidth = `${w}px`
      // On a phone the frame goes from edge to edge of the screen, but the board in it is at first only
      // as large as its top and its bottom both show (the user: else one does not know what to do);
      // zoomed in, it fills the frame's whole width.
      const wrap = f.s.querySelector('.pg-czoom')
      if (PHONE() && wrap) {
        const W = f.s.clientWidth || this.CW
        const sum = f.s.parentElement?.querySelector(':scope > .pg-cside > summary')?.offsetHeight ?? 0
        const h = Math.max(120, Math.min(avail - (sum ? sum + 34 : 0), W * this.CH / this.CW))
        wrap.style.aspectRatio = 'auto'; wrap.style.height = `${Math.floor(h)}px`
        wrap.style.setProperty('--pg-boardw', `${Math.min(W, Math.floor(h * this.CW / this.CH))}px`)
        f.s.style.setProperty('--pg-fitw', '100%')
      } else {
        if (wrap) { wrap.style.aspectRatio = `${this.CW} / ${this.CH}`; wrap.style.height = ''; wrap.style.removeProperty('--pg-boardw') }
        f.s.style.setProperty('--pg-fitw', `${w}px`)
        // (the expandable below the board: its first line stays on the screen, below the target)
        const side = f.s.parentElement?.querySelector(':scope > .pg-cside')
        if (side) {
          const sum = side.querySelector('summary')?.offsetHeight ?? 0
          const w2 = Math.max(180, Math.min(this.CW, Math.floor((avail - sum - 24) * this.CW / this.CH)))
          f.box.style.maxWidth = `${w2}px`; f.s.style.setProperty('--pg-fitw', `${w2}px`)
        }
      }
    }
  }
  // a wire, from an output (above) to an input (below)
  const wirePath = (a, b) => {
    const dy = Math.max(30, Math.abs(b.y - a.y) / 2)
    // (into an input at the left side of a gate: from the left)
    if (b.side === 'left') { const dx = Math.max(40, Math.abs(b.x - a.x) / 2); return `M${a.x},${a.y} C${a.x},${a.y + dy} ${b.x - dx},${b.y} ${b.x},${b.y}` }
    if (b.side === 'right') { const dx = Math.max(40, Math.abs(b.x - a.x) / 2); return `M${a.x},${a.y} C${a.x},${a.y + dy} ${b.x + dx},${b.y} ${b.x},${b.y}` }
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
  const NORM_WORLDS = new Set(['ProbGame.Worlds.06-MultiStage'])
  // (the worlds where simp asks which statements it uses besides its own rules: a tap on simp opens a list
  // of the theorems at hand and the facts of the goal, the player ticks those it needs; simp then also
  // proves the conditions of a rule from them, 0 ≤ ↑p, ↑p ≠ ∞, …, which is why ≠ is opened by itself)
  const SIMP_PICK = new Set([])
  const SIMP_PICK_ALWAYS = ['ne_eq', 'not_false_eq_true']
  const SIMP_ITEMS = ['Ber_true', 'Ber_false', 'dirac_true', 'dirac_false', 'add_symm_eq_one', 'tsub_self', 'Bool.not_true', 'Bool.not_false', 'Bool.not_not', 'Bool.and_self',
    'Bool.true_beq', 'Bool.false_beq', 'beq_true', 'beq_false', 'beq_self_eq_true', 'Bool.cond_true', 'Bool.cond_false', 'Bool.cond_self', 'bind_dirac', 'dirac_bind', 'Bool.and_not_self',
    'Bool.or_not_self', 'ENNReal.one_ne_top', 'Bool.toNat_true', 'Bool.toNat_false', 'pow_zero', 'Nat.choose_self', 'Nat.choose_zero_right', 'Nat.cast_add',
    'Nat.cast_one', 'Nat.add_sub_cancel', 'ENNReal.tsum_geometric', 'Ber_bind_apply', 'dirac_self', 'dirac_zero_succ', 'shift_succ', 'shift_zero',
    'zero_add', 'add_zero', 'mul_one', 'one_mul', 'mul_zero', 'zero_mul', 'Bool.true_and', 'Bool.false_and', 'Bool.true_or', 'Bool.false_or',
    'tsub_zero', 'mass_zero', 'Set.mem_ofPred_eq', 'Bool.false_eq_true', 'Bool.true_eq_false', 'ne_eq', 'not_false_eq_true', 'reduceIte']
  const SIMP_ALWAYS = ['Function.comp_apply', 'id_eq', 'Nat.bodd_succ']
  const SIMP = new Set([...SIMP_ITEMS, ...SIMP_ALWAYS])
  // the head of a level's lemma: `@[simp] theorem` for a lemma that later goes into the game's simp
  // the tactic a part of a line starts with: one of the inventory's (`simp only` and `norm_num` are
  // named only to be refused: they are not in it)
  let TACTIC_RE = null
  const TACTIC_HEAD = () => TACTIC_RE ??= new RegExp(`^(${['simp only', 'norm_num', ...INVENTORY.filter(i => i.kind === 'tactic' && i.name !== '<;>').map(i => i.name)]
    .sort((x, y) => y.length - x.length).map(n => n.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')).join('|')})(?=\\s|\\[|$)`)
  // (the switch ↑ of the tool bar: Lean writes the type at every arrow, (↑p : ℝ≥0∞) or (↑p : ℝ); the
  // statement goes to Lean with the option, and the goals come back with it)
  // (off since 2026-12-01: [0, 1] has one cast only, ↑p : ℝ≥0∞, and the user found it not needed)
  const typesHere = () => false
  const typesOn = () => { if (!typesHere()) return false; try { return localStorage.getItem('pg:types') === '1' } catch { return false } }
  const leanStatement = s => `${typesOn() ? 'set_option pp.coercions.types true in\n' : ''}example ${s}`
  // (with the option, a variable p : I reads p : (↑I : Type); back to ↑I)
  // (and a mass as the statements write it: `Ber p {true}`, `f true {x}`, not Lean's `(Ber p) {true}`; the
  // brackets stay around a move or a block, `(P.map f) {true}`)
  const cleanGoal = g => g.replace(/\(↑(\w+) : Type\)/g, '↑$1')
    .replace(/\((Ber (?:\w+|\([^()]*\))|[a-z]\w* (?:true|false|\w+)|binom \w+ (?:\w+|\([^()]*\))|dirac (?:\w+|\([^()]*\)))\) \{/g, '$1 {')
  // (the pictures of the worlds' intros: beside the text on a large screen, above it on a phone)
  const ARROW = '<defs><marker id="pg-ah" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" fill="#8a5a16"/></marker></defs>'
  const WORLD_ART = {
    'ENNReal': `<svg viewBox="0 0 360 260" role="img" aria-label="[0, ∞]">${ARROW}
      <line x1="30" y1="120" x2="262" y2="120" stroke="#5c3d0e" stroke-width="3"/>
      <line x1="270" y1="120" x2="300" y2="120" stroke="#5c3d0e" stroke-width="3" stroke-dasharray="3 6"/>
      ${[0, 1, 2, 3].map(k => `<line x1="${40 + 70 * k}" y1="112" x2="${40 + 70 * k}" y2="128" stroke="#5c3d0e" stroke-width="2"/><text x="${40 + 70 * k}" y="150" text-anchor="middle" class="pg-art-num">${k}</text>`).join('')}
      <circle cx="330" cy="120" r="9" fill="#b0782a"/><text x="330" y="100" text-anchor="middle" class="pg-art-num">∞</text>
      <path d="M110,100 C95,60 55,60 42,100" fill="none" stroke="#c0392b" stroke-width="2.5" marker-end="url(#pg-ah)"/>
      <line x1="30" y1="96" x2="30" y2="134" stroke="#c0392b" stroke-width="4"/>
      <text x="76" y="50" text-anchor="middle" class="pg-art-label">1 − 2 = 0</text>
      <path d="M180,160 C220,225 300,225 328,136" fill="none" stroke="#8a5a16" stroke-width="2.5" marker-end="url(#pg-ah)"/>
      <text x="252" y="232" text-anchor="middle" class="pg-art-label">∞ + a = ∞</text>
    </svg>`,
    'Real-Numbers': `<svg viewBox="0 0 360 260" role="img" aria-label="ℝ → ℝ≥0∞">${ARROW}
      <text x="12" y="64" class="pg-art-label">ℝ</text>
      <line x1="40" y1="60" x2="345" y2="60" stroke="#5c3d0e" stroke-width="3"/>
      ${[-2, -1, 0, 1, 2].map(k => `<line x1="${170 + 60 * k}" y1="53" x2="${170 + 60 * k}" y2="67" stroke="#5c3d0e" stroke-width="2"/><text x="${170 + 60 * k}" y="40" text-anchor="middle" class="pg-art-num">${k < 0 ? '−' + -k : k}</text>`).join('')}
      <text x="4" y="204" class="pg-art-label">ℝ≥0∞</text>
      <line x1="170" y1="200" x2="320" y2="200" stroke="#5c3d0e" stroke-width="3"/>
      <circle cx="340" cy="200" r="7" fill="#b0782a"/>
      ${[0, 1, 2].map(k => `<line x1="${170 + 60 * k}" y1="193" x2="${170 + 60 * k}" y2="207" stroke="#5c3d0e" stroke-width="2"/><text x="${170 + 60 * k}" y="230" text-anchor="middle" class="pg-art-num">${k}</text>`).join('')}
      <text x="340" y="230" text-anchor="middle" class="pg-art-num">∞</text>
      ${[[-2, 0], [-1, 0], [0, 0], [1, 1], [2, 2]].map(([a, b]) => `<line x1="${170 + 60 * a}" y1="72" x2="${170 + 60 * b}" y2="186" stroke="${a < 0 ? '#c0392b' : '#2e6fb8'}" stroke-width="2" marker-end="url(#pg-ah)"/>`).join('')}
      <text x="14" y="150" class="pg-art-label">ofReal</text>
    </svg>`,
    'Unit-Interval': `<svg viewBox="0 0 360 260" role="img" aria-label="p and σ p in [0, 1]">${ARROW}
      <line x1="40" y1="130" x2="320" y2="130" stroke="#5c3d0e" stroke-width="4"/>
      <line x1="40" y1="118" x2="40" y2="142" stroke="#5c3d0e" stroke-width="3"/><line x1="320" y1="118" x2="320" y2="142" stroke="#5c3d0e" stroke-width="3"/>
      <text x="40" y="166" text-anchor="middle" class="pg-art-num">0</text><text x="320" y="166" text-anchor="middle" class="pg-art-num">1</text>
      <line x1="180" y1="70" x2="180" y2="190" stroke="#8f7a55" stroke-width="1.5" stroke-dasharray="4 5"/>
      <circle cx="124" cy="130" r="8" fill="#2e6fb8"/><text x="124" y="166" text-anchor="middle" class="pg-art-label">p</text>
      <circle cx="236" cy="130" r="8" fill="#b0782a"/><text x="236" y="166" text-anchor="middle" class="pg-art-label">σ p</text>
      <path d="M130,112 C150,70 210,70 230,112" fill="none" stroke="#8a5a16" stroke-width="2.5" marker-end="url(#pg-ah)"/>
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
    'Circuits': { img: 'boole.jpg', name: 'George Boole', life: '1815–1864',
      en: { at: 'Born in Lincoln, from 1849 professor in Cork, died near Cork.', world: 'The type Bool bears his name: he computed with true and false as with 1 and 0, the algebra of the circuits here.' },
      de: { at: 'Geboren in Lincoln, ab 1849 Professor in Cork, gestorben bei Cork.', world: 'Der Typ Bool trägt seinen Namen: Er rechnete mit wahr und falsch wie mit 1 und 0, die Algebra der Schaltungen hier.' },
      by: 'photo c. 1864', lic: PD, src: C + 'George_Boole_color.jpg' },
    'Real-Numbers': { img: 'dedekind.jpg', sig: 'dedekind-signature.png', sigSrc: C + 'Signature_of_Richard_Dedekind.png', name: 'Richard Dedekind', life: '1831–1916',
      en: { at: 'Born and died in Braunschweig; doctorate under Gauss in Göttingen, professor in Zürich, then in Braunschweig.', world: 'In 1872 he built the real numbers from the rationals, by cuts: ℝ without gaps, the numbers of this world.' },
      de: { at: 'Geboren und gestorben in Braunschweig; Promotion bei Gauß in Göttingen, Professor in Zürich, dann in Braunschweig.', world: '1872 baute er die reellen Zahlen aus den rationalen, mit Schnitten: ℝ ohne Lücken, die Zahlen dieser Welt.' },
      by: 'photo c. 1900', lic: PD, src: C + 'Richard_Dedekind_1900s.jpg' },
    'Discrete': { img: 'kolmogorov.jpg', name: 'Andrey Kolmogorov', life: '1903–1987',
      en: { at: 'Born in Tambov, professor in Moscow, died in Moscow.', world: 'His axioms of 1933: a distribution is a measure with total mass 1. A Measure with [IsProbabilityMeasure P] is exactly that.' },
      de: { at: 'Geboren in Tambow, Professor in Moskau, gestorben in Moskau.', world: 'Seine Axiome von 1933: Eine Verteilung ist ein Maß mit Gesamtmasse 1. Ein Measure mit [IsProbabilityMeasure P] ist genau das.' },
      by: 'Konrad Jacobs, Oberwolfach', lic: { en: 'CC BY-SA 2.0 de', de: 'CC BY-SA 2.0 de' }, src: C + 'Andrej_Nikolajewitsch_Kolmogorov.jpg' },
    'Bernoulli': { img: 'bernoulli.jpg', name: 'Jakob Bernoulli', life: '1655–1705',
      en: { at: 'Born and died in Basel, professor of mathematics in Basel; travels to France, the Netherlands and England.', world: 'Ber p is a Bernoulli trial: true with probability p. In his Ars Conjectandi (1713) he proved that the share of true comes close to p.' },
      de: { at: 'Geboren und gestorben in Basel, Professor der Mathematik in Basel; Reisen nach Frankreich, in die Niederlande und nach England.', world: 'Ber p ist ein Bernoulli-Versuch: true mit Wahrscheinlichkeit p. In seiner Ars Conjectandi (1713) bewies er, dass der Anteil der true nahe an p kommt.' },
      by: 'Niklaus Bernoulli, 1687', lic: PD, src: C + 'Jakob_Bernoulli.jpg' },
    'Multi-Stage-Experiments': { img: 'de-moivre.jpg', name: 'Abraham de Moivre', life: '1667–1754',
      en: { at: 'Born in Vitry-le-François in Champagne; as a Huguenot he fled to London in 1688, where he died.', world: 'In The Doctrine of Chances (1718) he multiplied along the stages: the chance of the second event given the first. That is the do-block of this world.' },
      de: { at: 'Geboren in Vitry-le-François in der Champagne; als Hugenotte floh er 1688 nach London, wo er starb.', world: 'In The Doctrine of Chances (1718) multiplizierte er entlang der Stufen: die Chance des zweiten Ereignisses, wenn das erste eingetreten ist. Das ist der do-Block dieser Welt.' },
      by: 'Joseph Highmore, 1736', lic: PD, src: C + 'Abraham_de_Moivre_by_Joseph_Highmore.jpg' },
    'Conditioning': { img: 'bayes.gif', sig: 'bayes-signature.png', sigSrc: C + 'Bayes_sig.svg', name: 'Thomas Bayes', life: '1701–1761',
      en: { at: 'Probably born in London, studied in Edinburgh, minister in Tunbridge Wells, died there.', world: 'His essay, printed in 1763 after his death, reverses a two-stage tree: from P(B | A) to P(A | B). The only known portrait; whether it shows him is uncertain.' },
      de: { at: 'Vermutlich in London geboren, Studium in Edinburgh, Pfarrer in Tunbridge Wells, dort gestorben.', world: 'Sein Aufsatz, 1763 nach seinem Tod gedruckt, dreht einen zweistufigen Baum um: von P(B | A) zu P(A | B). Das einzige bekannte Bild; ob es ihn zeigt, ist unsicher.' },
      by: 'unknown', lic: PD, src: C + 'Thomas_Bayes.gif' },
    'Binomial': { img: 'pascal.jpg', sig: 'pascal-signature.png', sigSrc: C + 'Blaise_Pascal_signature.svg', name: 'Blaise Pascal', life: '1623–1662',
      en: { at: 'Born in Clermont in Auvergne, lived in Rouen and Paris, died in Paris.', world: 'His Traité du triangle arithmétique (1654) is the triangle of this world, and with Fermat he founded the calculus of chances in the same year.' },
      de: { at: 'Geboren in Clermont in der Auvergne, lebte in Rouen und Paris, gestorben in Paris.', world: 'Sein Traité du triangle arithmétique (1654) ist das Dreieck dieser Welt, und mit Fermat begründete er im selben Jahr die Wahrscheinlichkeitsrechnung.' },
      by: 'after François Quesnel', lic: PD, src: C + 'Blaise_Pascal_Versailles.JPG' },
    'Thinning': { img: 'poisson.jpg', sig: 'poisson-signature.png', sigSrc: C + 'Signature_Siméon_Denis_Poisson.svg', name: 'Siméon Denis Poisson', life: '1781–1840',
      en: { at: 'Born in Pithiviers, student and professor at the École polytechnique in Paris, died in Sceaux near Paris.', world: 'The distribution of rare events bears his name, the limit of binomials with small p. It too stays what it is when thinned, like the Bernoulli, the geometric and the binomial distribution here.' },
      de: { at: 'Geboren in Pithiviers, Student und Professor an der École polytechnique in Paris, gestorben in Sceaux bei Paris.', world: 'Die Verteilung seltener Ereignisse trägt seinen Namen, die Grenze von Binomialverteilungen mit kleinem p. Auch sie bleibt beim Ausdünnen, was sie ist, wie hier Bernoulli-, geometrische und Binomialverteilung.' },
      by: 'F.-S. Delpech after N. E. Maurin', lic: PD, src: C + 'Simeon_Poisson_(cropped).jpg' },
    'Uniform': { img: 'laplace.jpg', sig: 'laplace-signature.png', sigSrc: C + 'Pierre-Simon_Laplace_signature.svg', name: 'Pierre-Simon Laplace', life: '1749–1827',
      en: { at: 'Born in Beaumont-en-Auge in Normandy, studied in Caen, worked in Paris, died there.', world: 'Favourable over possible cases, when all are equally likely: his classical probability. A die with equal chances is a Laplace experiment, unif n here.' },
      de: { at: 'Geboren in Beaumont-en-Auge in der Normandie, Studium in Caen, wirkte in Paris, dort gestorben.', world: 'Günstige durch mögliche Fälle, wenn alle gleich wahrscheinlich sind: seine klassische Wahrscheinlichkeit. Ein Würfel mit gleichen Chancen ist ein Laplace-Experiment, hier unif n.' },
      by: 'Jean-Baptiste Guérin, 1838', lic: PD, src: C + 'Pierre-Simon,_marquis_de_Laplace_(1745-1827)_-_Guérin.jpg' },
  }
  const worldSlug = () => location.pathname.split('/').filter(Boolean).pop() ?? ''
  const imgBase = () => location.pathname.replace(/index\.html$/, '').replace(/[^/]+\/$/, '') + 'img/'
  const portraitNode = p => {
    const t = p[LANG] ?? p.en, f = el('figure', 'pg-portrait'), img = el('img'), cap = el('figcaption'), cred = el('div', 'pg-portrait-credit')
    img.src = imgBase() + p.img; img.alt = p.name; img.loading = 'lazy'
    const link = (href, text) => { const a = el('a', null, text); a.href = href; a.target = '_blank'; a.rel = 'noopener'; return a }
    cap.append(el('div', 'pg-portrait-name', `${p.name} (${p.life})`), el('div', 'pg-portrait-at', t.at), el('div', 'pg-portrait-text', t.world))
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
  const theoremHead = lemma => lemma.includes(',') ? 'example' : `${SIMP.has(lemma) ? '@[simp] ' : ''}theorem ${lemma}`
  // the rules of the game's simp with the inventory `inv`, without those new in the level (`newHere`)
  const simpRulesOf = (inv, newHere) => [...SIMP_ALWAYS, ...SIMP_ITEMS.filter(n => inv.has(n))].filter(n => !newHere.has(n))
  // a line as Lean gets it: the game's simp as simp only with its rules
  // (and the game's push_cast closes a goal that became x = x, as simp does; Mathlib's leaves it open)
  // (and the game's constructor as apply And.intro: Lean's constructor also closes a = a, by Eq.refl, as rfl
  // would, even in a level without rfl; the game's splits A ∧ B, and nothing else)
  const simpToLean = (line, rules) => line.split('<;>').map(p => p.replace(/^(\s*)simp(?:\s*\[(.*)\])?\s*$/, (_, sp, args) => `${sp}simp only [${[...rules, ...(args ? [args] : [])].join(', ')}] `).replace(/^(\s*)constructor\s*$/, '$1apply And.intro ').replace(/^(\s*)push_cast\s*$/, '$1push_cast [eq_self_iff_true] ')).join('<;>')
  let HOVER = null
  function hoverShow(chip, sig, text) {
    hoverHide()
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
    "prob_bool": "theorem prob_bool (P : Measure Bool) : IsProbabilityMeasure P ↔ P {true} + P {false} = 1",
    "prob_dirac": "theorem prob_dirac (b : Bool) : IsProbabilityMeasure (dirac b)",
    "prob_map": "theorem prob_map (f : Bool → Bool) (P : Measure Bool) [IsProbabilityMeasure P] : IsProbabilityMeasure (P.map f)",
    "prob_Ber": "theorem prob_Ber (p : I) : IsProbabilityMeasure (Ber p)",
    "prob_bind": "theorem prob_bind (P : Measure Bool) (f : Bool → Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure (f true)] [IsProbabilityMeasure (f false)] : IsProbabilityMeasure (do_rand let x ← P; f x)",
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
    "bind_apply": "theorem bind_apply {α β : Type} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β] (P : Measure α) (f : α → Measure β) (b : β) : (do_rand let a ← P; f a) {b} = ∑ a, P {a} * (f a) {b}",
    "bind_true": "theorem bind_true (P : Measure Bool) (f : Bool → Measure Bool) : (do_rand let x ← P; f x) {true} = P {true} * (f true) {true} + P {false} * (f false) {true}",
    "mul_one": "theorem mul_one {M : Type u_2} [MulOneClass M] (a : M) : a * 1 = a",
    "mul_zero": "theorem mul_zero {M₀ : Type u} [self : MulZeroClass M₀] (a : M₀) : a * 0 = 0",
    "add_comm": "theorem add_comm {G : Type u_1} [AddCommMagma G] (a b : G) : a + b = b + a",
    "mass_not": "theorem mass_not (P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : P {b} = 1 - P {!b}",
    "bool_ext": "theorem bool_ext (P Q : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : P {true} = Q {true}) : P = Q",
    "Ber_apply_true": "theorem Ber_apply_true (p : I) : (Ber p) {true} = ENNReal.ofReal (↑p : ℝ)",
    "Ber_apply_false": "theorem Ber_apply_false (p : I) : (Ber p) {false} = ENNReal.ofReal (↑(σ p) : ℝ)",
    "Ber_true": "theorem Ber_true (p : I) : (Ber p) {true} = (↑p : ℝ≥0∞)",
    "Ber_false": "theorem Ber_false (p : I) : (Ber p) {false} = (↑(σ p) : ℝ≥0∞)",
    "map_true": "theorem map_true (f : Bool → Bool) (P : Measure Bool) : (P.map f) {true} = (bif f true then P {true} else 0) + bif f false then P {false} else 0",
    "map_not_true": "theorem map_not_true (P : Measure Bool) : (P.map not) {true} = P {false}",
    "map_apply": "theorem map_apply (f : Bool → Bool) (P : Measure Bool) (b : Bool) : (P.map f) {b} = ∑ a with f a = b, P {a}",
    "sum_with": "theorem sum_with {α : Type} [Fintype α] (f : α → Bool) (b : Bool) g : ∑ a with f a = b, g a = ∑ a, bif f a == b then g a else 0",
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
    "Ber_not": "theorem Ber_not (p : I) : (Ber p).map not = Ber (σ p)",
    "Ber_total": "theorem Ber_total (p : I) : (Ber p) {true} + (Ber p) {false} = 1",
    "dirac_apply": "theorem dirac_apply {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α] (a b : α) : (dirac a) {b} = bif a == b then 1 else 0",
    "ne_top_of_le_one": "theorem ne_top_of_le_one (a : ℝ≥0∞) (h : a ≤ 1) : a ≠ ∞",
    "add_symm_eq_one": "theorem add_symm_eq_one (p : I) : (↑p : ℝ≥0∞) + (↑(σ p) : ℝ≥0∞) = 1",
    "eq_Ber": "theorem eq_Ber (P : Measure Bool) [IsProbabilityMeasure P] (p : I) (h : P {true} = (↑p : ℝ≥0∞)) : P = Ber p",
    "mass_one": "theorem mass_one : (↑1 : ℝ≥0∞) = 1",
    "Ber_one": "theorem Ber_one : Ber 1 = dirac true",
    "dirac_true": "theorem dirac_true (b : Bool) : (dirac b) {true} = bif b then 1 else 0",
    "dirac_false": "theorem dirac_false (b : Bool) : (dirac b) {false} = bif b then 0 else 1",
    "map_const": "theorem map_const (P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : (P.map fun x => b) = dirac b",
    "map_dirac": "theorem map_dirac {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] (a : α) (f : α → β) : (dirac a).map f = dirac (f a)",
    "map_id": "theorem map_id {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] (P : Measure α) : (P.map fun x => x) = P",
    "Bool.false_beq": "theorem Bool.false_beq (b : Bool) : (false == b) = !b",
    "map_map": "theorem map_map {α β γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [DiscreteMeasurableSpace β] (P : Measure α) (f : α → β) (g : β → γ) : (P.map f).map g = P.map fun x => g (f x)",
    "Bool.cond_not": "theorem Bool.cond_not {α : Sort u_1} (b : Bool) (t e : α) : (bif !b then t else e) = bif b then e else t",
    "Ber_and": "theorem Ber_and (p q : I) : (do_rand let x ← Ber p; let y ← Ber q; dirac (x && y)) = Ber (p * q)",
    "bind_map": "theorem bind_map {α β γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [DiscreteMeasurableSpace β] (P : Measure α) (f : α → β) (g : β → Measure γ) : (do_rand let x ← P.map f; g x) = do_rand let x ← P; g (f x)",
    "add_add_add_comm": "theorem add_add_add_comm {G : Type u_3} [AddCommSemigroup G] (a b c d : G) : a + b + (c + d) = a + c + (b + d)",
    "add_mul": "theorem add_mul {R : Type v} [Mul R] [Add R] [RightDistribClass R] (a b c : R) : (a + b) * c = a * c + b * c",
    "mul_add": "theorem mul_add {R : Type v} [Mul R] [Add R] [LeftDistribClass R] (a b c : R) : a * (b + c) = a * b + a * c",
    "eq_symm_of_add": "theorem eq_symm_of_add (a : ℝ≥0∞) (p : I) (h : a + (↑p : ℝ≥0∞) = 1) : a = (↑(σ p) : ℝ≥0∞)",
    "map_bind": "theorem map_bind {α β γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [DiscreteMeasurableSpace β] (P : Measure α) (g : α → Measure β) (f : β → γ) : (do_rand let x ← P; g x).map f = do_rand let x ← P; (g x).map f",
    "Ber_unused": "theorem Ber_unused {β : Type} [MeasurableSpace β] (p : I) (Q : Measure β) : (do_rand let __x ← Ber p; Q) = Q",
    "binom_zero": "theorem binom_zero (p : I) : binom p 0 = dirac 0",
    "binom_succ": "theorem binom_succ (p : I) (n : ℕ) : binom p (n + 1) = do_rand let X ← Ber p; let Y ← binom p n; dirac (X.toNat + Y)",
    "bind_bind": "theorem bind_bind {α β γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [DiscreteMeasurableSpace β] (P : Measure α) (f : α → Measure β) (g : β → Measure γ) : (do_rand let y ←; do_rand let x ← P; f x g y) = do_rand let x ← P; let y ← f x; g y",
    "dirac_bind": "theorem dirac_bind {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] (a : α) (f : α → Measure β) : (do_rand let x ← dirac a; f x) = f a",
    "add_zero": "theorem add_zero {M : Type u_2} [AddZeroClass M] (a : M) : a + 0 = a",
    "add_assoc": "theorem add_assoc {G : Type u_1} [AddSemigroup G] (a b c : G) : a + b + c = a + (b + c)",
    "bind_dirac_eq_map": "theorem bind_dirac_eq_map {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] (P : Measure α) (f : α → β) : (do_rand let x ← P; dirac (f x)) = P.map f",
    "bind_dirac": "theorem bind_dirac {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] (P : Measure α) : (do_rand let x ← P; dirac x) = P",
    "Bool.and_self": "theorem Bool.and_self (b : Bool) : (b && b) = b",
    "Bool.not_not": "theorem Bool.not_not (b : Bool) : (!!b) = b",
    "Bool.apply_apply_apply": "theorem Bool.apply_apply_apply (f : Bool → Bool) (x : Bool) : f (f (f x)) = f x",
    "mass_zero": "theorem mass_zero : (↑0 : ℝ≥0∞) = 0",
    "mass_mul": "theorem mass_mul (p q : I) : (↑(p * q) : ℝ≥0∞) = (↑p : ℝ≥0∞) * (↑q : ℝ≥0∞)",
    "Ber_bind_apply": "theorem Ber_bind_apply {β : Type} [MeasurableSpace β] [MeasurableSingletonClass β] (p : I) (f : Bool → Measure β) (x : β) : (do_rand let b ← Ber p; f b) {x} = (↑p : ℝ≥0∞) * (f true) {x} + (↑(σ p) : ℝ≥0∞) * (f false) {x}",
    "beq_self_eq_true": "theorem beq_self_eq_true {α : Type u_1} [BEq α] [ReflBEq α] (a : α) : (a == a) = true",
    "dirac_self": "theorem dirac_self {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α] (a : α) : (dirac a) {a} = 1",
    "dirac_zero_succ": "theorem dirac_zero_succ (k : ℕ) : (dirac 0) {k + 1} = 0",
    "shift_succ": "theorem shift_succ (P : Measure ℕ) (k : ℕ) : (do_rand let Y ← P; dirac (1 + Y) : Set ℕ → ℝ≥0∞) {k + 1} = P {k}",
    "shift_zero": "theorem shift_zero (P : Measure ℕ) : (do_rand let Y ← P; dirac (1 + Y) : Set ℕ → ℝ≥0∞) {0} = 0",
    "Bool.toNat_true": "theorem Bool.toNat_true : true.toNat = 1",
    "Bool.toNat_false": "theorem Bool.toNat_false : false.toNat = 0",
    "pow_zero": "theorem pow_zero {M : Type u_2} [Monoid M] (a : M) : a ^ 0 = 1",
    "pow_succ": "theorem pow_succ {M : Type u_2} [Monoid M] (a : M) (n : ℕ) : a ^ (n + 1) = a ^ n * a",
    "mul_comm": "theorem mul_comm {G : Type u_1} [CommMagma G] (a b : G) : a * b = b * a",
    "one_mul": "theorem one_mul {M : Type u_2} [MulOneClass M] (a : M) : 1 * a = a",
    "zero_mul": "theorem zero_mul {M₀ : Type u} [self : MulZeroClass M₀] (a : M₀) : 0 * a = 0",
    "add_right_comm": "theorem add_right_comm {G : Type u_3} [AddCommSemigroup G] (a b c : G) : a + b + c = a + c + b",
    "Nat.choose_self": "theorem Nat.choose_self (n : ℕ) : n.choose n = 1",
    "Nat.choose_zero_right": "theorem Nat.choose_zero_right (n : ℕ) : n.choose 0 = 1",
    "Nat.cast_add": "theorem Nat.cast_add {R : Type u_1} [AddMonoidWithOne R] (m n : ℕ) : (↑(m + n) : R) = (↑m : R) + (↑n : R)",
    "Nat.cast_one": "theorem Nat.cast_one {R : Type u_1} [AddMonoidWithOne R] : (↑1 : R) = 1",
    "seq_zero": "theorem seq_zero {α : Type} [MeasurableSpace α] (P : Measure α) : iidSequence 0 P = dirac []",
    "seq_succ": "theorem seq_succ {α : Type} [MeasurableSpace α] (P : Measure α) (n : ℕ) : iidSequence (n + 1) P = do_rand let y ← P; let l ← iidSequence n P; dirac (y :: l)",
    "seq_succ_apply": "theorem seq_succ_apply {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] (P : Measure α) (n : ℕ) (a : α) (l : List α) : (iidSequence (n + 1) P : Set (List α) → ℝ≥0∞) {a :: l} = P {a} * (iidSequence n P : Set (List α) → ℝ≥0∞) {l}",
    "seq_zero_nil": "theorem seq_zero_nil {α : Type} [MeasurableSpace α] (P : Measure α) : (iidSequence 0 P : Set (List α) → ℝ≥0∞) {[]} = 1",
    "count_true_cons": "theorem count_true_cons (y : Bool) (l : List Bool) : List.count true (y :: l) = y.toNat + List.count true l",
    "count_false_cons": "theorem count_false_cons (y : Bool) (l : List Bool) : List.count false (y :: l) = (!y).toNat + List.count false l",
    "List.length_nil": "theorem List.length_nil {α : Type u} : [].length = 0",
    "List.count_nil": "theorem List.count_nil {α : Type u_1} [BEq α] {a : α} : List.count a [] = 0",
    "List.length_cons": "theorem List.length_cons {α : Type u} {a : α} {as : List α} : (a :: as).length = as.length + 1",
    "mass_cons": "theorem mass_cons (p : I) (y : Bool) (l : List Bool) : (Ber p) {y} * ((↑p : ℝ≥0∞) ^ List.count true l * (↑(σ p) : ℝ≥0∞) ^ List.count false l) = (↑p : ℝ≥0∞) ^ List.count true (y :: l) * (↑(σ p) : ℝ≥0∞) ^ List.count false (y :: l)",
    "seq_mass": "theorem seq_mass (p : I) (l : List Bool) : (iidSequence l.length (Ber p) : Set (List Bool) → ℝ≥0∞) {l} = (↑p : ℝ≥0∞) ^ List.count true l * (↑(σ p) : ℝ≥0∞) ^ List.count false l",
    "binom_eq_count": "theorem binom_eq_count (p : I) (n : ℕ) : binom p n = (iidSequence n (Ber p)).map fun l => List.count true l",
    "Ber_zero": "theorem Ber_zero : Ber 0 = dirac false",
    "binom_never": "theorem binom_never (n : ℕ) : binom 0 n = dirac 0",
    "Nat.add_sub_cancel": "theorem Nat.add_sub_cancel (n m : ℕ) : n + m - m = n",
    "Bool.and_not_self": "theorem Bool.and_not_self (x : Bool) : (x && !x) = false",
    "Bool.or_not_self": "theorem Bool.or_not_self (x : Bool) : (x || !x) = true",
    "binom_add": "theorem binom_add (p : I) (n m : ℕ) : (do_rand let X ← binom p n; let Y ← binom p m; dirac (X + Y)) = binom p (n + m)",
    "Ber_bind_binom": "theorem Ber_bind_binom (p q : I) : (do_rand let C ← Ber p; binom q C.toNat) = do_rand let B ← Ber (p * q); dirac B.toNat",
    "binom_thin": "theorem binom_thin (p q : I) (n : ℕ) : (do_rand let X ← binom p n; binom q X) = binom (p * q) n",
    "binom_symm": "theorem binom_symm (p : I) (k m : ℕ) : (binom (σ p) (k + m) : Set ℕ → ℝ≥0∞) {m} = (binom p (k + m) : Set ℕ → ℝ≥0∞) {k}",
    "bind_comm": "theorem bind_comm {α β γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [Countable α] [Countable β] [MeasurableSingletonClass β] [Countable γ] [MeasurableSingletonClass γ] (P : Measure α) (Q : Measure β) (f : α → β → Measure γ) : (do_rand let x ← P; let y ← Q; f x y) = do_rand let y ← Q; let x ← P; f x y",
    "symm_twice": "theorem symm_twice (p : I) : σ (σ p) = p",
    "Nat.choose_symm_add": "theorem Nat.choose_symm_add {a b : ℕ} : (a + b).choose a = (a + b).choose b",
    "mul_assoc": "theorem mul_assoc {G : Type u_1} [Semigroup G] (a b c : G) : a * b * c = a * (b * c)",
    "ENNReal.tsum_geometric": "theorem ENNReal.tsum_geometric (r : ℝ≥0∞) : ∑' (n : ℕ), r ^ n = (1 - r)⁻¹",
    "one_sub_symm": "theorem one_sub_symm (p : I) : 1 - (↑(σ p) : ℝ≥0∞) = (↑p : ℝ≥0∞)",
    "mass_symm": "theorem mass_symm (p : I) : (↑(σ p) : ℝ≥0∞) = 1 - (↑p : ℝ≥0∞)",
    "ENNReal.add_sub_cancel_right": "theorem ENNReal.add_sub_cancel_right {a b : ℝ≥0∞} (hb : b ≠ ∞) : a + b - b = a",
    "ENNReal.mul_div_cancel_right": "theorem ENNReal.mul_div_cancel_right {a b : ℝ≥0∞} (hb₀ : b ≠ 0) (hb : b ≠ ∞) : a * b / b = a",
    "ENNReal.tsum_mul_right": "theorem ENNReal.tsum_mul_right {α : Type u_1} {a : ℝ≥0∞} {f : α → ℝ≥0∞} : ∑' (i : α), f i * a = (∑' (i : α), f i) * a",
    "ENNReal.inv_mul_cancel": "theorem ENNReal.inv_mul_cancel {a : ℝ≥0∞} (h0 : a ≠ 0) (ht : a ≠ ∞) : a⁻¹ * a = 1",
    "mass_ne_zero": "theorem mass_ne_zero {p : I} (h : p ≠ 0) : (↑p : ℝ≥0∞) ≠ 0",
    "mass_finite": "theorem mass_finite (p : I) : (↑p : ℝ≥0∞) ≠ ∞",
    "ENNReal.ofReal_add": "theorem ENNReal.ofReal_add {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : ENNReal.ofReal (p + q) = ENNReal.ofReal p + ENNReal.ofReal q",
    "ite_eq_left": "theorem ite_eq_left {c : Prop} {h : Decidable c} (hc : c) {α : Sort u} {t e : α} : (if c then t else e) = t",
    "ite_eq_right": "theorem ite_eq_right {c : Prop} {h : Decidable c} (hnc : ¬c) {α : Sort u} {t e : α} : (if c then t else e) = e",
    "Set.mem_univ": "theorem Set.mem_univ {α : Type u} (x : α) : x ∈ Set.univ",
    "ENNReal.sum_div": "theorem ENNReal.sum_div {α : Type u_1} {s : Finset α} {f : α → ℝ≥0∞} (a : ℝ≥0∞) : (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a",
    "Fintype.sum_prod_type": "theorem Fintype.sum_prod_type {γ : Type u_3} {α₁ : Type u_4} {α₂ : Type u_5} [Fintype α₁] [Fintype α₂] [AddCommMonoid γ] (f : α₁ × α₂ → γ) : ∑ x, f x = ∑ x, ∑ y, f (x, y)",
    "mass_mul_div": "theorem mass_mul_div (p : I) (h : p ≠ 0) (a : ℝ≥0∞) : (↑p : ℝ≥0∞) * a / (↑p : ℝ≥0∞) = a",
    "mass_pow": "theorem mass_pow (p : I) (n : ℕ) : (↑(p ^ n) : ℝ≥0∞) = (↑p : ℝ≥0∞) ^ n",
    "pow_ne_zero": "theorem pow_ne_zero {M₀ : Type u_1} [MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ) (h : a ≠ 0) : a ^ n ≠ 0",
    "ENNReal.ofReal_sub": "theorem ENNReal.ofReal_sub (p : ℝ) {q : ℝ} (hq : 0 ≤ q) : ENNReal.ofReal (p - q) = ENNReal.ofReal p - ENNReal.ofReal q",
    "ENNReal.ofReal_mul": "theorem ENNReal.ofReal_mul {p q : ℝ} (hp : 0 ≤ p) : ENNReal.ofReal (p * q) = ENNReal.ofReal p * ENNReal.ofReal q",
    "add_nonneg": "theorem add_nonneg {α : Type u_1} {a b : α} [AddZeroClass α] [Preorder α] [AddLeftMono α] (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b",
    "mul_nonneg": "theorem mul_nonneg {α : Type u_1} [MulZeroClass α] {a b : α} [Preorder α] [PosMulMono α] (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b",
    "cond_apply": "theorem cond_apply {Ω : Type u_1} {m : MeasurableSpace Ω} {s : Set Ω} (hms : MeasurableSet s) (μ : Measure Ω) (t : Set Ω) : μ[t | s] = (μ s)⁻¹ * μ (s ∩ t)",
    "ENNReal.zero_div": "theorem ENNReal.zero_div {a : ℝ≥0∞} : 0 / a = 0",
    "div_one": "theorem div_one {G : Type u_3} [DivInvOneMonoid G] (a : G) : a / 1 = a",
    "ENNReal.div_self": "theorem ENNReal.div_self {a : ℝ≥0∞} (h0 : a ≠ 0) (hI : a ≠ ∞) : a / a = 1",
    "ENNReal.div_mul_cancel": "theorem ENNReal.div_mul_cancel {a b : ℝ≥0∞} (ha₀ : a ≠ 0) (ha : a ≠ ∞) : b / a * a = b",
    "mass_I_le_one": "theorem mass_I_le_one (p : I) : (↑p : ℝ≥0∞) ≤ 1",
    "mass_le_mass": "theorem mass_le_mass {p q : I} (h : p ≤ q) : (↑p : ℝ≥0∞) ≤ (↑q : ℝ≥0∞)",
    "le_one_I": "theorem le_one_I (p : I) : p ≤ 1",
    "ENNReal.ofReal_le_ofReal": "theorem ENNReal.ofReal_le_ofReal {p q : ℝ} (h : p ≤ q) : ENNReal.ofReal p ≤ ENNReal.ofReal q",
    "add_tsub_cancel_of_le": "theorem add_tsub_cancel_of_le {α : Type u_1} [AddCommSemigroup α] [PartialOrder α] [ExistsAddOfLE α] [AddLeftMono α] [Sub α] [OrderedSub α] {a b : α} (h : a ≤ b) : a + (b - a) = b",
    "ENNReal.sub_sub_cancel": "theorem ENNReal.sub_sub_cancel {a b : ℝ≥0∞} (h : a ≠ ∞) (h2 : b ≤ a) : a - (a - b) = b",
    "ENNReal.ofReal_zero": "theorem ENNReal.ofReal_zero : ENNReal.ofReal 0 = 0",
    "ENNReal.ofReal_one": "theorem ENNReal.ofReal_one : ENNReal.ofReal 1 = 1",
    "Ber_stays": "theorem Ber_stays (p q r : I) (h : (↑(σ p) : ℝ≥0∞) * (↑r : ℝ≥0∞) = (↑p : ℝ≥0∞) * (↑(σ q) : ℝ≥0∞)) : (do_rand let x ← Ber p; bif x then Ber q else Ber r) = Ber p",
    "majority_count": "theorem majority_count (x y z : Bool) : decide (2 ≤ x.toNat + (y.toNat + z.toNat)) = (x && y || x && z || y && z)",
    "Ber_thin": "theorem Ber_thin (p q : I) : (do_rand let x ← Ber p; bif x then Ber q else dirac false) = Ber (p * q)",
    "binom_succ_zero": "theorem binom_succ_zero (p : I) (n : ℕ) : (binom p (n + 1) : Set ℕ → ℝ≥0∞) {0} = (↑(σ p) : ℝ≥0∞) * (binom p n) {0}",
    "binom_succ_succ": "theorem binom_succ_succ (p : I) (n k : ℕ) : (binom p (n + 1) : Set ℕ → ℝ≥0∞) {k + 1} = (↑p : ℝ≥0∞) * (binom p n) {k} + (↑(σ p) : ℝ≥0∞) * (binom p n) {k + 1}",
    "binom_all_false": "theorem binom_all_false (p : I) (n : ℕ) : (binom p n) {0} = (↑(σ p) : ℝ≥0∞) ^ n",
    "binom_above": "theorem binom_above (p : I) (n k : ℕ) : (binom p n) {n + k + 1} = 0",
    "binom_diag": "theorem binom_diag (p : I) (n : ℕ) : (binom p n) {n} = (↑p : ℝ≥0∞) ^ n",
    "binom_formula": "theorem binom_formula (p : I) (k m : ℕ) : (binom p (k + m) : Set ℕ → ℝ≥0∞) {k} = (↑p : ℝ≥0∞) ^ k * (↑(σ p) : ℝ≥0∞) ^ m * (↑((k + m).choose k) : ℝ≥0∞)",
    "binom_succ'": "theorem binom_succ' (p : I) (n : ℕ) : (do_rand let X ← binom p n; let Y ← Ber p; dirac (X + Y.toNat)) = binom p (n + 1)",
    "Nat.choose_succ_succ'": "theorem Nat.choose_succ_succ' (n k : ℕ) : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1)",
    "Ber_bind_binom'": "theorem Ber_bind_binom' {β : Type} [MeasurableSpace β] (p q : I) (f : ℕ → Measure β) : (do_rand let C ← Ber p; let U ← binom q C.toNat; f U) = do_rand let B ← Ber (p * q); f B.toNat",
    "pow_succ'": "theorem pow_succ' {M : Type u_2} [Monoid M] (a : M) (n : ℕ) : a ^ (n + 1) = a * a ^ n"
    }
  // LEAN_SIGS end
  // the tactics kept in every world, once earned (the others only in the worlds that use them)
  const TACTICS_KEPT = new Set(['rfl', 'exact', 'apply', 'rw', 'cases', 'ring'])
  const INVENTORY = [
    { name: 'rw', kind: 'tactic', insert: 'rw []', sig: 'rw [h]   rw [← h]   rw [h₁, h₂]',
      en: 'Rewrites the goal with the equation h: its left side becomes its right side (with ←, the other way round). Closes the goal when it then reads a = a. It does not rewrite under bound names (fun x => …, a do_rand block): there, simp_rw (the rules in the order given) or simp only (in any order).',
      de: 'Schreibt das Ziel mit der Gleichung h um: Ihre linke Seite wird zu ihrer rechten (mit ← umgekehrt). Schließt das Ziel, wenn es danach a = a lautet. Es schreibt nicht unter gebundenen Namen um (fun x => …, ein do_rand-Block): dort simp_rw (die Regeln in der angegebenen Reihenfolge) oder simp only (in beliebiger Reihenfolge).' },
    { name: 'apply', kind: 'tactic', insert: 'apply ', sig: 'apply h',
      en: 'If h : P → Q and ⊢ Q, then apply h leaves you with ⊢ P. The end of h, Q, has to match your goal exactly; the assumptions of h, here P, then appear as new goals. For example ne_top_of_le_ne_top : b ≠ ∞ → a ≤ b → a ≠ ∞: with ⊢ a ≠ ∞, apply ne_top_of_le_ne_top leaves you with ⊢ b ≠ ∞ and ⊢ a ≤ b.',
      de: 'Ist h : P → Q und ⊢ Q, dann lässt dir apply h das Ziel ⊢ P. Das Ende von h, Q, muss genau zu deinem Ziel passen; die Annahmen von h, hier P, erscheinen dann als neue Ziele. Zum Beispiel ne_top_of_le_ne_top : b ≠ ∞ → a ≤ b → a ≠ ∞: Bei ⊢ a ≠ ∞ lässt dir apply ne_top_of_le_ne_top die Ziele ⊢ b ≠ ∞ und ⊢ a ≤ b.' },
    { name: 'rfl', kind: 'tactic', insert: 'rfl', sig: 'rfl',
      en: 'Closes a goal a = b whose two sides become the same after reducing: Lean unfolds definitions before comparing both sides.',
      de: 'Schließt ein Ziel a = b, dessen beide Seiten nach dem Reduzieren gleich werden: Lean löst Definitionen auf, bevor es beide Seiten vergleicht.' },
    { name: 'congr', kind: 'tactic', insert: 'congr', sig: 'congr',
      en: 'For a goal f a = f b, the same f on both sides: reduces it to a = b, the parts that differ. congr 1 goes one step deep.',
      de: 'Für ein Ziel f a = f b, auf beiden Seiten dasselbe f: führt es auf a = b zurück, die Teile, die sich unterscheiden. congr 1 geht einen Schritt tief.' },
    { name: 'cases', kind: 'tactic', insert: 'cases x', sig: 'cases x',
     
     
      en: 'Splits into the cases of x: for x : Bool, the goals for false and for true, one after the other.',
      de: 'Teilt in die Fälle von x: für x : Bool die Ziele für false und für true, eines nach dem anderen.' },
    { name: 'decide', kind: 'tactic', insert: 'decide', sig: 'decide',
      en: 'Decides a statement about Bool by computing it: (!true) = false, ∀ b, (!(!b)) = b. The statement must not have free variables.',
      de: 'Entscheidet eine Aussage über Bool, indem es sie ausrechnet: (!true) = false, ∀ b, (!(!b)) = b. Die Aussage darf keine freien Variablen haben.' },
    { name: 'revert', kind: 'tactic', insert: 'revert ', sig: 'revert x y',
      en: 'Takes variables back into the statement: from x : Bool and ⊢ P x it makes ⊢ ∀ x, P x.',
      de: 'Nimmt Variablen zurück in die Aussage: Aus x : Bool und ⊢ P x macht es ⊢ ∀ x, P x.' },
    { name: 'simp', kind: 'tactic', insert: 'simp', sig: 'simp   simp [h₁, h₂, …]',
      en: 'The simplifier: rewrites with the rules marked simp, again and again, until none applies, and computes bif true then a else b and the like. simp [h] adds your rule h.',
      de: 'Der Simplifier: schreibt mit den Regeln mit der Marke simp um, immer wieder, bis keine mehr passt, und rechnet bif true then a else b und Ähnliches aus. simp [h] nimmt deine Regel h dazu.' },
    { name: 'simp_rw', kind: 'tactic', insert: 'simp_rw []', sig: 'simp_rw [h₁, h₂, …]',
      en: 'Like rw, but also under bound names (the x in fun x => …, ∑ x, …, let x ← P): rewrites with each rule in turn, as often as it can. For when the order of the rules matters; else simp only.',
      de: 'Wie rw, aber auch unter gebundenen Namen (das x in fun x => …, ∑ x, …, let x ← P): schreibt mit jeder Regel der Reihe nach um, so oft es geht. Für den Fall, dass die Reihenfolge der Regeln zählt; sonst simp only.' },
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
      en: 'Induction on the natural number n: first the goal for 0, then the goal for n + 1, with the hypothesis ih for n.',
      de: 'Induktion nach der natürlichen Zahl n: zuerst das Ziel für 0, dann das Ziel für n + 1, mit der Annahme ih für n.' },
    { name: 'prob_iff', kind: 'rule', measure: true, sig: 'prob_iff P : IsProbabilityMeasure P ↔ ∑ a, P {a} = 1', en: 'What IsProbabilityMeasure P says, on a finite space (Bool, Fin n): the masses of P, summed over all points (∑), give one.', de: 'Was IsProbabilityMeasure P sagt, auf einem endlichen Raum (Bool, Fin n): Die Massen von P, über alle Punkte summiert (∑), ergeben eins.' },
    { name: 'prob_bool', kind: 'lemma', measure: true, sig: 'prob_bool P : IsProbabilityMeasure P ↔ P {true} + P {false} = 1', en: 'Proved by you in Discrete: P on Bool is a distribution when its two masses add up to one.', de: 'Von dir bewiesen in „Discrete“: P auf Bool ist eine Verteilung, wenn seine beiden Massen zusammen eins ergeben.' },
    { name: 'prob_dirac', kind: 'lemma', sig: 'prob_dirac b : IsProbabilityMeasure (dirac b)', en: 'Proved by you in Discrete: a point mass is a distribution.', de: 'Von dir bewiesen in „Discrete“: Eine Punktmasse ist eine Verteilung.' },
    { name: 'prob_map', kind: 'lemma', measure: true, sig: 'prob_map f P [IsProbabilityMeasure P] : IsProbabilityMeasure (P.map f)', en: 'Proved by you in Discrete: a move of a distribution is a distribution.', de: 'Von dir bewiesen in „Discrete“: Ein Zug einer Verteilung ist eine Verteilung.' },
    { name: 'prob_Ber', kind: 'lemma', sig: 'prob_Ber p : IsProbabilityMeasure (Ber p)', en: 'Proved by you in Bernoulli: Ber p is a distribution.', de: 'Von dir bewiesen in „Bernoulli“: Ber p ist eine Verteilung.' },
    { name: 'prob_bind', kind: 'lemma', sig: 'prob_bind P f [IsProbabilityMeasure P] [IsProbabilityMeasure (f true)] [IsProbabilityMeasure (f false)] : IsProbabilityMeasure (do_rand let x ← P; f x)', en: 'Proved by you in Bernoulli: two draws of distributions in a row give a distribution.', de: 'Von dir bewiesen in „Bernoulli“: Zwei Züge von Verteilungen nacheinander ergeben eine Verteilung.' },
    { name: 'mass_total', kind: 'lemma', measure: true, sig: 'mass_total P [IsProbabilityMeasure P] : P {true} + P {false} = 1', en: 'Proved by you in Discrete: a distribution on Bool has total mass one.', de: 'Von dir bewiesen in „Discrete“: Eine Verteilung auf Bool hat die Gesamtmasse eins.' },
    { name: 'le_self_add', kind: 'rule', sig: 'le_self_add : a ≤ a + c', en: 'A sum of masses is at least its first summand.', de: 'Eine Summe von Massen ist mindestens ihr erster Summand.' },
    { name: 'mass_le_one', kind: 'lemma', measure: true, sig: 'mass_le_one P [IsProbabilityMeasure P] b : P {b} ≤ 1', en: 'Proved by you in Discrete: a mass of a distribution is at most one.', de: 'Von dir bewiesen in „Discrete“: Eine Masse einer Verteilung ist höchstens eins.' },
    { name: 'ne_top_of_le_ne_top', kind: 'rule', sig: 'ne_top_of_le_ne_top : b ≠ ∞ → a ≤ b → a ≠ ∞', en: 'Below something finite is finite.', de: 'Unter etwas Endlichem ist endlich.' },
    { name: 'ENNReal.one_ne_top', kind: 'rule', sig: 'ENNReal.one_ne_top : 1 ≠ ∞', en: 'One is finite.', de: 'Eins ist endlich.' },
    { name: 'mass_ne_top', kind: 'lemma', sig: 'mass_ne_top [IsProbabilityMeasure P] : P {b} ≠ ∞', en: 'Proved by you in Discrete: a mass of a distribution is finite (masses are numbers in [0, ∞], and ⊤ is ∞).', de: 'Von dir bewiesen in „Discrete“: Eine Masse einer Verteilung ist endlich (Massen sind Zahlen in [0, ∞], und ⊤ ist ∞).' },
    { name: 'tsub_zero', kind: 'rule', sig: 'a - 0 = a', en: 'Taking 0 away changes nothing.', de: '0 abziehen ändert nichts.' },
    { name: 'tsub_self', kind: 'rule', sig: 'tsub_self a : a - a = 0', en: 'Taking a away from itself leaves 0, for every a in [0, ∞], also ∞.', de: 'a von sich selbst abgezogen lässt 0, für jedes a in [0, ∞], auch ∞.' },
    { name: 'add_top', kind: 'rule', sig: 'a + ∞ = ∞', en: '∞ swallows, also from the right.', de: '∞ verschluckt, auch von rechts.' },
    { name: 'top_add', kind: 'rule', sig: '∞ + a = ∞', en: '∞ swallows what is added to it.', de: '∞ verschluckt, was dazukommt.' },
    { name: 'ENNReal.add_sub_cancel_left', kind: 'rule', sig: 'ENNReal.add_sub_cancel_left (h : a ≠ ∞) : a + b - a = b', en: 'Adding a and taking it away again: for a finite a.', de: 'a dazu und wieder weg: für ein endliches a.' },
    { name: 'bind_apply', kind: 'rule', sig: '(do_rand let a ← P; f a) {b} = ∑ a, P {a} * f a b', en: 'The definition of a bind: the mass at b is the sum over the first steps a of the mass of a times the mass of f a at b.', de: 'Die Definition eines bind: Die Masse bei b ist die Summe über die ersten Schritte a von der Masse von a mal der Masse von f a bei b.' },
    { name: 'bind_true', kind: 'lemma', sig: '(do_rand let x ← P; f x) {true} = P {true} * f true true + P {false} * f false true', en: 'Proved by you in Bernoulli: the mass of a bind at true, the way through true (mass P {true}, then f true {true}) and the way through false.', de: 'Von dir bewiesen in „Bernoulli“: die Masse eines bind bei true, der Weg über true (Masse P {true}, dann f true {true}) und der Weg über false.' },
    { name: 'mul_one', kind: 'rule', sig: 'a * 1 = a', en: 'Times one.', de: 'Mal eins.' },
    { name: 'mul_zero', kind: 'rule', sig: 'a * 0 = 0', en: 'Times zero.', de: 'Mal null.' },
    { name: 'add_comm', kind: 'rule', sig: 'a + b = b + a', en: 'The order of a sum does not matter.', de: 'Die Reihenfolge einer Summe ist egal.' },
    { name: 'mass_not', kind: 'lemma', measure: true, sig: 'mass_not P [IsProbabilityMeasure P] b : P {b} = 1 - P {!b}', en: 'Proved by you in Discrete: what is not at b lies at !b.', de: 'Von dir bewiesen in „Discrete“: Was nicht bei b liegt, liegt bei !b.' },
    { name: 'bool_ext', kind: 'lemma', sig: 'bool_ext P Q [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : P {true} = Q {true}) : P = Q', en: 'Proved by you in Discrete: two distributions on Bool (total mass one, [IsProbabilityMeasure P]) are the same when they have the same mass at true. Not for any measure on Bool: there the mass at false is free.', de: 'Von dir bewiesen in „Discrete“: Zwei Verteilungen auf Bool (Gesamtmasse eins, [IsProbabilityMeasure P]) sind gleich, wenn sie bei true dieselbe Masse haben. Nicht für irgendein Maß auf Bool: Dort ist die Masse bei false frei.' },
    { name: 'Ber_apply_true', kind: 'rule', sig: 'Ber_apply_true p : Ber p {true} = ENNReal.ofReal p', en: 'Given, from Mathlib: the mass of Ber p at true. ENNReal.ofReal p is the mass ↑p.', de: 'Gegeben, aus Mathlib: die Masse von Ber p bei true. ENNReal.ofReal p ist die Masse ↑p.' },
    { name: 'Ber_apply_false', kind: 'rule', sig: 'Ber_apply_false p : Ber p {false} = ENNReal.ofReal (σ p)', en: 'Given, from Mathlib: the mass of Ber p at false.', de: 'Gegeben, aus Mathlib: die Masse von Ber p bei false.' },
    { name: 'Ber_true', kind: 'lemma', sig: 'Ber p {true} = (↑p : ℝ≥0∞)', en: 'Proved by you in Bernoulli: the mass of Ber p at true.', de: 'Von dir bewiesen in „Bernoulli“: die Masse von Ber p bei true.' },
    { name: 'Ber_false', kind: 'lemma', sig: 'Ber p {false} = (↑(σ p) : ℝ≥0∞)', en: 'Proved by you in Bernoulli: the mass of Ber p at false.', de: 'Von dir bewiesen in „Bernoulli“: die Masse von Ber p bei false.' },
    { name: 'map_true', kind: 'lemma', sig: '(P.map f) {true} = (bif f true then P {true} else 0) + (bif f false then P {false} else 0)', en: 'Proved by you in Discrete: where the mass of a move goes; to true comes the mass of the points that f sends to true.', de: 'Von dir bewiesen in „Discrete“: wohin die Masse eines Zuges geht; nach true kommt die Masse der Punkte, die f nach true schickt.' },
    { name: 'map_not_true', kind: 'lemma', sig: '(P.map not) {true} = P {false}', en: 'Proved by you in Discrete: not brings the mass at false to true.', de: 'Von dir bewiesen in „Discrete“: not bringt die Masse bei false nach true.' },
    { name: 'map_apply', kind: 'rule', sig: '(P.map f) {b} = ∑ a with f a = b, P {a}', en: 'The definition of a move: the mass at b is the sum of the masses of the points a with f a = b.', de: 'Die Definition eines Zuges: Die Masse bei b ist die Summe der Massen der Punkte a mit f a = b.' },
    { name: 'sum_with', kind: 'rule', sig: '(∑ a with f a = b, g a) = ∑ a, (bif f a == b then g a else 0)', en: 'A sum over the points with f a = b, as a sum over all points with a test.', de: 'Eine Summe über die Punkte mit f a = b, als Summe über alle Punkte mit einem Test.' },
    { name: 'map_bool', kind: 'lemma', sig: '(P.map f) {b} = (bif f true == b then P {true} else 0) + (bif f false == b then P {false} else 0)', en: 'Proved by you in Discrete: a move on Bool, written out.', de: 'Von dir bewiesen in „Discrete“: ein Zug auf Bool, ausgeschrieben.' },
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
    { name: 'Bool.cond_self', kind: 'lemma', sig: '(bif c then a else a) = a', en: 'Proved by you in Bool: twice the same, whatever the condition.', de: 'Von dir bewiesen in „Bool“: zweimal dasselbe, egal welche Bedingung.' },
    { name: 'Bool.cond_false', kind: 'lemma', sig: '(bif false then a else b) = b', en: 'Proved by you in Bool: bif with false is the second.', de: 'Von dir bewiesen in „Bool“: bif mit false ist das Zweite.' },
    { name: 'zero_add', kind: 'rule', sig: '0 + a = a', en: 'Adding to zero.', de: 'Zu null addieren.' },
    { name: 'Ber_not', kind: 'lemma', sig: '(Ber p).map not = Ber (σ p)', en: 'Proved by you: the boss of One Coin. Flipping a trial swaps the masses.', de: 'Von dir bewiesen: der Endgegner von „Eine Münze“. Umdrehen tauscht die Massen.' },
    { name: 'Ber_total', kind: 'lemma', sig: 'Ber p {true} + Ber p {false} = 1', en: 'Proved by you in Bernoulli: the total mass of Ber p is one.', de: 'Von dir bewiesen in „Bernoulli“: Die Gesamtmasse von Ber p ist eins.' },
    { name: 'dirac_apply', kind: 'rule', sig: '(dirac a) {b} = bif a == b then 1 else 0', en: 'The definition of a point mass: one at its point, zero elsewhere.', de: 'Die Definition einer Punktmasse: eins an ihrem Punkt, null sonst.' },
    { name: 'ne_top_of_le_one', kind: 'lemma', sig: 'ne_top_of_le_one a (h : a ≤ 1) : a ≠ ∞', en: 'Proved by you in ℝ≥0∞: what is at most one is finite.', de: 'Von dir bewiesen in „ℝ≥0∞“: Was höchstens eins ist, ist endlich.' },
    { name: 'add_symm_eq_one', kind: 'lemma', sig: 'add_symm_eq_one p : (↑p : ℝ≥0∞) + ↑(σ p) = 1', en: 'Proved by you in [0, 1]: σ p is the rest of p to one, so the two masses of Ber p add up to one.', de: 'Von dir bewiesen in „[0, 1]“: σ p ist der Rest von p bis eins, also ergeben die zwei Massen von Ber p zusammen eins.' },
    { name: 'eq_Ber', kind: 'lemma', sig: 'eq_Ber P [IsProbabilityMeasure P] p (h : P {true} = p) : P = Ber p', en: 'Proved by you in Bernoulli: a distribution on Bool with mass p at true is Ber p.', de: 'Von dir bewiesen in „Bernoulli“: Eine Verteilung auf Bool mit Masse p bei true ist Ber p.' },
    { name: 'mass_one', kind: 'rule', sig: '(↑(1 : I) : ℝ≥0∞) = 1', en: 'The number 1, as a mass.', de: 'Die Zahl 1, als Masse.' },
    { name: 'Ber_one', kind: 'lemma', sig: 'Ber 1 = dirac true', en: 'Proved by you in Bernoulli: Ber 1 is surely true.', de: 'Von dir bewiesen in „Bernoulli“: Ber 1 ist sicher true.' },
    { name: 'dirac_true', kind: 'lemma', sig: '(dirac b) {true} = bif b then 1 else 0', en: 'Proved by you in Discrete: the mass of a point mass at true.', de: 'Von dir bewiesen in „Discrete“: die Masse einer Punktmasse bei true.' },
    { name: 'dirac_false', kind: 'lemma', sig: '(dirac b) {false} = bif b then 0 else 1', en: 'Proved by you in Discrete: the mass of a point mass at false.', de: 'Von dir bewiesen in „Discrete“: die Masse einer Punktmasse bei false.' },
    { name: 'map_const', kind: 'lemma', measure: true, sig: 'map_const P [IsProbabilityMeasure P] b : P.map (fun _ => b) = dirac b', en: 'Proved by you in Discrete: a constant move sends all the mass to one point.', de: 'Von dir bewiesen in „Discrete“: Ein konstanter Zug schickt die ganze Masse auf einen Punkt.' },
    { name: 'map_dirac', kind: 'lemma', sig: '(dirac a).map f = dirac (f a)', en: 'Proved by you in Discrete, for Bool; it holds for every type: a move on a point mass moves the point.', de: 'Von dir bewiesen in „Discrete“, für Bool; es gilt für jeden Typ: Ein Zug auf einer Punktmasse verschiebt den Punkt.' },
    { name: 'map_id', kind: 'lemma', measure: true, sig: 'map_id P : P.map (fun x => x) = P', en: 'Proved by you in Discrete, for Bool; it holds for every type: a move that does nothing.', de: 'Von dir bewiesen in „Discrete“, für Bool; es gilt für jeden Typ: ein Zug, der nichts tut.' },
    { name: 'Bool.false_beq', kind: 'lemma', sig: '(false == b) = !b', en: 'Proved by you in Bool: testing false against b gives !b.', de: 'Von dir bewiesen in „Bool“: Der Test von false gegen b gibt !b.' },
    { name: 'map_map', kind: 'lemma', sig: '(P.map f).map g = P.map (fun x => g (f x))', en: 'Proved by you in Discrete, for Bool; it holds for every type: two moves are one move.', de: 'Von dir bewiesen in „Discrete“, für Bool; es gilt für jeden Typ: Zwei Züge sind ein Zug.' },
    { name: 'Bool.cond_not', kind: 'lemma', sig: '(bif !c then a else b) = bif c then b else a', en: 'Proved by you in Bool, for Bool; it holds for every type: a test of !c, the two cases swap.', de: 'Von dir bewiesen in „Bool“, für Bool; es gilt für jeden Typ: ein Test auf !c, die beiden Fälle tauschen.' },
    { name: 'Ber_and', kind: 'lemma', sig: '(do_rand let x ← Ber p; let y ← Ber q; dirac (x && y)) = Ber (p * q)', en: 'Proved by you in Bernoulli: independence, both true with probability p · q.', de: 'Von dir bewiesen in „Bernoulli“: Unabhängigkeit, beide true mit Wahrscheinlichkeit p · q.' },
    { name: 'bind_map', kind: 'lemma', sig: '(do_rand let x ← P.map f; g x) = (do_rand let x ← P; g (f x))', en: 'Proved by you in Multi-Stage Experiments, for Bool; it holds for every type: a move on a throw goes into the result.', de: 'Von dir bewiesen in „Mehrstufige Experimente“, für Bool; es gilt für jeden Typ: Ein Zug auf einem Wurf wandert ins Ergebnis.' },
    { name: 'add_add_add_comm', kind: 'rule', sig: 'a + b + (c + d) = a + c + (b + d)', en: 'Two sums of two, regrouped.', de: 'Zwei Summen aus zwei, umgruppiert.' },
    { name: 'add_mul', kind: 'rule', sig: '(a + b) * c = a * c + b * c', en: 'Multiplying out a sum.', de: 'Eine Summe ausmultiplizieren.' },
    { name: 'mul_add', kind: 'rule', sig: 'a * (b + c) = a * b + a * c', en: 'Multiplying out, from the left.', de: 'Ausmultiplizieren, von links.' },
    { name: 'eq_symm_of_add', kind: 'lemma', sig: '(h : a + (↑p : ℝ≥0∞) = 1) : a = ↑(σ p)', en: 'Proved by you in [0, 1]: what is left to one.', de: 'Von dir bewiesen in „[0, 1]“: was zu eins fehlt.' },
    { name: 'map_bind', kind: 'lemma', sig: '(do_rand let x ← P; g x).map f = (do_rand let x ← P; (g x).map f)', en: 'Proved by you in Multi-Stage Experiments, for Bool; it holds for every type: A move after a do_rand block goes into it.', de: 'Von dir bewiesen in „Mehrstufige Experimente“, für Bool; es gilt für jeden Typ: Ein Zug nach einem do_rand-Block wandert in ihn hinein.' },
    { name: 'Ber_unused', kind: 'lemma', sig: '(do_rand let _ ← Ber p; Q) = Q', en: 'Proved by you in Multi-Stage Experiments: A trial whose result is not used changes nothing.', de: 'Von dir bewiesen in „Mehrstufige Experimente“: Ein Versuch, dessen Ergebnis nicht benutzt wird, ändert nichts.' },
    { name: 'binom_zero', kind: 'lemma', sig: 'binom p 0 = dirac 0', en: 'Proved by you in Counting: no throw, surely 0.', de: 'Von dir bewiesen in „Zählen“: kein Wurf, sicher 0.' },
    { name: 'binom_succ', kind: 'lemma', sig: 'binom p (n + 1) = do_rand let X ← Ber p; let Y ← binom p n; dirac (X.toNat + Y)', en: 'Proved by you in Counting: one throw more.', de: 'Von dir bewiesen in „Zählen“: ein Wurf mehr.' },
    { name: 'bind_bind', kind: 'lemma', sig: '(do_rand let y ← (do_rand let x ← P; f x); g y) = (do_rand let x ← P; let y ← f x; g y)', en: 'Proved by you in Multi-Stage Experiments, for Bool; it holds for every type: a do_rand block in a do_rand block is one do_rand block.', de: 'Von dir bewiesen in „Mehrstufige Experimente“, für Bool; es gilt für jeden Typ: Ein do_rand-Block in einem do_rand-Block ist ein do_rand-Block.' },
    { name: 'dirac_bind', kind: 'lemma', sig: '(do_rand let x ← dirac a; f x) = f a',
      en: 'Proved by you in Multi-Stage Experiments, for Bool; it holds for every type: throwing a point mass is no throw.', de: 'Von dir bewiesen in „Mehrstufige Experimente“, für Bool; es gilt für jeden Typ: Eine Punktmasse zu werfen ist kein Wurf.' },
    { name: 'add_zero', kind: 'lemma', sig: 'a + 0 = a', en: 'Proved by you in Discrete: adding zero.', de: 'Von dir bewiesen in „Discrete“: Null addieren.' },
    { name: 'add_assoc', kind: 'rule', sig: 'a + b + c = a + (b + c)', en: 'Brackets in sums.', de: 'Klammern in Summen.' },
    { name: 'bind_dirac_eq_map', kind: 'lemma', sig: '(do_rand let x ← P; dirac (f x)) = P.map f',
      en: 'Proved by you in Bernoulli, for Bool; it holds for every type: a move as a do_rand block.', de: 'Von dir bewiesen in „Bernoulli“, für Bool; es gilt für jeden Typ: ein Zug als do_rand-Block.' },
    { name: 'bind_dirac', kind: 'rule', sig: '(do_rand let x ← P; dirac x) = P', en: 'Draw and give back: that is P itself.', de: 'Ziehen und zurückgeben: Das ist P selbst.' },
    { name: "binom_succ'", kind: 'lemma', sig: "(do_rand let X ← binom p n; let Y ← Ber p; dirac (X + Y.toNat)) = binom p (n + 1)", en: 'Proved by you in Counting.', de: 'Von dir bewiesen in „Zählen“.' },
    // the first world only
    { name: 'Bool.and_self', kind: 'lemma', sig: '(x && x) = x', en: 'Proved by you in Bool: x and x is x.', de: 'Von dir bewiesen in „Bool“: x und x ist x.' },
    { name: 'Bool.not_not', kind: 'lemma', sig: '(!(!b)) = b', en: 'Proved by you in Bool: flipped twice is not flipped.', de: 'Von dir bewiesen in „Bool“: Zweimal umgedreht ist nicht umgedreht.' },
    { name: 'Bool.apply_apply_apply', kind: 'lemma', sig: 'f (f (f b)) = f b', en: 'Proved by you in Bool: for a map Bool → Bool, three times is once.', de: 'Von dir bewiesen in „Bool“: Für eine Abbildung Bool → Bool ist dreimal dasselbe wie einmal.' },
    // world 0 only
    { name: 'constructor', kind: 'tactic', insert: 'constructor', sig: 'constructor',
      en: 'For a goal A ∧ B: the two goals A and B, one after the other.', de: 'Für ein Ziel A ∧ B: die zwei Ziele A und B, eines nach dem anderen.' },
    { name: 'ring', kind: 'tactic', insert: 'ring', sig: 'ring', en: 'Proves an equation that holds by computing with + and * alone (commutative, associative, distributive, powers), whatever the letters are.', de: 'Beweist eine Gleichung, die allein durch Rechnen mit + und * gilt (kommutativ, assoziativ, distributiv, Potenzen), was auch immer die Buchstaben sind.' },
    { name: 'mass_zero', kind: 'rule', sig: '(↑(0 : I) : ℝ≥0∞) = 0', en: 'The number 0, as a mass.', de: 'Die Zahl 0, als Masse.' },
    { name: 'mass_mul', kind: 'rule', sig: '(↑(p * q) : ℝ≥0∞) = ↑p * ↑q', en: 'A product of numbers in [0, 1], as a mass.', de: 'Ein Produkt von Zahlen in [0, 1], als Masse.' },
    { name: 'Ber_bind_apply', kind: 'lemma', sig: '(do_rand let b ← Ber p; f b) {x} = (↑p : ℝ≥0∞) * f true x + ↑(σ p) * f false x', en: 'Proved by you in Binomial: a draw that starts with Ber p, at any point, through true and through false.', de: 'Von dir bewiesen in „Binomial“: ein Ziehen, das mit Ber p beginnt, an jedem Punkt, über true und über false.' },
    { name: 'beq_self_eq_true', kind: 'lemma', sig: '(a == a) = true', en: 'Proved by you in Bool: a point tested against itself (on Bool; it holds for every type with ==).', de: 'Von dir bewiesen in „Bool“: ein Punkt, mit sich selbst verglichen (auf Bool; es gilt für jeden Typ mit ==).' },
    { name: 'dirac_self', kind: 'lemma', sig: '(dirac a) {a} = 1', en: 'Proved by you in Binomial: a point mass at its point.', de: 'Von dir bewiesen in „Binomial“: eine Punktmasse an ihrem Punkt.' },
    { name: 'dirac_zero_succ', kind: 'rule', sig: '(dirac 0) {k + 1} = 0', en: 'The point mass at 0 has nothing at k + 1.', de: 'Die Punktmasse bei 0 hat bei k + 1 nichts.' },
    { name: 'shift_succ', kind: 'rule', sig: '(do_rand let Y ← P; dirac (1 + Y)) {k + 1} = P {k}', en: 'One more: the mass at k + 1 is the old mass at k.', de: 'Eins mehr: Die Masse bei k + 1 ist die alte Masse bei k.' },
    { name: 'shift_zero', kind: 'rule', sig: '(do_rand let Y ← P; dirac (1 + Y)) {0} = 0', en: 'One more is never 0.', de: 'Eins mehr ist nie 0.' },
    { name: 'Bool.toNat_true', kind: 'rule', sig: 'true.toNat = 1', en: 'true counts 1.', de: 'true zählt 1.' },
    { name: 'Bool.toNat_false', kind: 'rule', sig: 'false.toNat = 0', en: 'false counts 0.', de: 'false zählt 0.' },
    { name: 'pow_zero', kind: 'rule', sig: 'a ^ 0 = 1', en: 'The zeroth power.', de: 'Die nullte Potenz.' },
    { name: 'pow_succ', kind: 'rule', sig: 'a ^ (n + 1) = a ^ n * a', en: 'One factor more, at the end.', de: 'Ein Faktor mehr, am Ende.' },
    { name: 'mul_comm', kind: 'rule', sig: 'a * b = b * a', en: 'Turning a product round.', de: 'Ein Produkt umdrehen.' },
    { name: 'one_mul', kind: 'lemma', sig: '1 * a = a', en: 'Proved by you in Bernoulli: one times.', de: 'Von dir bewiesen in „Bernoulli“: Eins mal.' },
    { name: 'zero_mul', kind: 'lemma', sig: '0 * a = 0', en: 'Proved by you in Bernoulli: zero times.', de: 'Von dir bewiesen in „Bernoulli“: Null mal.' },
    { name: 'add_right_comm', kind: 'rule', sig: 'a + b + c = a + c + b', en: 'The last two summands swapped.', de: 'Die letzten beiden Summanden getauscht.' },
    { name: 'Nat.choose_self', kind: 'rule', sig: 'n.choose n = 1', en: 'All of n: one way.', de: 'Alle aus n: eine Möglichkeit.' },
    { name: 'Nat.choose_zero_right', kind: 'rule', sig: 'n.choose 0 = 1', en: 'None of n: one way.', de: 'Keins aus n: eine Möglichkeit.' },
    { name: "Nat.choose_succ_succ'", kind: 'rule', sig: '(n + 1).choose (k + 1) = n.choose k + n.choose (k + 1)', en: "Pascal's triangle.", de: 'Das Pascalsche Dreieck.' },
    { name: 'Nat.cast_add', kind: 'rule', sig: '↑(a + b) = ↑a + ↑b   (a b : ℕ, into ℝ≥0∞ or ℝ)', en: 'A sum of natural numbers, as a mass.', de: 'Eine Summe natürlicher Zahlen, als Masse.' },
    { name: 'Nat.cast_one', kind: 'rule', sig: '↑(1 : ℕ) = 1   (into ℝ≥0∞ or ℝ)', en: 'One, as a mass.', de: 'Eins, als Masse.' },
    { name: 'seq_zero', kind: 'rule', sig: 'iidSequence 0 P = dirac []', en: 'No draw: the empty list.', de: 'Kein Ziehen: die leere Liste.' },
    { name: 'seq_succ', kind: 'rule', sig: 'iidSequence (n + 1) P = do_rand let y ← P; let l ← iidSequence n P; dirac (y :: l)', en: 'One draw in front, then n more.', de: 'Ein Ziehen vorne, dann n weitere.' },
    { name: 'seq_succ_apply', kind: 'rule', sig: 'iidSequence (n + 1) P {a :: l} = P {a} * iidSequence n P {l}', en: 'The mass of a list: a product.', de: 'Die Masse einer Liste: ein Produkt.' },
    { name: 'seq_zero_nil', kind: 'rule', sig: 'iidSequence 0 P {[]} = 1', en: 'The empty list, surely.', de: 'Die leere Liste, sicher.' },
    { name: 'count_true_cons', kind: 'rule', sig: '(y :: l).count true = y.toNat + l.count true', en: 'Counting true in a list.', de: 'true in einer Liste zählen.' },
    { name: 'count_false_cons', kind: 'rule', sig: '(y :: l).count false = (!y).toNat + l.count false', en: 'Counting false in a list.', de: 'false in einer Liste zählen.' },
    { name: 'List.length_nil', kind: 'rule', sig: '[].length = 0', en: 'The empty list has length 0.', de: 'Die leere Liste hat Länge 0.' },
    { name: 'List.count_nil', kind: 'rule', sig: '[].count a = 0', en: 'Nothing to count in the empty list.', de: 'In der leeren Liste gibt es nichts zu zählen.' },
    { name: 'List.length_cons', kind: 'rule', sig: '(y :: l).length = l.length + 1', en: 'One entry in front: one longer.', de: 'Ein Eintrag vorne: eins länger.' },
    { name: 'mass_cons', kind: 'lemma', sig: 'Ber p {y} * ((↑p : ℝ≥0∞) ^ l.count true * ↑(σ p) ^ l.count false) = ↑p ^ (y :: l).count true * ↑(σ p) ^ (y :: l).count false', en: 'Proved by you in Sequences: one more in front, one more factor.', de: 'Von dir bewiesen in „Folgen“: einer mehr vorne, ein Faktor mehr.' },
    { name: 'seq_mass', kind: 'lemma', sig: 'iidSequence l.length (Ber p) {l} = (↑p : ℝ≥0∞) ^ l.count true * ↑(σ p) ^ l.count false', en: 'Proved by you in Sequences: the mass of a list.', de: 'Von dir bewiesen in „Folgen“: die Masse einer Liste.' },
    { name: 'binom_eq_count', kind: 'lemma', sig: 'binom p n = (iidSequence n (Ber p)).map (fun l => l.count true)', en: 'Proved by you in Sequences: binom counts the true in n trials.', de: 'Von dir bewiesen in „Folgen“: binom zählt die true in n Versuchen.' },
    { name: 'frac_zero', kind: 'rule', sig: 'frac 0 b = 0', en: 'No white ball: chance 0.', de: 'Keine weiße Kugel: Chance 0.' },
    { name: 'frac_white', kind: 'rule', sig: 'frac (w + 1) 0 = 1', en: 'Only white balls: chance 1.', de: 'Nur weiße Kugeln: Chance 1.' },
    { name: 'Ber_zero', kind: 'rule', sig: 'Ber 0 = dirac false', en: 'Ber 0 is surely false.', de: 'Ber 0 ist sicher false.' },
    { name: 'binom_never', kind: 'lemma', sig: 'binom 0 n = dirac 0', en: 'Proved by you in Counting: Ber 0 never gives true and is never counted.', de: 'Von dir bewiesen in „Zählen“: Ber 0 ergibt nie true und wird nie gezählt.' },
    { name: 'Nat.add_sub_cancel', kind: 'rule', sig: 'n + m - m = n', en: 'Adding and taking away.', de: 'Dazu und wieder weg.' },
    { name: 'hyper_zero', kind: 'lemma', sig: 'hyper w b 0 = dirac 0', en: 'Proved by you in Hypergeometric: no draw.', de: 'Von dir bewiesen in „Hypergeometrisch“: kein Zug.' },
    { name: 'hyper_succ', kind: 'lemma', sig: 'hyper w b (n + 1) = do_rand let X ← Ber (frac w b); bif X then (1 + hyper (w - 1) b n) else hyper w (b - 1) n', en: 'Proved by you in Hypergeometric: one ball after the other.', de: 'Von dir bewiesen in „Hypergeometrisch“: eine Kugel nach der anderen.' },
    { name: 'hyper_one_one', kind: 'lemma', sig: 'hyper w b 1 1 = (↑(frac w b) : ℝ≥0∞)', en: 'Proved by you in Hypergeometric: one draw, white.', de: 'Von dir bewiesen in „Hypergeometrisch“: ein Zug, weiß.' },
    { name: 'pure_one_zero', kind: 'rule', sig: '(dirac 1) {0} = 0', en: 'Surely 1: no mass at 0.', de: 'Sicher 1: keine Masse bei 0.' },
    { name: 'hyper_one_zero', kind: 'lemma', sig: 'hyper w b 1 0 = (↑(σ (frac w b)) : ℝ≥0∞)', en: 'Proved by you in Hypergeometric: one draw, black.', de: 'Von dir bewiesen in „Hypergeometrisch“: ein Zug, schwarz.' },
    { name: 'hyper_black', kind: 'lemma', sig: 'hyper 0 b n = dirac 0', en: 'Proved by you in Hypergeometric: only black.', de: 'Von dir bewiesen in „Hypergeometrisch“: nur schwarze.' },
    { name: 'hyper_white', kind: 'lemma', sig: 'hyper w 0 w = dirac w', en: 'Proved by you in Hypergeometric: only white.', de: 'Von dir bewiesen in „Hypergeometrisch“: nur weiße.' },
    { name: 'hyper_all', kind: 'lemma', sig: 'hyper w b (w + b) = dirac w', en: 'Proved by you in Hypergeometric: drawing all the balls.', de: 'Von dir bewiesen in „Hypergeometrisch“: alle Kugeln ziehen.' },
    { name: 'frac_real', kind: 'rule', sig: '(↑(frac w b) : ℝ) = ↑w / (↑w + ↑b)', en: 'The share of white, as a real number.', de: 'Der Anteil der weißen, als reelle Zahl.' },
    { name: 'Bool.and_not_self', kind: 'lemma', sig: '(x && !x) = false', en: 'Proved by you in Bool: x and not x is never true.', de: 'Von dir bewiesen in „Bool“: x und nicht x ist nie true.' },
    { name: 'Bool.or_not_self', kind: 'lemma', sig: '(x || !x) = true', en: 'Proved by you in Bool: x or not x is always true.', de: 'Von dir bewiesen in „Bool“: x oder nicht x ist immer true.' },
    { name: 'binom_add', kind: 'lemma', sig: '(do_rand let X ← binom p n; let Y ← binom p m; dirac (X + Y)) = binom p (n + m)', en: 'Proved by you in Counting.', de: 'Von dir bewiesen in „Zählen“.' },
    { name: 'Ber_bind_binom', kind: 'lemma', sig: '(do_rand let C ← Ber p; binom q C.toNat) = (do_rand let B ← Ber (p * q); dirac B.toNat)', en: 'Proved by you in Thinning: Ber p, then as many trials Ber q as it gives.', de: 'Von dir bewiesen in „Ausdünnen“: Ber p, dann so viele Versuche Ber q, wie es ergibt.' },
    { name: "Ber_bind_binom'", kind: 'lemma', sig: '(do_rand let C ← Ber p; let U ← binom q C.toNat; f U) = (do_rand let B ← Ber (p * q); f B.toNat)', en: 'Proved by you in Thinning: the same, with something after it.', de: 'Von dir bewiesen in „Ausdünnen“: dasselbe, mit etwas danach.' },
    { name: 'binom_thin', kind: 'lemma', sig: '(do_rand let X ← binom p n; binom q X) = binom (p * q) n', en: 'Proved by you in Thinning: thinning a binomial.', de: 'Von dir bewiesen in „Ausdünnen“: eine Binomialverteilung ausdünnen.' },
    { name: 'binom_symm', kind: 'lemma', sig: 'binom (σ p) (k + m) {m} = binom p (k + m) {k}', en: 'Proved by you in Binomial: true and false swapped.', de: 'Von dir bewiesen in „Binomial“: true und false getauscht.' },
    { name: 'geom_formula', kind: 'lemma', sig: 'geom p k = (↑(σ p) : ℝ≥0∞) ^ k * ↑p', en: 'Proved by you in Geometric: the masses of the geometric distribution.', de: 'Von dir bewiesen in „Geometrisch“: die Massen der geometrischen Verteilung.' },
    { name: 'geom_memoryless', kind: 'lemma', sig: 'geom p (k + m) = (↑(σ p) : ℝ≥0∞) ^ k * geom p m', en: 'Proved by you in Geometric: without memory.', de: 'Von dir bewiesen in „Geometrisch“: ohne Gedächtnis.' },
    { name: 'bind_comm', kind: 'rule', sig: '(do_rand let x ← P; let y ← Q; f x y) = (do_rand let y ← Q; let x ← P; f x y)', en: 'Two independent draws, in the other order.', de: 'Zwei unabhängige Ziehungen, in der anderen Reihenfolge.' },
    { name: 'symm_twice', kind: 'rule', sig: 'σ (σ p) = p', en: 'Given: the rest of the rest, 1 - (1 - p) = p.', de: 'Gegeben: der Rest vom Rest, 1 - (1 - p) = p.' },
    { name: 'Nat.choose_symm_add', kind: 'rule', sig: '(m + k).choose m = (m + k).choose k', en: 'Choosing m of m + k is leaving out k.', de: 'm aus m + k wählen heißt k weglassen.' },
    { name: "pow_succ'", kind: 'rule', sig: 'a ^ (n + 1) = a * a ^ n', en: 'One factor more, at the front.', de: 'Ein Faktor mehr, vorne.' },
    { name: 'mul_assoc', kind: 'rule', sig: 'a * b * c = a * (b * c)', en: 'Brackets in a product.', de: 'Klammern in einem Produkt.' },
    { name: 'ENNReal.tsum_geometric', kind: 'rule', sig: "∑' k, r ^ k = (1 - r)⁻¹", en: 'The geometric series.', de: 'Die geometrische Reihe.' },
    { name: 'one_sub_symm', kind: 'lemma', sig: '1 - (↑(σ p) : ℝ≥0∞) = ↑p', en: 'Proved by you in [0, 1]: the rest of the rest, as a mass.', de: 'Von dir bewiesen in „[0, 1]“: der Rest vom Rest, als Masse.' },
    { name: 'mass_symm', kind: 'rule', sig: '(↑(σ p) : ℝ≥0∞) = 1 - ↑p', en: 'Given: the rest of p to one, as a mass.', de: 'Gegeben: der Rest von p bis eins, als Masse.' },
    { name: 'ENNReal.add_sub_cancel_right', kind: 'rule', sig: 'b ≠ ∞ → a + b - b = a', en: 'Added and taken back, on the right: for a finite b.', de: 'Dazu und wieder weg, rechts: für ein endliches b.' },
    { name: 'ENNReal.mul_div_cancel_right', kind: 'rule', sig: 'b ≠ 0 → b ≠ ∞ → a * b / b = a', en: 'Multiplied and divided away: for b neither 0 nor ∞.', de: 'Multipliziert und weggeteilt: für b weder 0 noch ∞.' },
    { name: 'ENNReal.tsum_mul_right', kind: 'rule', sig: "∑' k, f k * a = (∑' k, f k) * a", en: 'Factoring out of a sum.', de: 'Aus einer Summe ausklammern.' },
    { name: 'ENNReal.inv_mul_cancel', kind: 'rule', sig: 'a ≠ 0 → a ≠ ∞ → a⁻¹ * a = 1', en: 'One over a, times a.', de: 'Eins durch a, mal a.' },
    { name: 'mass_ne_zero', kind: 'rule', sig: 'p ≠ 0 → (↑p : ℝ≥0∞) ≠ 0', en: 'A number ≠ 0 is a mass ≠ 0.', de: 'Eine Zahl ≠ 0 ist eine Masse ≠ 0.' },
    { name: 'mass_finite', kind: 'lemma', sig: '(↑p : ℝ≥0∞) ≠ ∞', en: 'Proved by you in [0, 1]: a number in [0, 1] is a finite mass.', de: 'Von dir bewiesen in „[0, 1]“: Eine Zahl in [0, 1] ist eine endliche Masse.' },
    { name: 'linarith', kind: 'tactic', insert: 'linarith', sig: 'linarith', en: 'Proves an equation or inequality that follows from the hypotheses by adding them up with factors (linear arithmetic, over ℝ).', de: 'Beweist eine Gleichung oder Ungleichung, die aus den Annahmen folgt, indem es sie mit Faktoren addiert (lineare Arithmetik, über ℝ).' },
    { name: 'push_cast', kind: 'tactic', insert: 'push_cast', sig: 'push_cast', en: 'Moves the arrows ↑ inward, from a cast of a computation to a computation with casts: (↑(p * q) : ℝ≥0∞) (compute in I, then make a mass) becomes ↑p * ↑q (make masses, then compute in ℝ≥0∞); (↑(n + 1) : ℝ) becomes ↑n + 1. Afterwards the rules of the target type apply.', de: 'Schiebt die Pfeile ↑ nach innen, vom Cast einer Rechnung zur Rechnung mit Casts: (↑(p * q) : ℝ≥0∞) (in I rechnen, dann zur Masse machen) wird zu ↑p * ↑q (zu Massen machen, dann in ℝ≥0∞ rechnen); (↑(n + 1) : ℝ) wird zu ↑n + 1. Danach greifen die Regeln des Zieltyps.' },
    { name: 'field_simp', kind: 'tactic', insert: 'field_simp', sig: 'field_simp', en: 'Multiplies an equation between fractions by its denominators (it sees by itself that they are not 0). What is left is for ring.', de: 'Multipliziert eine Gleichung zwischen Brüchen mit ihren Nennern (dass sie nicht 0 sind, sieht sie selbst). Was übrig bleibt, ist für ring.' },
    { name: 'mass_mul_real', kind: 'rule', sig: '(↑p : ℝ≥0∞) * (↑q : ℝ≥0∞) = ENNReal.ofReal ((↑p : ℝ) * (↑q : ℝ))', en: 'Given. Left: two masses, multiplied in ℝ≥0∞. Right: the two real numbers, multiplied in ℝ, and the product made a mass by ENNReal.ofReal. Both are the same.', de: 'Gegeben. Links: zwei Massen, multipliziert in ℝ≥0∞. Rechts: die zwei reellen Zahlen, multipliziert in ℝ, und das Produkt mit ENNReal.ofReal zur Masse gemacht. Beides ist dasselbe.' },
    { name: 'ofReal_eq_mass', kind: 'rule', sig: '(h : x = (↑p : ℝ)) : ENNReal.ofReal x = (↑p : ℝ≥0∞)', en: 'Given: back from ℝ to a mass. apply ofReal_eq_mass turns the goal ENNReal.ofReal x = ↑p into x = ↑p, in ℝ.', de: 'Gegeben: zurück von ℝ zu einer Masse. apply ofReal_eq_mass macht aus dem Ziel ENNReal.ofReal x = ↑p das Ziel x = ↑p, in ℝ.' },
    { name: 'ENNReal.ofReal_add', kind: 'rule', sig: '0 ≤ a → 0 ≤ b → ENNReal.ofReal (a + b) = ENNReal.ofReal a + ENNReal.ofReal b', en: 'A sum through ofReal, when both are ≥ 0.', de: 'Eine Summe durch ofReal, wenn beide ≥ 0 sind.' },
    { name: 'symm_real', kind: 'rule', sig: '(↑(σ p) : ℝ) = 1 - ↑p', en: 'Given: σ p is 1 - p, as real numbers, by definition.', de: 'Gegeben: σ p ist 1 - p, als reelle Zahlen, nach Definition.' },
    { name: 'unif_zero', kind: 'rule', sig: 'unif 0 = dirac 0', en: 'One ticket: drawn for sure.', de: 'Ein Los: sicher gezogen.' },
    { name: 'unif_succ', kind: 'rule', sig: 'unif (n + 1) = do_rand let X ← Ber (frac 1 (n + 1)); bif X then dirac (n + 1) else unif n', en: 'A new ticket: taken with chance one in n + 2, else the old draw stays.', de: 'Ein neues Los: mit Chance eins zu n + 2 genommen, sonst bleibt der alte Zug.' },
    { name: 'pure_above', kind: 'rule', sig: '(dirac n) {n + k + 1} = 0', en: 'A point mass has nothing above its point.', de: 'Eine Punktmasse hat über ihrem Punkt nichts.' },
    { name: 'pure_below', kind: 'rule', sig: '(dirac (k + m + 1)) {k} = 0', en: 'A point mass has nothing below its point.', de: 'Eine Punktmasse hat unter ihrem Punkt nichts.' },
    { name: 'unif_succ_apply', kind: 'lemma', sig: 'unif (n + 1) k = (↑(frac 1 (n + 1)) : ℝ≥0∞) * (dirac (n + 1)) {k} + ↑(σ (frac 1 (n + 1))) * unif n k', en: 'Proved by you in Uniform: the two ways of a new ticket.', de: 'Von dir bewiesen in „Gleichverteilung“: die zwei Wege eines neuen Loses.' },
    { name: 'unif_above', kind: 'lemma', sig: 'unif n (n + k + 1) = 0', en: 'Proved by you in Uniform: no ticket above n.', de: 'Von dir bewiesen in „Gleichverteilung“: kein Los über n.' },
    { name: 'unif_top', kind: 'lemma', sig: 'unif n n = (↑(frac 1 n) : ℝ≥0∞)', en: 'Proved by you in Uniform: the newest ticket.', de: 'Von dir bewiesen in „Gleichverteilung“: das neueste Los.' },
    { name: 'frac_step', kind: 'lemma', sig: '(↑(σ (frac 1 (n + 1))) : ℝ≥0∞) * ↑(frac 1 n) = ↑(frac 1 (n + 1))', en: 'Proved by you in Uniform: not taken, then taken.', de: 'Von dir bewiesen in „Gleichverteilung“: nicht genommen, dann genommen.' },
    { name: 'unif_apply', kind: 'lemma', sig: 'unif (k + m) k = (↑(frac 1 (k + m)) : ℝ≥0∞)', en: 'Proved by you in Uniform: every ticket has the same chance.', de: 'Von dir bewiesen in „Gleichverteilung“: jedes Los hat dieselbe Chance.' },
    { name: 'tree_tf', kind: 'rule', sig: 'tree p q r (true, false) = (↑p : ℝ≥0∞) * ↑(σ q)', en: 'The path true, false of the tree.', de: 'Der Pfad true, false des Baums.' },
    { name: 'tree_ft', kind: 'rule', sig: 'tree p q r (false, true) = (↑(σ p) : ℝ≥0∞) * ↑r', en: 'The path false, true of the tree.', de: 'Der Pfad false, true des Baums.' },
    { name: 'mem_ge', kind: 'rule', sig: 'n + k ∈ {j | n ≤ j}', en: 'n + k is at least n.', de: 'n + k ist mindestens n.' },
    { name: 'mem_le', kind: 'rule', sig: 'k ∈ {i | i ≤ k + m}', en: 'k is at most k + m.', de: 'k ist höchstens k + m.' },
    { name: 'prob_def', kind: 'rule', sig: 'P.prob A = ∑\' a, if a ∈ A then P a else 0', en: 'The mass of an event: the sum of the masses of its points.', de: 'Die Masse eines Ereignisses: die Summe der Massen seiner Punkte.' },
    { name: 'prob_fintype', kind: 'rule', sig: 'P.prob A = ∑ a, if a ∈ A then P {a} else 0', en: 'On a finite space, the mass of an event is a finite sum.', de: 'Auf einem endlichen Raum ist die Masse eines Ereignisses eine endliche Summe.' },
    { name: 'prob_univ', kind: 'rule', sig: '[IsProbabilityMeasure P] → P.prob Set.univ = 1', en: 'Everything has the whole mass.', de: 'Alles hat die ganze Masse.' },
    { name: 'ite_eq_left', kind: 'rule', sig: 'c → (if c then t else e) = t', en: 'if, when the condition holds.', de: 'if, wenn die Bedingung gilt.' },
    { name: 'ite_eq_right', kind: 'rule', sig: '¬c → (if c then t else e) = e', en: 'if, when the condition does not hold.', de: 'if, wenn die Bedingung nicht gilt.' },
    { name: 'Set.mem_univ', kind: 'rule', sig: 'a ∈ Set.univ', en: 'Every point is in everything.', de: 'Jeder Punkt liegt in allem.' },
    { name: 'ENNReal.sum_div', kind: 'rule', sig: '(∑ i, f i) / a = ∑ i, f i / a', en: 'A sum divided: each summand divided.', de: 'Eine Summe geteilt: jeder Summand geteilt.' },
    { name: 'Fintype.sum_prod_type', kind: 'rule', sig: '∑ z, f z = ∑ x, ∑ y, f (x, y)', en: 'A sum over pairs: over the first, then the second.', de: 'Eine Summe über Paare: über das erste, dann das zweite.' },
    { name: 'mass_mul_div', kind: 'lemma', sig: 'p ≠ 0 → (↑p : ℝ≥0∞) * a / ↑p = a', en: 'Proved by you in [0, 1]: a mass, taken and divided away again.', de: 'Von dir bewiesen in „[0, 1]“: eine Masse, genommen und wieder weggeteilt.' },
    { name: 'mass_pow', kind: 'rule', sig: '(↑(p ^ n) : ℝ≥0∞) = ↑p ^ n', en: 'The mass of a power.', de: 'Die Masse einer Potenz.' },
    { name: 'pow_ne_zero', kind: 'rule', sig: 'pow_ne_zero n : a ≠ 0 → a ^ n ≠ 0', en: 'A power of a number that is not 0 is not 0.', de: 'Eine Potenz einer Zahl, die nicht 0 ist, ist nicht 0.' },
    { name: 'geom_tail', kind: 'rule', sig: 'p ≠ 0 → (geom p).prob {j | n ≤ j} = (↑(σ p) : ℝ≥0∞) ^ n', en: 'Waiting at least n throws: the first n are false.', de: 'Mindestens n Würfe warten: Die ersten n sind false.' },
    { name: 'unif_tail', kind: 'rule', sig: '(unif (n + 1)).prob {i | i ≤ n} = (↑(σ (frac 1 (n + 1))) : ℝ≥0∞)', en: 'The tickets up to n: the new ticket not taken.', de: 'Die Lose bis n: das neue Los nicht genommen.' },
    { name: 'symm_frac_ne_zero', kind: 'rule', sig: 'σ (frac 1 (n + 1)) ≠ 0', en: 'The new ticket is not taken for sure.', de: 'Das neue Los wird nicht sicher genommen.' },
    { name: 'ENNReal.ofReal_sub', kind: 'rule', sig: '0 ≤ q → ENNReal.ofReal (p - q) = ENNReal.ofReal p - ENNReal.ofReal q', en: 'A difference of real numbers as a mass: for q ≥ 0.', de: 'Eine Differenz reeller Zahlen als Masse: für q ≥ 0.' },
    { name: 'ENNReal.ofReal_mul', kind: 'rule', sig: '0 ≤ a → ENNReal.ofReal (a * b) = ENNReal.ofReal a * ENNReal.ofReal b', en: 'A product of real numbers as a mass.', de: 'Ein Produkt reeller Zahlen als Masse.' },
    { name: 'add_nonneg', kind: 'rule', sig: '0 ≤ a → 0 ≤ b → 0 ≤ a + b', en: 'A sum of numbers ≥ 0 is ≥ 0.', de: 'Eine Summe von Zahlen ≥ 0 ist ≥ 0.' },
    { name: 'mul_nonneg', kind: 'rule', sig: '0 ≤ a → 0 ≤ b → 0 ≤ a * b', en: 'A product of numbers ≥ 0 is ≥ 0.', de: 'Ein Produkt von Zahlen ≥ 0 ist ≥ 0.' },
    { name: 'cond_apply', kind: 'lemma', sig: 'cond P A a = (if a ∈ A then P {a} else 0) / P.prob A', en: 'Proved by you in Conditioning: the definition of conditioning.', de: 'Von dir bewiesen in „Bedingen“: die Definition des Bedingens.' },
    { name: 'ENNReal.zero_div', kind: 'rule', sig: '0 / a = 0', en: 'Zero divided.', de: 'Null geteilt.' },
    { name: 'div_one', kind: 'rule', sig: 'a / 1 = a', en: 'Divided by one.', de: 'Durch eins geteilt.' },
    { name: 'ENNReal.div_self', kind: 'rule', sig: 'a ≠ 0 → a ≠ ∞ → a / a = 1', en: 'A mass divided by itself.', de: 'Eine Masse durch sich selbst.' },
    { name: 'ENNReal.div_mul_cancel', kind: 'rule', sig: 'a ≠ 0 → a ≠ ∞ → b / a * a = b', en: 'Divided and multiplied back.', de: 'Geteilt und zurückmultipliziert.' },
    { name: 'tree_def', kind: 'rule', sig: 'tree p q r = do_rand let x ← Ber p; let y ← (bif x then Ber q else Ber r); dirac (x, y)', en: 'The two-stage tree, written out.', de: 'Der zweistufige Baum, ausgeschrieben.' },
    { name: 'tree_snd', kind: 'lemma', sig: '(tree p q r).prob {z | z.2 = true} = (↑p : ℝ≥0∞) * ↑q + ↑(σ p) * ↑r', en: 'Proved by you in Conditioning: the second stage shows true, in two ways.', de: 'Von dir bewiesen in „Bedingen“: Die zweite Stufe zeigt true, auf zwei Wegen.' },
    { name: 'tree_tt', kind: 'rule', sig: 'tree p q r (true, true) = (↑p : ℝ≥0∞) * ↑q', en: 'The path true, true of the tree (a rule in the draft).', de: 'Der Pfad true, true des Baums (im Entwurf eine Regel).' },
    { name: 'mass_I_le_one', kind: 'lemma', sig: 'mass_I_le_one p : (↑p : ℝ≥0∞) ≤ 1', en: 'Proved by you in [0, 1]: a number of [0, 1] is at most one as a mass.', de: 'Von dir bewiesen in „[0, 1]“: Eine Zahl aus [0, 1] ist als Masse höchstens eins.' },
    { name: 'mass_le_mass', kind: 'rule', sig: 'mass_le_mass (h : p ≤ q) : (↑p : ℝ≥0∞) ≤ ↑q', en: 'As masses, numbers of [0, 1] keep their order.', de: 'Als Massen behalten Zahlen aus [0, 1] ihre Reihenfolge.' },
    { name: 'le_one_I', kind: 'rule', sig: 'le_one_I p : p ≤ 1', en: 'A number of [0, 1] is at most one.', de: 'Eine Zahl aus [0, 1] ist höchstens eins.' },
    { name: 'ENNReal.ofReal_le_ofReal', kind: 'rule', sig: 'ENNReal.ofReal_le_ofReal (h : a ≤ b) : ENNReal.ofReal a ≤ ENNReal.ofReal b', en: '≤ goes through ENNReal.ofReal.', de: '≤ geht durch ENNReal.ofReal hindurch.' },
    { name: 'add_tsub_cancel_of_le', kind: 'rule', sig: 'add_tsub_cancel_of_le (h : a ≤ b) : a + (b - a) = b', en: 'Taking away and adding back: when a ≤ b, since taking away stops at 0.', de: 'Abziehen und wieder dazu: wenn a ≤ b, weil Abziehen bei 0 aufhört.' },
    { name: 'ENNReal.sub_sub_cancel', kind: 'rule', sig: 'ENNReal.sub_sub_cancel (hb : b ≠ ∞) (h : a ≤ b) : b - (b - a) = a', en: 'The rest of the rest: for a finite b and a ≤ b.', de: 'Der Rest vom Rest: für ein endliches b und a ≤ b.' },
    { name: 'ENNReal.ofReal_zero', kind: 'rule', sig: 'ENNReal.ofReal 0 = 0', en: 'The real number 0, as a mass.', de: 'Die reelle Zahl 0, als Masse.' },
    { name: 'ENNReal.ofReal_one', kind: 'rule', sig: 'ENNReal.ofReal 1 = 1', en: 'The real number 1, as a mass.', de: 'Die reelle Zahl 1, als Masse.' },
    { name: 'Ber_stays', kind: 'lemma', sig: '↑(σ p) * ↑r = ↑p * ↑(σ q) → (do_rand let x ← Ber p; bif x then Ber q else Ber r) = Ber p', en: 'Proved by you in Multi-Stage Experiments: a trial that stays, when what flows to true is what flows back.', de: 'Von dir bewiesen in „Mehrstufige Experimente“: ein Versuch, der bleibt, wenn, was nach true fließt, gleich dem ist, was zurückfließt.' },
    { name: 'majority_count', kind: 'lemma', sig: 'decide (2 ≤ x.toNat + (y.toNat + z.toNat)) = (x && y || x && z || y && z)', en: 'Proved by you in Counting: the majority of three, counted, is the majority with && and ||.', de: 'Von dir bewiesen in „Zählen“: Die Mehrheit von dreien, gezählt, ist die Mehrheit mit && und ||.' },
    { name: 'balance_of_real', kind: 'lemma', sig: '(1 - p) * r = p * (1 - q) → ↑(σ p) * ↑r = ↑p * ↑(σ q)', en: 'Proved by you in Hypergeometric: a balance in ℝ is a balance of the masses.', de: 'Von dir bewiesen in „Hypergeometrisch“: Ein Gleichgewicht in ℝ ist eines der Massen.' },
    { name: 'Ber_thin', kind: 'lemma', sig: '(do_rand let x ← Ber p; bif x then Ber q else dirac false) = Ber (p * q)', en: 'Proved by you in Thinning: Ber p, kept with probability q.', de: 'Von dir bewiesen in „Ausdünnen“: Ber p, behalten mit Wahrscheinlichkeit q.' },
    { name: 'binom_succ_zero', kind: 'lemma', sig: 'binom p (n + 1) {0} = (↑(σ p) : ℝ≥0∞) * binom p n {0}', en: 'Proved by you in Binomial: no true in n + 1 throws.', de: 'Von dir bewiesen in „Binomial“: kein true in n + 1 Würfen.' },
    { name: 'binom_succ_succ', kind: 'lemma', sig: 'binom p (n + 1) {k + 1} = (↑p : ℝ≥0∞) * binom p n {k} + ↑(σ p) * binom p n {k + 1}', en: 'Proved by you in Binomial: the first throw true or false.', de: 'Von dir bewiesen in „Binomial“: der erste Wurf true oder false.' },
    { name: 'binom_all_false', kind: 'lemma', sig: 'binom p n {0} = (↑(σ p) : ℝ≥0∞) ^ n', en: 'Proved by you in Binomial: all false.', de: 'Von dir bewiesen in „Binomial“: alle false.' },
    { name: 'binom_above', kind: 'lemma', sig: 'binom p n {n + k + 1} = 0', en: 'Proved by you in Binomial: never more true than throws.', de: 'Von dir bewiesen in „Binomial“: nie mehr true als Würfe.' },
    { name: 'binom_diag', kind: 'lemma', sig: 'binom p n {n} = (↑p : ℝ≥0∞) ^ n', en: 'Proved by you in Binomial: all true.', de: 'Von dir bewiesen in „Binomial“: alle true.' },
    { name: 'binom_formula', kind: 'lemma', sig: 'binom p (k + m) {k} = (↑p : ℝ≥0∞) ^ k * ↑(σ p) ^ m * ↑((k + m).choose k)', en: 'Proved by you in Binomial: the binomial formula.', de: 'Von dir bewiesen in „Binomial“: die Binomialformel.' },
    { name: 'geom_zero', kind: 'lemma', sig: 'geom p 0 = (↑p : ℝ≥0∞)', en: 'Proved by you in Geometric: true at once.', de: 'Von dir bewiesen in „Geometrisch“: sofort true.' },
    { name: 'geom_succ', kind: 'lemma', sig: 'geom p (k + 1) = (↑(σ p) : ℝ≥0∞) * geom p k', en: 'Proved by you in Geometric: one false more.', de: 'Von dir bewiesen in „Geometrisch“: ein false mehr.' },
    { name: 'geom_first', kind: 'lemma', sig: 'geom p = do_rand let x ← Ber p; bif x then dirac 0 else (do_rand let Y ← geom p; dirac (1 + Y))', en: 'Proved by you in Geometric: wait for the first true.', de: 'Von dir bewiesen in „Geometrisch“: auf das erste true warten.' },
  ]
  Object.assign(DE, {
    Proof: 'Beweis', 'Run': 'Ausführen', 'Inventory': 'Inventar', Tactics: 'Taktiken', Theorems: 'Sätze',
    'Goal': 'Ziel', 'goal {i} of {n}': 'Ziel {i} von {n}', 'Lean is thinking …': 'Lean denkt …',
    'Your lemma {x} is now in your inventory.': 'Dein Lemma {x} ist jetzt in deinem Inventar.',
    'In Lean: {s}.': 'In Lean: {s}.',
    'Your lemmas {x} are now in your inventory.': 'Deine Lemmas {x} sind jetzt in deinem Inventar.',
    'To the proof ›': 'Zum Beweis ›', 'Your solution on the board': 'Deine Lösung auf dem Spielfeld', 'Insert': 'Einsetzen', 'Remove the last line': 'Letzte Zeile entfernen',
    'The proof needs Lean: open the game with ?backend=… (the address of a bridge).': 'Der Beweis braucht Lean: Öffne das Spiel mit ?backend=… (der Adresse einer Bridge).',
    'Lean cannot be reached: {e}': 'Lean ist nicht erreichbar: {e}',
    '{x} is not unlocked yet.': '{x} ist noch nicht freigeschaltet.',
    '{x} is not in your inventory.': '{x} ist nicht in deinem Inventar.',
    'This tactic is not in your inventory: {x}': 'Diese Taktik ist nicht in deinem Inventar: {x}',
    'Statement': 'Aussage', 'a tactic, e.g. rw [Ber_true]': 'eine Taktik, z. B. rw [Ber_true]', 'a tactic, e.g. rfl': 'eine Taktik, z. B. rfl', 'a tactic, e.g. rw [dirac_bind]': 'eine Taktik, z. B. rw [dirac_bind]',
    'Proved earlier; the proof is kept.': 'Schon bewiesen; der Beweis ist gespeichert.',
  })
  // Lean's messages, as the player sees the goals: short names, I for the unit interval; and in front of
  // the usual ones a sentence that says what to do
  // (is a hypothesis's type a statement, h : P {true} = Q {true}, or a kind of thing, P : Measure Bool,
  // f : Bool → Bool? A statement has a relation or a connective in it; ℝ≥0∞ and ℝ≥0 are names)
  const isFact = type => /[=≠≤≥<>↔∧∨¬∃∀∈∉⊆]|\bTrue\b|\bFalse\b/.test(String(type).replace(/ℝ≥0∞?/g, ''))
  const leanText = m => m.replace(/MeasureTheory\.(?:DiscreteMeasure\.|Measure\.)?/g, '').replace(/ProbGame\./g, '').replace(/↑I/g, 'I')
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
    if (clean !== shown) return null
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
    [/Did not find an occurrence of the pattern[\s\S]*in the target expression[\s\S]*(\bdo(?:_rand)?\b|\bfun\b|∑)/,
      'rw rewrites only parts without a bound name (the x in fun x => …, ∑ x, …, let x ← P). So rw may not see a part that stands there, such as !!x. simp_rw can rewrite there.',
      'rw schreibt nur Teile ohne gebundenen Namen um (das x in fun x => …, ∑ x, …, let x ← P). Deshalb sieht rw einen Teil nicht, auch wenn er dasteht, etwa !!x. simp_rw kann dort umschreiben.'],
    [/Did not find an occurrence of the pattern/, 'The left side of the rule does not occur in the goal as it stands.',
      'Die linke Seite der Regel kommt im Ziel so nicht vor.'],
    [/motive is not type correct/, 'rw cannot rewrite here; try simp only.', 'rw kann hier nicht umschreiben; versuche simp only.'],
    [/simp made no progress/, 'simp found nothing to rewrite.', 'simp hat nichts gefunden, was es umschreiben kann.'],
    [/could not unify the conclusion of `@funext`/, 'funext needs a goal g = h between functions (first congr?).', 'funext braucht ein Ziel g = h zwischen Funktionen (vorher congr?).'],
    [/must not contain free variables/, 'decide computes only statements without variables: split the variables first, with cases.', 'decide rechnet nur Aussagen ohne Variablen aus: Teile die Variablen erst auf, mit cases.'],
    [/Tactic `decide` proved that the proposition/, 'The statement is false, at least in one case.', 'Die Aussage ist falsch, mindestens in einem Fall.'],
    [/abortTactic/, 'A tactic after <;> failed on one of the goals: for example rfl on a goal that is not true by computing alone (is a cases missing?).', 'Eine Taktik nach <;> ist an einem der Ziele gescheitert: zum Beispiel rfl an einem Ziel, das nicht schon durch Ausrechnen stimmt (fehlt ein cases?).'],
    [/Tactic `rfl` failed/, 'The two sides are not the same, not even after computing.', 'Die beiden Seiten sind nicht gleich, auch nicht nach Ausrechnen.'],
    [/[Nn]o goals/, 'There is no goal left.', 'Es ist kein Ziel mehr übrig.'],
    [/Unknown (identifier|constant)/, 'Lean does not know this name.', 'Diesen Namen kennt Lean nicht.'],
    [/^(Lean cannot be reached|Lean ist nicht erreichbar)/, 'Lean cannot be reached just now (perhaps it is restarting). Send the line again in a moment.', 'Lean ist gerade nicht erreichbar (vielleicht startet es neu). Schick die Zeile gleich noch einmal.'],
    [/unexpected token|expected/, 'Lean cannot read this line: a typo?', 'Lean kann diese Zeile nicht lesen: ein Tippfehler?'],
  ]
  const advice = m => { const a = ADVICE.find(([r]) => r.test(m)); return a ? (LANG === 'de' ? a[2] : a[1]) : '' }
  Object.assign(DE, { 'What Lean says': 'Was Lean sagt', 'Rows and masses': 'Zeilen und Massen' })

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
      this.statement = root.dataset.proof; this.lemma = root.dataset.lemma
      // what this level may use, and what is new in it (ProbGame/Level.lean: from the levels before it)
      const names = a => { try { return new Set(JSON.parse(root.dataset[a] ?? '[]')) } catch { return new Set() } }
      this.root = root; this.group = root.dataset.group; this.world = root.dataset.world; this.inventory = names('inventory'); this.newHere = names('new')
      // (the theorems of this level only, if the level names them: the tactics: see available, the
      // theorems not needed here are left out, to keep the inventory short and to show the way)
      this.uses = root.dataset.uses ? new Set(root.dataset.uses.split(',').map(x => x.trim()).filter(Boolean)) : null
      // (`-rfl` in `uses`: the level takes this tactic away, so that the player rewrites)
      this.without = new Set([...(this.uses ?? [])].filter(x => /^-./.test(x)).map(x => x.slice(1)))
      this.context = root.dataset.proofContext ?? ''
      this.key = level.key + ':proof'
      this.lines = []
      try { this.lines = JSON.parse(localStorage.getItem(this.key) ?? '[]') } catch {}
      // Gaps: a part of the statement marked ⟦…⟧ is open; the player fills it first and then proves the
      // statement as filled. A wrong filling is no stop: its proof just never comes to an end.
      this.template = this.statement; this.levelRoot = root
      this.gapCount = (this.template.match(/⟦[^⟧]*⟧/g) ?? []).length
      this.fill = []
      try { this.fill = JSON.parse(localStorage.getItem(this.key + ':gaps') ?? '[]').slice(0, this.gapCount) } catch {}
      this.statement = this.filledStatement()
      this.goals = null; this.error = ''; this.busy = false; this.session = null; this.picked = null
      this.box = el('section', 'pg-proof')
      this.box.hidden = true
      this.texts = [...root.querySelectorAll(':scope > .pg-text > .pg-proof-text, :scope .pg-proof-text')]
      for (const t of this.texts) {
        // a paragraph that begins with “Tip.” is folded
        t.querySelectorAll('p').forEach(p => {
          const first = p.firstElementChild
          if (first && p.textContent.trimStart().startsWith(first.textContent) && /^(Tip|Tipp)\.$/.test(first.textContent.trim())) {
            const d = el('details', 'pg-tip'), s = el('summary', '', first.textContent.replace('.', ''))
            first.remove(); p.before(d); d.append(s, p)
          }
        })
      }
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
      const of = x => x.slice(1, -1).split('‖')[1].split(',').map(c => c.trim()).filter(Boolean)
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
        const h = [...this.levelRoot.querySelectorAll('.pg-hint')].find(h => h.dataset.at === `wrong:${f}`)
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
      if (this.done) return 'goals accomplished 🎉'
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
      for (const e of document.querySelectorAll('[data-uses]')) for (const x of e.dataset.uses.split(',')) if (tactics.includes(x.trim())) s.add(x.trim())
      const esc = t => t.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')
      for (const e of document.querySelectorAll('[data-tactic]'))
        for (const t of tactics) if (t === '<;>' ? e.dataset.tactic.includes(t) : new RegExp(`(?<![\\w.'])${esc(t)}(?![\\w.'])`).test(e.dataset.tactic)) s.add(t)
      return this._worldTactics = s.size ? s : null
    }
    // where an item comes in: world 0 has an inventory of its own (`w0`), the other worlds share one (`at`)
    get worldB() { return this.group === 'bool' }

    // shown once the board is solved
    update() {
      const show = this.level.solved
      if (show && this.box.hidden) { this.box.hidden = false; this.render() }
      else if (!show) this.box.hidden = true
      // Lean is asked only for the level shown
      if (show && !this.started && !this.root.hidden) { this.started = true; this.begin() }
      else if (show && this.session && !this.busy && !this.root.hidden && this.typesAt !== typesOn()) this.begin()
    }
    focus() { this.box.scrollIntoView({ behavior: 'smooth', block: 'start' }); setTimeout(() => this.input?.focus({ preventScroll: true }), 400) }

    // (Lean on the server restarts now and then, e.g. when the game is deployed: for some seconds the
    // answer is no JSON, or none; then ask again, for about 20 seconds)
    async post(path, body) {
      let last = ''
      for (let k = 0; k < 10; k++) {
        if (k) await new Promise(res => setTimeout(res, 2000))
        try {
          const r = await fetch(BACKEND.replace(/\/$/, '') + path, { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify(body) })
          if (r.status < 500) { const t = await r.text(); try { return JSON.parse(t) } catch { last = `HTTP ${r.status}` } }
          else last = `HTTP ${r.status}`
        } catch (e) { last = String(e) }
      }
      throw new Error(last)
    }
    async begin() {
      if (!BACKEND || this.gapsOpen) { this.render(); return }
      this.busy = true; this.render()
      try {
        const r = await this.post('/start', { context: this.context, statement: leanStatement(this.statement) })
        // (a gap filled with something of a wrong type: Lean cannot even read the statement)
        if (r.error?.kind === 'statement' && this.gapCount) { this.error = 'the statement: ' + r.error.message; this.goals = null }
        else if (r.error) { this.error = r.error.message; this.goals = null }
        else { this.session = r.session; this.typesAt = typesOn(); this.goals = r.state.goals.map(cleanGoal); await this.check(this.lines, true) }
      } catch (e) { this.error = tr('Lean cannot be reached: {e}', { e: String(e) }) }
      this.busy = false; this.render()
    }
    // the rules of the game's simp in this level (see SIMP_ITEMS)
    simpRules() { return [...simpRulesOf(this.inventory, this.newHere), ...(SIMP_PICK.has(this.world) ? SIMP_PICK_ALWAYS : [])] }
    // (the list of simp in such a world: the facts of the goal, forwards and backwards, and the theorems
    // at hand that are not simp's own rules)
    // the first line whose simp [a, b] has a rule that simp did not use (Lean's `Try this: simp only [...]`
    // after the line), with those rules; null when there is none
    unusedPicks(lines, steps) {
      if (!SIMP_PICK.has(this.world)) return null
      const norm = x => x.replace(/\s+/g, '')
      for (const [k, line] of lines.entries()) {
        const m = /^\s*simp\s*\[(.*)\]\s*$/.exec(line)
        if (!m) continue
        const picks = m[1].split(',').map(x => x.trim()).filter(Boolean)
        const info = (steps[k + 1]?.infos ?? []).map(t => /simp only \[([^\]]*)\]/.exec(t)).find(Boolean)
        const used = new Set(info ? info[1].split(',').map(norm) : [])
        const unused = picks.filter(p => !used.has(norm(p)))
        if (unused.length) return { line: k, unused }
      }
      return null
    }
    simpCandidates(sigOf) {
      const facts = this.vars().filter(v => isFact(v.type)).flatMap(v => [{ name: v.name, sig: v.type }, { name: `← ${v.name}`, sig: tr('{h}, backwards', { h: v.name }) }])
      const thms = INVENTORY.filter(i => i.kind !== 'tactic' && this.available(i) && !SIMP.has(i.name)).map(i => ({ name: i.name, sig: sigOf(i) }))
      return [...facts, ...thms]
    }
    simpPanel(sigOf) {
      const cands = this.simpCandidates(sigOf), on = new Set(this.simpPick)
      const box = el('div', 'pg-chip-peek pg-simp-pick')
      box.append(el('div', 'pg-simp-pick-head', tr('simp uses its own rules. Which statements does it need besides? Tick them.')))
      for (const c of cands) {
        const r = el('button', 'pg-simp-row' + (on.has(c.name) ? ' pg-on' : '')); r.type = 'button'; r.dataset.pick = c.name
        r.append(el('span', 'pg-simp-box', on.has(c.name) ? '☑' : '☐'), el('span', 'pg-simp-name', c.name), el('code', 'pg-inv-sig', c.sig))
        r.addEventListener('click', () => {
          // (h and ← h: one of them)
          const other = c.name.startsWith('← ') ? c.name.slice(2) : `← ${c.name}`
          this.simpPick = on.has(c.name) ? this.simpPick.filter(x => x !== c.name) : [...this.simpPick.filter(x => x !== other), c.name]
          // (the line as it is now, in the input: Run runs it, as the button below the list)
          const now = new Set(this.simpPick), ns = cands.map(d => d.name).filter(n => now.has(n))
          this.input.value = this.typed = ns.length ? `simp [${ns.join(', ')}]` : 'simp'
          this.render()
        })
        box.append(r)
      }
      const picked = cands.map(c => c.name).filter(n => on.has(n))
      const line = picked.length ? `simp [${picked.join(', ')}]` : 'simp'
      const go = el('button', 'pg-chip pg-simp-go', line); go.type = 'button'
      go.addEventListener('click', () => { this.simpPick = null; this.put(line); this.run() })
      const x = el('button', 'pg-chip-x', '✕'); x.type = 'button'; x.addEventListener('click', () => { this.simpPick = null; this.render() })
      box.append(go, x)
      return box
    }
    // a line as Lean gets it: the game's simp as simp only with its rules
    // (in the worlds where ℝ and ℝ≥0∞ meet, the game normalises after each line: `ENNReal.ofReal ↑p` is
    // written back as the mass `↑p`, one form for one mass; `-norm` in `uses` switches it off)
    get normalises() { return NORM_WORLDS.has(this.world) && !this.without.has('norm') }
    toLean(line) {
      let l = simpToLean(line, this.simpRules())
      // (simp with its list: as simp?, which tells which rules it used; see unusedPicks)
      if (SIMP_PICK.has(this.world)) l = l.replace(/(^|<;>)(\s*)simp only \[/g, '$1$2simp? only [')
      if (!this.normalises || !l.trim()) return l
      const m = /^(\s*(?:·\s*)?)(.*)$/.exec(l)
      return `${m[1]}(${m[2]}) <;> try (repeat rw [← mass_eq_ofReal])`
    }
    // Lean on the proof `lines`: on success they become the proof, else the error is shown
    async check(lines, quiet = false) {
      const sent = lines.map(l => this.toLean(l)).join('\n')
      let r = await this.post('/check', { session: this.session, proof: sent, hovers: true })
      // (Lean on the server has forgotten the proof, after a restart: start it anew and ask once more)
      if (r.error?.kind === 'session') {
        const s = await this.post('/start', { context: this.context, statement: leanStatement(this.statement) })
        if (s.error) { this.error = s.error.message; return false }
        this.session = s.session
        r = await this.post('/check', { session: this.session, proof: sent, hovers: true })
      }
      if (r.error) { this.error = r.error.message; return false }
      // (the goals of the last step with what hovering over their parts shows; see hoverPre)
      this.hoverInfo = r.steps[r.steps.length - 1].hovers ?? null
      const bad = r.steps.flatMap(s => s.diags.filter(d => d.severity === 1).map(d => d.message.text))
      if (bad.length) {
        this.error = /And\.intro/.test(bad[0]) ? tr('constructor splits a goal A ∧ B, and only such a goal.') : bad[0]
        // (restoring saved lines: keep those before the first that fails; step i is the state after line i - 1)
        if (quiet) {
          const i = r.steps.findIndex(st => st.diags.some(d => d.severity === 1)), k = Math.max(1, i < 0 ? r.steps.length : i)
          this.lines = lines.slice(0, k - 1); this.goals = r.steps[k - 1].goals.map(g => cleanGoal(g.goal.text))
          this.states = r.steps.slice(0, k).map(st => st.goals.map(g => cleanGoal(g.goal.text)))
        }
        return false
      }
      // (simp with its list: a ticked rule that simp did not use is refused, so that ticking all is no way)
      const un = this.unusedPicks(lines, r.steps)
      if (un) {
        this.error = tr(un.unused.length > 1 ? 'simp did not need {x}. Leave them out.' : 'simp did not need {x}. Leave it out.', { x: un.unused.join(', ') })
        if (quiet) { const k = un.line; this.lines = lines.slice(0, k); this.goals = r.steps[k].goals.map(g => cleanGoal(g.goal.text)); this.states = r.steps.slice(0, k + 1).map(st => st.goals.map(g => cleanGoal(g.goal.text))) }
        return false
      }
      this.lines = lines; this.error = ''
      this.goals = r.steps[r.steps.length - 1].goals.map(g => cleanGoal(g.goal.text))
      // (the goals after each line, for the steps of the proof: states[0] before the first line)
      this.states = r.steps.map(st => st.goals.map(g => cleanGoal(g.goal.text)))
      if (this.view >= this.states.length - 1) this.view = null
      try { localStorage.setItem(this.key, JSON.stringify(lines)) } catch {}
      if (r.completed && !this.proved) {
        try { localStorage.setItem(this.key + 'd', '1') } catch {}
        this.onChange?.()
      }
      this.done = r.completed
      return true
    }

    // the game's rules for a line: only tactics and theorems of the inventory
    refuse(line) {
      const local = new Set((this.goals ?? []).join('\n').split('\n').flatMap(l => (/^([^⊢:][^:]*?) :/.exec(l.trim())?.[1] ?? '').split(/\s+/)).filter(Boolean))
      if (/sorry|\?|DiscreteMeasure|MeasureTheory|ProbGame\./.test(line)) return tr('{x} is not in your inventory.', { x: line })
      const parts = line.split('<;>')
      if (parts.length > 1 && !this.available(INVENTORY.find(i => i.name === '<;>'))) return tr('This tactic is not in your inventory: {x}', { x: '<;>' })
      for (let t of parts) {
        t = t.trim()
        const tac = TACTIC_HEAD().exec(t)?.[1]
        const item = INVENTORY.find(i => i.name === tac)
        if (!item || !this.available(item)) return tr('This tactic is not in your inventory: {x}', { x: t.split(/\s/)[0] || t })
        // the rules: in brackets, or the term of `have h := rule args`
        const inside = tac === 'have' ? /:=(.*)$/.exec(t)?.[1]?.trim().split(/\s+/)[0] : tac === 'apply' || tac === 'exact' ? t.slice(5).trim().split(/\s+/)[0] : /\[(.*)\]/.exec(t)?.[1]
        if ((tac === 'rw' || tac === 'simp_rw' || tac === 'simp only') && inside === undefined) return tr('This tactic is not in your inventory: {x}', { x: t })
        // each rule: its name is in the inventory (or a hypothesis of the goal, as ih), and so are the
        // names in its arguments
        for (const arg of (inside ?? '').split(',').map(a => a.replace('←', '').trim()).filter(Boolean)) {
          const ids = arg.match(/[A-Za-z_][\w.']*/g) ?? []
          for (const [k, id] of ids.entries()) {
            const it = INVENTORY.find(i => i.name === id)
            if (it && it.kind !== 'tactic' && !this.available(it)) return tr('{x} is not unlocked yet.', { x: id })
            // (`x.toNat` with a local x is the player's own: the name before the first dot counts)
            if (!it && !local.has(id) && !local.has(id.split('.')[0]) && id !== '_' && (k === 0 || /[._]/.test(id))) return tr('{x} is not in your inventory.', { x: id })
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
      pop.append(el('div', 'pg-gap-pop-head', tr('What belongs in the gap ▢?')), row,
        el('div', 'pg-gap-pop-note', tr('Then you prove the statement as you filled it: if it is wrong, the proof will not come to an end.')))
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
      this.simpPick = null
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
      if (no) { this.error = no; this.failed = line; this.typed = ''; this.render(); return }
      this.busy = true; this.render()
      let ok = false
      try { ok = await this.check([...this.lines, line]); if (!ok) this.failed = line; this.typed = '' } catch (e) { this.error = tr('Lean cannot be reached: {e}', { e: String(e) }) }
      this.busy = false; this.render(); this.input?.focus({ preventScroll: true }); this.reveal()
      // (a tip that comes in between, after a line with this tactic: `:::hint (anchor := "after:cases")`)
      if (ok) this.onLine?.(line)
    }
    async back() {
      if (!this.lines.length && this.fill.length) return this.reopen(this.fill.length - 1)
      if (this.busy || !this.lines.length) return
      this.busy = true; this.render()
      await this.check(this.lines.slice(0, -1)); this.done = false
      this.busy = false; this.render()
    }
    // the proof from line k on removed (✕ at the line), and the input empty
    async cut(k) {
      if (this.busy || k < 1 || k > this.lines.length) return
      this.busy = true; this.error = ''; this.failed = null; this.choice = null; this.view = null; this.typed = ''; this.render()
      try { await this.check(this.lines.slice(0, k - 1)) } catch (e) { this.error = tr('Lean cannot be reached: {e}', { e: String(e) }) }
      this.done = false
      this.busy = false; this.render(); this.input?.focus({ preventScroll: true }); this.reveal()
    }
    atStart() { return !this.lines.length && !this.error && !this.failed && !this.done }
    // (the goals now and the input in view, below the steps that grow)
    reveal() {
      if (STAGE) { const m = this.box.querySelector('.pg-proof-scroll'); if (m) m.scrollTop = this.atStart() ? 0 : m.scrollHeight; return }
      const to = this.input?.isConnected ? this.input.closest('.pg-proof-input') : this.box.querySelector('.pg-proof-done')
      to?.scrollIntoView({ block: 'nearest' })
    }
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
      try { await this.check([]) } catch (e) { this.error = tr('Lean cannot be reached: {e}', { e: String(e) }) }
      this.done = false
      this.busy = false; this.render(); this.input?.focus({ preventScroll: true })
    }
    // the names in the goal now, with their types (`x y : Bool` gives x and y)
    vars() {
      const out = []
      for (const l of String(this.goals?.[0] ?? '').split('\n')) {
        if (/^\s*⊢/.test(l)) break
        const m = /^\s*([^:⊢]+?)\s*:\s*(.+)$/.exec(l)
        if (m && !/^case\b/.test(l)) for (const n of m[1].split(/\s+/)) if (n) out.push({ name: n, type: m[2].trim() })
      }
      return out
    }
    // a name not yet taken in the goal
    fresh(...want) { const taken = new Set(this.vars().map(v => v.name)); return want.find(n => !taken.has(n)) ?? want[0] + '₁' }
    // a line put together by taps, into the input (it runs with Run or Enter, as a typed one):
    // after `t <;>` it goes on that line, else it takes the place of what is there
    // (`base`: the line before the tap, `cases f true <;> `, kept over a choice in two steps)
    put(text, base) {
      const v = (this.input?.value ?? '')
      this.choice = null
      this.input.value = this.typed = (base ?? (/<;>\s*$/.test(v) ? v.replace(/\s*$/, ' ') : '')) + text
      this.render(); this.input?.focus({ preventScroll: true })
      // (a tactic that needs nothing more, rfl, decide, ring, simp, push_cast: it runs right away)
      if (/^(rfl|decide|ring|simp|push_cast)$/.test(text)) this.run()
    }
    // (a tactic with nothing to work on here: said so, nothing in the input)
    nothing(text) { this.choice = null; this.error = text; this.render() }
    // a tapped tactic into the input: whole when it needs nothing more, with a choice when it needs a
    // name (cases x or cases y), else its start (rw [, apply …) for the rules to come
    tapTactic(it) {
      const v = this.input?.value ?? ''
      // (several: a bubble at the chip with what to choose, `x` `y`; one: no question)
      const ask = (options, label = o => o) => { if (options.length === 1) return this.put(options[0]); this.choice = { from: it.name, options: options.map(o => ({ text: o, label: label(o) })) }; this.render() }
      switch (it.name) {
        case '<;>': this.input.value = this.typed = v.replace(/\s*$/, '') + ' <;> '; this.choice = null; this.render(); this.input.focus({ preventScroll: true }); return
        case 'cases': {
          const vs = this.vars(), b = vs.filter(x => /^(Bool|ℕ|Nat)$/.test(x.type))
          const pick = (b.length ? b : vs.filter(x => !/[→:]/.test(x.type) || /=/.test(x.type))).map(x => `cases ${x.name}`)
          // (a map f : Bool → …: its value at a point is a Bool too, `cases f true`; first f, then the point)
          const fs = vs.filter(x => /^Bool → Bool$/.test(x.type)).map(x => ({ text: `cases ${x.name}`, label: x.name,
            next: ['true', 'false'].map(v => ({ text: `cases ${x.name} ${v}`, label: v })) }))
          if (fs.length) { this.choice = { from: it.name, options: [...pick.map(o => ({ text: o, label: o.replace(/^cases /, '') })), ...fs] }; return this.render() }
          return pick.length ? ask(pick, o => o.replace(/^cases /, '')) : this.nothing(tr('No variable in this goal to split with cases.'))
        }
        case "induction'": {
          const ns = this.vars().filter(x => /^(ℕ|Nat)$/.test(x.type)).map(x => `induction' ${x.name} with ${x.name} ih`)
          return ns.length ? ask(ns, o => o.split(' ')[1]) : this.nothing(tr('No natural number in this goal for induction.'))
        }
        case 'decide': return this.put('decide')
        case 'revert': {
          // (all the names of the goal, in their order: the player may take some away)
          const ns = this.vars().map(x => x.name).filter(n => !/^inst/.test(n) && !/†/.test(n))
          return ns.length ? this.put(`revert ${ns.join(' ')}`) : this.nothing(tr('No variable in this goal to revert.'))
        }
        case 'funext': return this.put(`funext ${this.fresh('x', 'y', 'z', 'b')}`)
        case 'ext': return this.put(`ext ${this.fresh('x', 'b', 'y')}`)
        case 'exact': return this.put('exact ')
        case 'intro': return this.put(`intro ${this.fresh('h', 'h2', 'h3')}`)
        case 'have': return this.put(`have ${this.fresh('h2', 'h3', 'h4')} := `)
        case 'rw': return this.put('rw [')
        case 'simp only': return this.put('simp only [')
        case 'simp_rw': return this.put('simp_rw [')
        case 'norm_num': return this.put('norm_num')
        case 'simp':
          if (SIMP_PICK.has(this.world)) {
            this.choice = null; this.simpPick = this.simpPick ? null : []
            this.input.value = this.typed = this.simpPick ? 'simp' : ''
            return this.render()
          }
          return this.put('simp')
        case 'apply': case 'exists': return this.put(it.name + ' ')
        default: return this.put(it.insert.trim())
      }
    }
    // A tapped rule. In open brackets (rw [, simp only [, norm_num [): right after [ or ←, after a comma
    // with a space, after a space (␣: an argument of the rule before) right there, else as the next rule
    // with a comma. After apply, exact or have: there, or as an argument. After rw [a]: into its brackets.
    // Else it starts a line: with which tactic, the player chooses (a bubble at the rule: rw, simp_rw,
    // apply, exact, those of the inventory), since that is what is to be learnt; with rw alone, rw [rule].
    // (the distributions a theorem with a distribution as its first argument can be about: those of the
    // context, P, and the coins of the goal, (coin p); Lean cannot guess it from `1` in `rw [← mass_total]`)
    measures() {
      const goal = String(this.goals?.[0] ?? ''), i = goal.indexOf('⊢')
      const vs = this.vars().filter(x => /^(Measure|DiscreteMeasure)\b/.test(x.type)).map(x => x.name)
      const cs = [...(i < 0 ? '' : goal.slice(i)).matchAll(/\bBer (\w+|\([^()]*\))/g)].map(m => `(Ber ${m[1]})`)
      return [...new Set([...vs, ...cs])]
    }
    tapRule(it) {
      const v = this.input?.value ?? '', n = it.name, t = v.replace(/\s+$/, '')
      this.choice = null
      // (a theorem about a distribution, `measure: true`: the name alone, or with one of them)
      const ms = it.measure ? this.measures() : [], names = [n, ...ms.map(m => `${n} ${m}`)]
      const set = make => {
        if (names.length > 1) { this.choice = { from: n, options: names.map(x => ({ label: x, text: make(x), set: true })) }; return this.render() }
        this.input.value = this.typed = make(n); this.render()
      }
      if (/\[[^\]]*$/.test(v)) {
        if (/[\[←]$/.test(t)) return set(x => t + (t.endsWith('←') ? ' ' : '') + x)
        if (/,$/.test(t)) return set(x => t + ' ' + x)
        if (/ $/.test(v)) return set(x => v + x)
        return set(x => t + ', ' + x)
      }
      // (after `t <;>`: the tactic that follows it counts, as at the start of a line)
      const seg = t.replace(/^.*<;>\s*/, '')
      if (/^(apply|exact)$/.test(seg)) return set(x => `${t} ${x}`)
      if (/^(norm_num|simp)$/.test(seg)) return this.put(`${t} [${n}]`, '')
      if (/\[[^\]]*\S[^\]]*\]$/.test(t)) return set(x => t.replace(/\s*\]$/, `, ${x}]`))
      if (/:=$/.test(t) || /^exists$/.test(seg) || /^(apply|exact|have|exists)\b/.test(seg)) return set(x => t + ' ' + x)
      // (simp [rule]: here, since a tapped simp runs right away; not where simp asks for its list)
      const ways = [['rw', x => `rw [${x}]`], ['simp_rw', x => `simp_rw [${x}]`], ...(SIMP_PICK.has(this.world) ? [] : [['simp', x => `simp [${x}]`]]), ['apply', x => `apply ${x}`], ['exact', x => `exact ${x}`]]
        .filter(([k]) => { const i = INVENTORY.find(x => x.name === k); return i && this.available(i) })
      // (rw at an assumption of the goal, `rw [prob_bool] at h`: one way for each named assumption that
      // is a statement, not a thing such as `P : Measure Bool`)
      if (ways.some(([k]) => k === 'rw')) {
        const facts = this.vars().filter(v => /^[A-Za-z]\w*'?$/.test(v.name) && /[=≠≤<≥>↔∧∨¬]|^IsProbabilityMeasure\b/.test(v.type))
        ways.splice(1, 0, ...facts.map(f => [`rw at ${f.name}`, x => `rw [${x}] at ${f.name}`]))
      }
      // (first the tactic, then, for a theorem about a distribution, which one)
      const opt = ([label, make]) => names.length > 1 ? { label, next: names.map(x => ({ label: x, text: make(x) })) } : { label, text: make(n) }
      if (ways.length > 1) { this.choice = { from: n, options: ways.map(opt) }; return this.render() }
      const o = opt(ways[0] ?? ['rw', x => `rw [${x}]`])
      if (o.next) { this.choice = { from: n, options: o.next }; return this.render() }
      this.put(o.text)
    }

    // the choice of a tapped theorem or fact, right at it: rw, apply, exact, …
    choicePop() {
      const pop = el('span', 'pg-chip-pop')
      for (const o of this.choice.options) {
        const c = el('button', 'pg-chip pg-chip-choice', o.label); c.type = 'button'; c.title = o.text
        // (an option with a second choice: `f`, then `true` or `false`)
        onTap(c, () => {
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
      const x = el('button', 'pg-chip-x', '✕'); x.type = 'button'; x.addEventListener('click', () => { this.choice = null; this.render() })
      pop.append(x)
      return pop
    }

    // A name into the input: after a word with a space (rw [mass_not P false]), after [ or ← right away.
    putTerm(t) {
      const v = this.input?.value ?? '', r = v.replace(/\s+$/, '')
      this.choice = null
      const set = x => { this.input.value = this.typed = x; this.render() }
      // ← (backwards, in rw): before the next rule
      if (t === '←') {
        if (!r) return set('rw [← ')
        if (/\[[^\]]*$/.test(v)) return set(/[\[,]$/.test(r) ? r + (r.endsWith(',') ? ' ' : '') + '← ' : r + ', ← ')
        if (/\]$/.test(r)) return set(r.replace(/\s*\]$/, ', ← '))
        return
      }
      if (t === ' ') return set(r + ' ')
      set(/(^|[\[(]|←)$/.test(r) ? r + (r.endsWith('←') ? ' ' : '') + t : /,$/.test(r) ? r + ' ' + t : r + ' ' + t)
    }
    // the last word (or sign) of the input away
    erase() {
      const v = (this.input?.value ?? '').replace(/\s+$/, '')
      this.choice = null
      this.input.value = this.typed = v.replace(/(<;>|[\w.'₀-₉!?]+|.)$/u, '').replace(/\s+$/, v.endsWith(' ') ? ' ' : '')
      this.render()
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
      const names = [...new Set(this.vars().map(v => v.name).filter(n => !/^inst/.test(n) && !/†/.test(n)))]
      // (true and false only where the goal is about Bool: a coin, a map on Bool, …)
      const bool = /\b(Bool|true|false|Ber)\b/.test(String(this.goals?.[0] ?? this.statement ?? ''))
      // (in the real numbers: the numbers of the goal and ×, for a factor as in linear_combination 2 * h)
      const goal = String(this.goals?.[0] ?? this.statement ?? '')
      const nums = /ℝ/.test(goal) ? [...new Set(goal.match(/(?<![\w₀-₉.])\d+(?![\w₀-₉])/g) ?? [])].slice(0, 4) : []
      // (a name of a fact, a hypothesis as h : P true = Q true, is used as a theorem of the inventory:
      // at the start of a line it asks with which tactic; a name of a thing, P or true, goes in as it is)
      const facts = new Set(this.vars().filter(v => isFact(v.type)).map(v => v.name))
      for (const n of [...names, ...(bool ? ['true', 'false'] : []), ...nums, ...(nums.length ? ['*'] : [])]) {
        if (!facts.has(n)) { key(n, n, () => this.putTerm(n), ' pg-key-name'); continue }
        key(n, n, () => this.tapRule({ name: n }), ' pg-key-name pg-key-fact')
        if (this.choice?.from === n) box.append(this.choicePop())
      }
      key('←', tr('backwards (in rw)'), () => this.putTerm('←'), ' pg-key-name pg-key-back')
      key('␣', tr('a space: what comes next is an argument'), () => this.putTerm(' '), ' pg-key-name')
      key('⌫', tr('Delete the last word'), () => this.erase(), ' pg-key-op')
      key('✕', tr('Clear the input'), () => { this.choice = null; this.input.value = this.typed = ''; this.render() }, ' pg-key-op')
      // (the keyboard: on a touch screen only; elsewhere one types anyway)
      if (TOUCH()) key('⌨', tr(KEYBOARD ? 'No keyboard' : 'Keyboard'), () => { KEYBOARD = !KEYBOARD; this.render(); if (KEYBOARD) this.input?.focus() }, ' pg-key-op' + (KEYBOARD ? ' pg-on' : ''))
      return box
    }

    render() {
      if (HOVER && this.box.contains(HOVER.chip)) hoverHide()
      if (this.box.hidden) return
      const head = el('h3', 'pg-proof-head', tr('Proof'))
      const stmt = el('pre', 'pg-proof-statement', `${this.lemma ? theoremHead(this.lemma) : 'example'} `)
      // (the gaps: filled ones marked, the one to fill now ringed; a tap on a filled one opens it again)
      let gi = 0
      // (the words of the statement that a tip points at, `:::hint (anchor := "word:DiscreteMeasure")`)
      const words = [...(this.levelRoot?.querySelectorAll(':scope > .pg-text > .pg-hint') ?? [])].map(h => h.dataset.at).filter(a => a?.startsWith('word:')).map(a => a.slice(5))
      const plain = part => {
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
      // (in the stage: the statement first, the heading Proof under it, over the lines)
      const parts = STAGE ? [stmt] : [head, ...this.texts, stmt]
      if (this.gapCount && !this.gapsOpen) {
        const again = el('button', 'pg-tool pg-gap-again', '✎ ' + tr('Fill the gaps anew')); again.type = 'button'; again.disabled = this.busy
        again.addEventListener('click', () => this.reopen(0))
        // (a wrong filling with a sentence of its own: said at once, in red, under the statement)
        const w = this.wrongHint()
        if (w) { const box = el('div', 'pg-quiz-warn pg-gap-wrong'); box.append(...[...w.children].map(c => c.cloneNode(true))); parts.push(box) }
        parts.push(again)
      } else if (this.gapsOpen && this.gapChoices) parts.push(this.gapPop())
      else if (this.gapsOpen) parts.push(el('div', 'pg-info pg-gap-info', tr('What belongs in the gap ▢? Put it together below and take it with Run. Then you prove the statement as you filled it: if it is wrong, the proof will not come to an end.')))
      // (the board's solution is not repeated here: the Board tab at the top shows it)
      const sol = null
      if (!BACKEND) {
        parts.push(el('div', 'pg-info pg-warn', tr('The proof needs Lean: open the game with ?backend=… (the address of a bridge).')))
        if (sol) parts.push(sol)
        if (STAGE) parts.push(head)
        if (STAGE) { const main = el('div', 'pg-proof-main'); main.append(...parts); this.box.replaceChildren(main) } else this.box.replaceChildren(...parts)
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
      // (on the stage the other goals come below the input: the line works on the one above it)
      const later = el('div', 'pg-goals pg-goals-later')
      if (this.done) goals.append(el('div', 'pg-proof-done', 'goals accomplished 🎉' + (this.lemma ? ' ' + tr(this.lemma.includes(',') ? 'Your lemmas {x} are now in your inventory.' : 'Your lemma {x} is now in your inventory.', { x: this.lemma }) : '')))
      // (once proved: a closing text, `::::hint (anchor := "solved")` in the level, as the end of the game)
      if (this.done) for (const h of this.root.querySelectorAll(':scope > .pg-text > .pg-hint[data-at="solved"]')) {
        const end = el('div', 'pg-quiz-why pg-proof-end'); end.append(...[...h.children].map(c => c.cloneNode(true))); goals.append(end)
      }
      if (this.done && STAGE) {
        const next = el('button', 'pg-next', tr('Next ›')); next.type = 'button'
        next.addEventListener('click', () => this.level.onNextLevel?.())
        goals.append(next)
      }
      else if (this.goals) this.goals.forEach((g, i) => {
        // the goal now; the others folded, one line each
        const box = el(i ? 'details' : 'div', 'pg-goal' + (i ? ' pg-goal-later' : this.goals.length > 1 ? ' pg-goal-now' : ''))
        if (this.goals.length > 1) box.append(el(i ? 'summary' : 'div', 'pg-goal-no', i ? tr('goal {i} of {n}', { i: i + 1, n: this.goals.length }) : tr('goal 1 of {n}: the next line works on this one', { n: this.goals.length })))
        box.append(hoverPre(g, this.hoverInfo, i) ?? el('pre', '', leanText(g)))
        ;(i && STAGE ? later : goals).append(box)
      })
      if (this.busy) goals.append(el('div', 'pg-info', tr('Lean is thinking …')))
      // an error: our sentence, and Lean's message (folded when there is a sentence)
      const err = el('div', 'pg-proof-error')
      err.hidden = !this.error
      if (this.error && this.failed) err.append(el('code', 'pg-proof-failed', this.failed))
      if (this.error) {
        const msg = leanText(this.error), say = advice(msg)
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
      this.input.placeholder = this.gapsOpen ? (this.gapChoices ? tr('what goes into ▢: choose it above') : tr('what goes into ▢, e.g. p')) : this.worldB ? tr('a tactic, e.g. rfl') : tr('a tactic, e.g. rw [Ber_true]')
      this.input.value = this.typed ?? ''
      // (on a phone: no keyboard, unless asked for with ⌨)
      if (TOUCH() && !KEYBOARD) { this.input.readOnly = true; this.input.inputMode = 'none' }
      // (the abbreviations of Lean's editors: \l becomes ←, once a space, a bracket or a comma follows)
      const grow = () => { const i = this.input; if (!i.offsetParent) return; i.style.height = 'auto'; i.style.height = `${i.scrollHeight + i.offsetHeight - i.clientHeight}px` }
      this.input.addEventListener('input', () => {
        const i = this.input
        // (a line break, pasted: a space; a tactic is one line)
        if (/\n/.test(i.value)) { const at = i.selectionStart; i.value = i.value.replace(/\r?\n/g, ' '); i.setSelectionRange(at, at) }
        const at = i.selectionStart ?? i.value.length, before = i.value.slice(0, at), now = unabbrev(before, false)
        if (now !== before) { i.value = now + i.value.slice(at); i.setSelectionRange(now.length, now.length) }
        this.typed = i.value
        grow()
      })
      requestAnimationFrame(grow); this.growInput = grow
      this.input.addEventListener('keydown', e => { if (e.key === 'Enter') { e.preventDefault(); this.run() } })
      const run = el('button', 'pg-check', tr('Run')); run.type = 'button'; run.disabled = this.busy || this.done
      run.addEventListener('click', () => this.run())
      row.append(this.input, run)
      const tools = el('div', 'pg-tools')
      const back = el('button', 'pg-tool', '↶ ' + tr('Remove the last line')); back.type = 'button'; back.disabled = this.busy || !this.lines.length
      back.addEventListener('click', () => this.back())
      const again = el('button', 'pg-tool', '⟲ ' + tr('Start over')); again.type = 'button'; again.disabled = this.busy || !this.lines.length
      again.addEventListener('click', () => this.restart())
      tools.append(back, again)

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
      const sigOf = item => item.sig || ''
      // (a theorem: its whole statement in Lean, as Lean prints it; a tactic: how it is written)
      // (but where Lean states a monad law for every monad m, as the core of Lean does, the game's own form)
      const fullOf = item => (LEAN_SIGS[item.name] && !/>>=|<\$>|Monad m/.test(LEAN_SIGS[item.name]) && LEAN_SIGS[item.name]) || sigOf(item)
      const simpOn = this.available(INVENTORY.find(i => i.name === 'simp')), isSimp = item => simpOn && SIMP.has(item.name)
      const textOf0 = item => this.worldB && item.enb ? (LANG === 'de' ? item.deb : item.enb) : (LANG === 'de' ? item.de : item.en)
      const textOf = item => (textOf0(item) ?? '') + (isSimp(item) ? ' ' + tr('simp: the simplifier uses it by itself.') : '')
      for (const [kind, title] of [['tactic', tr('Tactics')], ['rule', tr('Theorems')]]) {
        const group = el('div', 'pg-inv-group')
        group.append(el('span', 'pg-inv-title', title + ':'))
        // (in alphabetical order: in a large inventory one finds things)
        for (const item of INVENTORY.filter(i => (kind === 'tactic' ? i.kind === 'tactic' : i.kind !== 'tactic') && this.available(i)).sort((x, y) => x.name.localeCompare(y.name, 'en'))) {
          const b = el('button', 'pg-chip' + (item.kind === 'lemma' ? ' pg-chip-lemma' : '') + (isSimp(item) ? ' pg-chip-simp' : '') + (this.isNew(item) ? ' pg-chip-new' : '') + (this.busy || this.done ? ' pg-chip-off' : '') + (this.peek === item.name ? ' pg-chip-on' : ''), item.name)
          b.type = 'button'; b.dataset.item = item.name
          // (a mouse: on hover what it says, as the long press on a phone shows it, in a box over the page)
          b.addEventListener('pointerenter', e => { if (e.pointerType === 'mouse') hoverShow(b, fullOf(item), textOf(item)) })
          b.addEventListener('pointerleave', hoverHide)
          // a long press shows what it says (a phone has no hover); a tap puts it into the input
          let timer = null
          const stop = () => { clearTimeout(timer); timer = null }
          b.addEventListener('pointerdown', () => { stop(); timer = setTimeout(() => { timer = null; this.pressed = true; this.peek = this.peek === item.name ? null : item.name; this.render() }, 450) })
          for (const ev of ['pointerup', 'pointerleave', 'pointercancel']) b.addEventListener(ev, stop)
          b.addEventListener('contextmenu', e => e.preventDefault())
          b.addEventListener('click', () => {
            if (this.pressed) { this.pressed = false; return }
            if (this.gapsOpen) return this.gapFirst()
            if (!this.busy && !this.done) (item.kind === 'tactic' ? this.tapTactic(item) : this.tapRule(item))
          })
          if (sigs) { const r = el('div', 'pg-inv-row'); r.append(b, el('code', 'pg-inv-sig', sigOf(item))); group.append(r) } else group.append(b)
          if (this.peek === item.name) {
            const pk = el('div', 'pg-chip-peek')
            pk.append(el('code', 'pg-inv-sig', fullOf(item)), el('div', '', textOf(item) ?? ''))
            const x = el('button', 'pg-chip-x', '✕'); x.type = 'button'; x.addEventListener('click', () => { this.peek = null; this.render() })
            pk.append(x)
            group.append(pk)
          }
          // its choice, right at it: x or y
          // (above the item, so that the box of its statement, below it on hover, covers nothing)
          if (this.choice?.from === item.name && !this.done) {
            const pop = this.choicePop(); pop.classList.add('pg-chip-pop-above'); group.append(pop)
            requestAnimationFrame(() => {
              pop.style.left = `${Math.max(0, Math.min(b.offsetLeft, group.clientWidth - pop.offsetWidth))}px`
              pop.style.top = `${b.offsetTop - pop.offsetHeight - 4}px`; pop.style.visibility = 'visible'
            })
          }
        }
        inv.append(group)
      }
      parts.push(...(STAGE ? [head] : []), hist, goals, err)
      // (simp in a world where it asks: the list to tick, wide, above the input; on a phone below the
      // input, in the place of the keys and the inventory, where the tap was)
      const pick = this.simpPick && !this.done && !this.busy ? this.simpPanel(sigOf) : null
      if (pick && !(STAGE && PHONE())) parts.push(pick)
      const below = STAGE && PHONE()
      if (!this.done && !below) parts.push(row)
      if (!STAGE) parts.push(tools)
      // the board's solution below what to do (the statement, the goals, the input)
      if (sol) parts.push(sol)
      // on the stage: the proof on the left, the inventory in a column on the right (below on phones)
      if (STAGE) {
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
        if (below && pick) { const rest = el('div', 'pg-side-scroll'); rest.append(pick); side.append(foot, rest) }
        else if (below) { const rest = el('div', 'pg-side-scroll'); if (!this.done) { if (later.childElementCount) rest.append(later); rest.append(this.keys()) } rest.append(inv); side.append(foot, rest) }
        else { if (!this.done) { main.append(foot); side.append(this.keys()) } side.append(inv) }
        // (where the proof and the inventory were scrolled to stays, after a tap)
        const top = this.box.querySelector('.pg-proof-scroll')?.scrollTop, oldInv = this.box.querySelector('.pg-side-scroll, .pg-proof-side .pg-inventory')?.scrollTop, oldSide = this.box.querySelector('.pg-proof-side')?.scrollTop
        this.box.replaceChildren(main, side)
        // (the proof scrolled to its end, so that the goal now is in view; only a step opened or
        // closed keeps the place; again when the proof comes into view, or its space changes)
        // (at the start of a level, nothing played yet: its top, the statement, in view)
        const end = () => { scroll.scrollTop = this.atStart() ? 0 : scroll.scrollHeight }
        if (this.keepScroll && top) scroll.scrollTop = top; else { end(); requestAnimationFrame(end) }
        new ResizeObserver(() => { if (scroll.clientHeight && !this.keptAt) end() }).observe(scroll)
        scroll.addEventListener('scroll', () => { this.keptAt = scroll.scrollTop + scroll.clientHeight < scroll.scrollHeight - 4 }, { passive: true })
        this.keptAt = false
        if (oldInv && !(below && pick && !this.pickShown)) (side.querySelector('.pg-side-scroll') ?? inv).scrollTop = oldInv
        this.pickShown = !!(below && pick)
        if (oldSide) side.scrollTop = oldSide
        this.level.onRendered?.()
        return
      }
      parts.push(inv)
      if (this.done && !STAGE) {
        const next = el('button', 'pg-next', tr('Next level ›')); next.type = 'button'
        next.addEventListener('click', () => this.level.onNextLevel?.())
        parts.push(next)
      }
      this.box.replaceChildren(...parts)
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
  let STAGE = false
  Object.assign(DE, {
    'Tap a move.': 'Tippe einen Zug an.', 'The distribution lives on {a}, the target on {b}.': 'Die Verteilung lebt auf {a}, das Ziel auf {b}.',
    'The right shape, but in {n} moves, please.': 'Die richtige Form, aber bitte in {n} Zügen.', 'Lean is checking …': 'Lean prüft …',
    'At {k}: P = {m}, the target has {t}.': 'Bei {k}: P = {m}, das Ziel hat {t}.', 'Lean disagrees.': 'Lean widerspricht.',
    'Lay down a building block.': 'Leg einen Baustein hin.', '1 chosen: now a function, Check, or Delete.': '1 ausgewählt: jetzt eine Funktion, Prüfen oder Löschen.',
    '{n} chosen: now a function, or Delete.': '{n} ausgewählt: jetzt eine Funktion, oder Löschen.',
    'The trials of the level stay; nothing is built on this one yet.': 'Die Versuche des Levels bleiben; auf diesem ist noch nichts gebaut.', Delete: 'Löschen',
    'Deletes the chosen lines, and what is built on them.': 'Löscht die ausgewählten Leitungen und was auf ihnen gebaut ist.',
    'Tap lines to choose them, then a function. Check compares one chosen line with the target.': 'Tippe Leitungen an, dann eine Funktion. Prüfen vergleicht eine ausgewählte Leitung mit dem Ziel.',
    'Not at the flag yet.': 'Noch nicht bei der Fahne.', '{n} points; the target has {m}.': '{n} Punkte; das Ziel hat {m}.',
    'Lean did not take the line: see why above the input.': 'Lean hat die Zeile nicht genommen: warum, steht über der Eingabe.',
    'Type a tactic, or tap one in the inventory.': 'Tippe eine Taktik ein, oder tippe eine im Inventar an.', 'One goal left.': 'Noch ein Ziel.', '{n} goals left.': 'Noch {n} Ziele.',
    'Tips': 'Tipps', 'Types at the arrows': 'Typen an den Pfeilen', 'Picture': 'Bild', 'constructor splits a goal A ∧ B, and only such a goal.': 'constructor teilt ein Ziel A ∧ B, und nur ein solches.', 'Signature': 'Unterschrift', 'unknown': 'unbekannt', 'photo c. 1864': 'Foto um 1864', 'photo c. 1900': 'Foto um 1900', 'after François Quesnel': 'nach François Quesnel', 'F.-S. Delpech after N. E. Maurin': 'F.-S. Delpech nach N. E. Maurin', 'Types': 'Typen', 'Tip': 'Tipp', 'Got it': 'Verstanden', 'Close': 'Schließen', 'Restart': 'Neu', 'Next': 'Weiter', 'Next ›': 'Weiter ›',
    'Next world ›': 'Nächste Welt ›', 'Which?': 'Welche?', 'simp uses its own rules. Which statements does it need besides? Tick them.': 'simp benutzt seine eigenen Regeln. Welche Aussagen braucht es zusätzlich? Hake sie an.', '{h}, backwards': '{h}, rückwärts', 'simp did not need {x}. Leave it out.': 'simp hat {x} nicht gebraucht. Lass es weg.', 'simp did not need {x}. Leave them out.': 'simp hat {x} nicht gebraucht. Lass sie weg.', 'Show statements': 'Aussagen zeigen', 'simp: the simplifier uses it by itself.': 'simp: der Simplifier benutzt es von selbst.', 'Hide statements': 'Aussagen verbergen', 'Tap {x}, then the Output.': 'Tippe {x} an, dann den Ausgang.', 'No variable in this goal to split with cases.': 'In diesem Ziel gibt es keine Variable, die cases aufteilen könnte.', 'No natural number in this goal for induction.': 'In diesem Ziel gibt es keine natürliche Zahl für eine Induktion.',  'No variable in this goal to revert.': 'In diesem Ziel gibt es keine Variable für revert.', plain: 'ohne', 'This wire belongs to the level; it stays.': 'Diese Leitung gehört zum Level; sie bleibt.', '{x} is wired by the level; it stays so.': '{x} ist vom Level verdrahtet; das bleibt so.', 'World': 'Welt', 'Board': 'Spielfeld', 'Proof ': 'Beweis', 'This world': 'Diese Welt',
    'no goals': 'keine Ziele', '+ {n} more': '+ {n} weitere', 'the statement': 'die Aussage', 'goal 1 of {n}': 'Ziel 1 von {n}',
    '→ {n} goals': '→ {n} Ziele', '✓ goal closed, {n} left': '✓ Ziel geschlossen, noch {n}', 'Remove the proof from this line on': 'Den Beweis ab dieser Zeile entfernen',
    'goal 1 of {n}: the next line works on this one': 'Ziel 1 von {n}: die nächste Zeile arbeitet an diesem',
    'backwards (in rw)': 'rückwärts (in rw)', 'a space: what comes next is an argument': 'ein Leerzeichen: was danach kommt, ist ein Argument', 'Delete the last word': 'Das letzte Wort löschen', 'Clear the input': 'Die Eingabe leeren',
    'Keyboard': 'Tastatur', 'No keyboard': 'Keine Tastatur',
    'Zoom in': 'Vergrößern', 'Zoom out': 'Verkleinern', 'Whole board': 'Ganzes Spielfeld',
    'Fill the gap ▢ in the statement first.': 'Erst die Lücke ▢ in der Aussage füllen.', 'First, fill in the gaps in the statement.': 'Fülle zuerst die Lücken in der Aussage.', 'Fill the gaps anew': 'Lücken neu füllen',
    'what goes into ▢: choose it above': 'was in ▢ gehört: wähl es oben aus',
    'What belongs in the gap ▢?': 'Was gehört in die Lücke ▢?',
    'Legal notice': 'Impressum', 'Provider': 'Anbieter', 'a program of Renaissance Philanthropy': 'ein Programm von Renaissance Philanthropy',
    'Contact': 'Kontakt', 'Email:': 'E-Mail:', 'Web:': 'Web:',
    'The probability game is a commissioned work for the Mathlib Initiative. © 2026 Mathlib Initiative.': 'Das Wahrscheinlichkeitsspiel ist eine Auftragsarbeit für die Mathlib Initiative. © 2026 Mathlib Initiative.',
    'Then you prove the statement as you filled it: if it is wrong, the proof will not come to an end.': 'Dann beweist du die Aussage so, wie du sie gefüllt hast: Ist sie falsch, kommt der Beweis nie ans Ende.',
    'What belongs in the gap ▢? Put it together below and take it with Run. Then you prove the statement as you filled it: if it is wrong, the proof will not come to an end.': 'Was gehört in die Lücke ▢? Setz es unten zusammen und übernimm es mit Ausführen. Dann beweist du die Aussage so, wie du sie gefüllt hast: Ist sie falsch, kommt der Beweis nie ans Ende.',
    'what goes into ▢, e.g. p': 'was in ▢ kommt, z. B. p',
    'New in this level': 'Neu in diesem Level', 'New in this proof': 'Neu in diesem Beweis', 'Solve the board first.': 'Erst das Spielfeld lösen.',
  })
  // What the moves and building blocks do, for the tips (by kind of board: level, bool, build, src, walk).
  const MOVE_DOC = {
    'level:not': ['Swaps the sides: the mass of false goes to true, and the other way round.', 'Tauscht die Seiten: Die Masse von false geht nach true und umgekehrt.'],
    'level:heads': ['All the mass goes to true: the result is sure.', 'Die ganze Masse geht nach true: Das Ergebnis ist sicher.'],
    'level:tails': ['All the mass goes to false: the result is sure.', 'Die ganze Masse geht nach false: Das Ergebnis ist sicher.'],
    'level:id': ['Does nothing: the mass stays where it is.', 'Tut nichts: Die Masse bleibt, wo sie ist.'],
    'level:toNat': ['From sides to numbers: false becomes 0, true becomes 1.', 'Von Seiten zu Zahlen: false wird 0, true wird 1.'],
    'level:payoff': ['A bet: true becomes the gain, false the loss.', 'Eine Wette: true wird zum Gewinn, false zum Verlust.'],
    'bool:not': ['Flips the trial: true becomes false, false becomes true.', 'Dreht den Versuch um: true wird false, false wird true.'],
    'bool:true': ['Sets the trial to true, whatever it gave.', 'Setzt den Versuch auf true, was immer er ergab.'],
    'bool:false': ['Sets the trial to false, whatever it gave.', 'Setzt den Versuch auf false, was immer er ergab.'],
    'src:coin': ['A new trial: true with probability p, independent of all the others.', 'Ein neuer Bernoulli-Versuch: true mit Wahrscheinlichkeit p, unabhängig von allen anderen.'],
    'src:binom': ['A new binomial distribution B(n, p): how many of n trials show true; independent of all the others.', 'Eine neue Binomialverteilung B(n, p): wie viele von n Versuchen true ergeben; unabhängig von allen anderen.'],
    'build:not': ['One line in: true where it shows false, and the other way round.', 'Eine Leitung hinein: true, wo sie false zeigt, und umgekehrt.'],
    'build:and': ['Two or more lines in: true when all of them show true.', 'Zwei oder mehr Leitungen hinein: true, wenn alle true zeigen.'],
    'build:or': ['Two or more lines in: true when at least one shows true.', 'Zwei oder mehr Leitungen hinein: true, wenn mindestens eine true zeigt.'],
    'build:xor': ['true when an odd number of the lines show true.', 'true, wenn eine ungerade Zahl der Leitungen true zeigt.'],
    'build:toNat': ['From a trial to a number: false is 0, true is 1.', 'Von einem Versuch zu einer Zahl: false ist 0, true ist 1.'],
    'build:count': ['Counts how many of its lines show true.', 'Zählt, wie viele seiner Leitungen true zeigen.'],
    'build:add': ['Adds the numbers of its lines.', 'Addiert die Zahlen seiner Leitungen.'],
    'build:pos': ['true when the number is at least 1.', 'true, wenn die Zahl mindestens 1 ist.'],
    'build:max': ['The largest of the numbers of its lines.', 'Die größte der Zahlen seiner Leitungen.'],
    'circuit:not': ['One input: true where it is false, and the other way round.', 'Ein Eingang: true, wo er false ist, und umgekehrt.'],
    'circuit:and': ['Two inputs: true when both are true.', 'Zwei Eingänge: true, wenn beide true sind.'],
    'circuit:or': ['Two inputs: true when at least one is true.', 'Zwei Eingänge: true, wenn mindestens einer true ist.'],
    'circuit:xor': ['Two inputs: true when exactly one is true.', 'Zwei Eingänge: true, wenn genau einer true ist.'],
    'circuit:nand': ['Two inputs: true unless both are true.', 'Zwei Eingänge: true, außer wenn beide true sind.'],
    'circuit:toNat': ['From a trial to a number: false is 0, true is 1. Numbers run on blue wires.', 'Von einem Versuch zu einer Zahl: false ist 0, true ist 1. Zahlen laufen auf blauen Drähten.'],
    'circuit:alwaysT': ['One input, and whatever it is: true. All the mass goes to true; the result is sure.', 'Ein Eingang, und was auch immer er ist: true. Die ganze Masse geht nach true; das Ergebnis ist sicher.'],
    'circuit:alwaysF': ['One input, and whatever it is: false. All the mass goes to false.', 'Ein Eingang, und was auch immer er ist: false. Die ganze Masse geht nach false.'],
    'circuit:bind': ['Two fields for maps Bool → Bool. The input on top chooses the field (T or F); the input on the right goes through the map in that field.', 'Zwei Felder für Abbildungen Bool → Bool. Der Eingang oben wählt das Feld (T oder F); der Eingang rechts geht durch die Abbildung in diesem Feld.'],
    'circuit:f': ['An unknown map: one field for a map, the same in every f on the board.', 'Eine unbekannte Abbildung: ein Feld für eine Abbildung, dieselbe in jedem f auf dem Spielfeld.'],
    'circuit:plus': ['Two numbers in: their sum.', 'Zwei Zahlen hinein: ihre Summe.'],
    'walk:north': ['One step up.', 'Ein Schritt nach oben.'], 'walk:south': ['One step down.', 'Ein Schritt nach unten.'],
    'walk:east': ['One step to the right.', 'Ein Schritt nach rechts.'], 'walk:west': ['One step to the left.', 'Ein Schritt nach links.'],
    'walk:step': ['All four ways at once: in Set the figure is wherever it can be.', 'Alle vier Richtungen zugleich: In Set ist die Figur überall, wo sie sein kann.'],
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
  const itemCard = it => {
    const card = el('div', 'pg-tip-item')
    // (a rule or lemma with its name: `zero_add : 0 + a = a`; a tactic as it is written)
    card.append(el('code', 'pg-inv-sig', it.kind !== 'tactic' && it.sig && !it.sig.startsWith(it.name) ? `${it.name} : ${it.sig}` : it.sig ?? it.name), el('div', '', LANG === 'de' ? it.de ?? '' : it.en ?? ''))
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
    let moved = false
    const place = ev => {
      if (moved || (ev?.target instanceof Node && card.contains(ev.target))) return
      // (the text of a world, before its first level: the whole screen)
      card.classList.toggle('pg-tip-full', !!steps[i].full)
      overlay.classList.toggle('pg-tip-overlay-full', !!steps[i].full)
      if (steps[i].full) {
        strip.remove(); if (card.parentNode !== overlay) overlay.append(card)
        card.classList.remove('pg-tip-in-strip'); card.style.maxHeight = card.style.maxWidth = ''
        // (it covers the stage below its title and dots: the header, the map of the worlds and the dots of
        // the levels stay visible, to go elsewhere)
        const st = stage?.getBoundingClientRect(), head = stage?.querySelector(':scope > .pg-stage-top')?.getBoundingClientRect()
        card.style.left = st ? `${Math.max(0, st.left - 8)}px` : ''
        card.style.top = head ? `${Math.max(0, head.bottom + 4)}px` : ''
        spot.hidden = tail.hidden = true
        return
      }
      const a = steps[i].anchor?.(), has = shown(a)
      // (a tip in the proof, at an item, the gap or the statement: right at it, on a phone too)
      const near = has && !!a.closest('.pg-proof')
      // (the strip: where the bubble goes when it is one)
      if (stage && (!has || (!WIDE.matches && !near))) {
        const at = WIDE.matches ? stage.querySelector(':scope > .pg-stage-top') : stage.querySelector(':scope > .pg-status')
        if (at && (WIDE.matches ? at.nextElementSibling !== strip : at.previousElementSibling !== strip)) WIDE.matches ? at.after(strip) : at.before(strip)
        if (card.parentNode !== strip) strip.append(card)
        card.classList.add('pg-tip-in-strip'); card.style.left = card.style.top = card.style.maxHeight = card.style.maxWidth = ''
        tail.hidden = true
      } else {
        strip.remove()
        if (card.parentNode !== overlay) overlay.append(card)
        card.classList.remove('pg-tip-in-strip')
      }
      const r = has ? a.getBoundingClientRect() : null
      const W = document.documentElement.clientWidth, H = innerHeight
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
      const below = H - r.bottom - GAP - M, above = r.top - GAP - M
      const down = below >= card.offsetHeight || below >= above
      card.style.maxHeight = `${Math.max(120, down ? below : above)}px`
      const w = card.offsetWidth, h = card.offsetHeight, cx = r.left + r.width / 2
      const l = Math.min(Math.max(M, cx - w / 2), W - M - w)
      card.style.left = `${l}px`; card.style.top = `${down ? r.bottom + GAP : r.top - GAP - h}px`
      tail.style.left = `${Math.min(Math.max(l + 18, cx), l + w - 18) - 9}px`
      tail.style.top = `${down ? r.bottom + GAP - 9 : r.top - GAP - 9}px`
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
      body.replaceChildren(...s.nodes); body.scrollTop = 0
      count.textContent = steps.length > 1 ? `${i + 1} / ${steps.length}` : ''
      ok.textContent = i < steps.length - 1 ? tr('Next ›') : tr('Got it')
      place()
      s.anchor?.()?.scrollIntoView?.({ block: 'nearest', inline: 'nearest' })
      place(); requestAnimationFrame(() => place()); setTimeout(place, 250)
    }
    const close = () => {
      tour = null; overlay.remove(); strip.remove()
      document.removeEventListener('keydown', esc); document.removeEventListener('pointerdown', beside, true)
      removeEventListener('resize', place); document.removeEventListener('scroll', place, true)
      dones.forEach(f => f())
    }
    const esc = ev => { if (ev.key === 'Escape') close() }
    const beside = ev => { if (!card.contains(ev.target)) close() }
    x.addEventListener('click', close)
    ok.addEventListener('click', () => (i < steps.length - 1 ? show(i + 1) : close()))
    document.addEventListener('keydown', esc); addEventListener('resize', place); document.addEventListener('scroll', place, true)
    top.append(title, x)
    foot.append(count, ok)
    card.append(top, body, foot)
    overlay.append(spot, tail)
    document.body.append(overlay)
    tour = { add: (more, d) => { steps.push(...more); dones.push(d); show(i) } }
    show(0)
    // (the tap that opened the tip is over; from now on a tap beside it closes it)
    setTimeout(() => document.addEventListener('pointerdown', beside, true), 0)
    ok.focus({ preventScroll: true })
  }
  // a button of the tool bar: a word on large screens, a symbol over a short word on phones
  function barButton(cls, icon, label, short = label) {
    const b = el('button', `pg-button ${cls}`)
    b.type = 'button'; b.title = label
    b.append(el('span', 'pg-ico', icon), el('span', 'pg-lbl', label), el('span', 'pg-short', short))
    return b
  }
  // The parts of a board, on the stage: the moves (or building blocks) in a column of their own, the
  // rest beside them; Undo and Start over go to the tool bar, what Lean says to the Lean panel.
  function showBoard(level, parts) {
    // drawn anew after each tap: where the board and its parts were scrolled to stays (no jump)
    const scrolled = [level.board, ...level.board.querySelectorAll('.pg-main, .pg-site, .pg-palette')]
      .map(e => [e === level.board ? null : e.classList[0], e.scrollTop, e.scrollLeft])
    const y = window.scrollY
    const keep = () => {
      for (const [c, t, l] of scrolled) { const e = c ? level.board.querySelector('.' + c) : level.board; if (e) { e.scrollTop = t; e.scrollLeft = l } }
      if (window.scrollY !== y) window.scrollTo(window.scrollX, y)
    }
    if (!STAGE) { level.board.replaceChildren(...parts); keep(); return }
    const lean = [], main = [], palette = []
    for (const p of parts) {
      const c = p.classList
      if (c?.contains('pg-lean-state') || (p.tagName === 'PRE' && c?.contains('pg-lean'))) lean.push(p)
      else if (c?.contains('pg-moves-head') || c?.contains('pg-moves') || c?.contains('pg-blocks') || c?.contains('pg-palette-target')) palette.push(p)
      else if (c?.contains('pg-tools')) { p.querySelectorAll('.pg-tool').forEach(b => b.remove()); if (p.children.length) palette.push(p) }
      else main.push(p)
    }
    const m = el('div', 'pg-main'), pal = el('div', 'pg-palette')
    m.append(...main); pal.append(...palette)
    level.board.replaceChildren(m, pal)
    keep()
    level.leanParts = lean
    level.onRendered?.()
  }

  function stage() {
    const roots = [...document.querySelectorAll('.pg-level')]
    if (!roots.length) return
    STAGE = true
    // (a level whose saved state no longer fits it, after the level changed: started afresh, its state forgotten)
    const make = (r, i) => new (r.classList.contains('pg-circuit') ? Circuit : r.classList.contains('pg-quiz') ? Quiz : r.classList.contains('pg-fill') ? Fill : LeanOnly)(r, i, () => refresh())
    const levels = roots.map((r, i) => {
      try { return make(r, i) } catch (e) {
        console.warn('level', i + 1, 'started afresh:', e)
        try { const k = `pg:${location.pathname}:${i}`; for (const key of Object.keys(localStorage)) if (key.startsWith(k + ":")) localStorage.removeItem(key) } catch {}
        r.querySelector('.pg-board')?.replaceChildren()
        return make(r, i)
      }
    })
    levels.forEach(l => { if (l.root.dataset.proof) l.proof = new Proof(l, () => refresh()) })
    const done = l => l.solved && (!l.proof || l.proof.proved)

    // the stage, in place of the heading, the text of the world and the levels
    const stg = el('div', 'pg-stage'), top = el('div', 'pg-stage-top'), titles = el('div', 'pg-stage-titles'), dots = el('div', 'pg-dots')
    const h1 = roots[0].parentElement?.querySelector('h1')
    const worldTitle = el('div', 'pg-stage-title', (h1?.textContent ?? '').replace('🔗', '').trim()), levelTitle = el('div', 'pg-level-title')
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
    const leanBox = el('div', 'pg-lean-box'), status = el('div', 'pg-status'), bar = el('div', 'pg-toolbar')
    stg.append(top, ...roots, leanBox, status, bar, world)
    if (h1) h1.hidden = true
    document.documentElement.classList.add('pg-playing')

    let current = 0
    const view = () => (levels[current].proof && roots[current].classList.contains('pg-view-proof') ? 'proof' : 'board')
    const setView = v => {
      const l = levels[current]
      roots.forEach(r => r.classList.remove('pg-view-proof'))
      if (v === 'proof' && l.proof) { roots[current].classList.add('pg-view-proof'); l.proof.update(); showProofTip(current) }
      refresh()
      if (v === 'proof' && !document.querySelector('.pg-tip-overlay')) setTimeout(() => l.proof?.input?.focus({ preventScroll: true }), 50)
    }
    // the name of a level: the words in italics at the start of its text
    const levelName = k => {
      const t = [...roots[k].querySelectorAll(':scope > .pg-text > .pg-lang:not(.pg-proof-text)')].find(e => e.lang === LANG)
      const em = t?.querySelector('p > :is(em, strong):first-child')
      if (!em) return ''
      const c = em.cloneNode(true); c.querySelectorAll('.katex-mathml, annotation').forEach(e => e.remove())
      return c.textContent.trim().replace(/[.:]$/, '')
    }
    const clone = nodes => nodes.map(n => n.cloneNode(true))
    // (a text that is only the name of the level, `*At most one.*`, is no tip)
    const nameOnly = k => {
      const t = [...roots[k].querySelectorAll(':scope > .pg-text > .pg-lang:not(.pg-proof-text)')].find(e => e.lang === LANG)
      return !!t && !!levelName(k) && t.textContent.trim().replace(/[.:]$/, '') === levelName(k)
    }
    const levelText = k => nameOnly(k) ? [] : clone([...roots[k].querySelectorAll(':scope > .pg-text > .pg-lang:not(.pg-proof-text)')])
    const worldText = () => clone([...world.childNodes].filter(n => !n.classList?.contains('pg-hint')))
    // the hints (`:::hint`, ProbGame/Level.lean): of the world, the short text of its first tip; of a
    // level, bubbles at a part of its board
    const HINT_AT = { output: '.pg-coutput', input: '.pg-cinput' }
    const hintText = h => clone([...h.children])
    const worldHint = () => world.querySelector(':scope > .pg-hint[data-at="world"]')
    // (`:::hint (anchor := "intro")` of a world: its opening text, the first tip of its first level, on the whole screen)
    const introHint = () => world.querySelector(':scope > .pg-hint[data-at="intro"]')
    const introSteps = k => k === 0 && introHint() ? [{ head: worldTitle.textContent, nodes: introNodes(hintText(introHint())), full: true }] : []
    // (`move:not`: at the move or building block not, in place of its card)
    // (hints in the proof: at an item, `item:rfl`; at the gap to fill, `gap`; at the keys, `keys`; at the statement, `statement`)
    // (and `lean`: a tip of the proof at nothing, in the middle)
    // (`back`: at the key ←)
    const PROOF_AT = { gap: '.pg-gap-now', keys: '.pg-keys', back: '.pg-key-back', statement: '.pg-proof-statement', types: '.pg-types-button', lean: null }
    // (`word:DiscreteMeasure`: at this word of the statement)
    const proofHint = h => h.dataset.at.startsWith('item:') || h.dataset.at.startsWith('word:') || h.dataset.at in PROOF_AT
    const boardHints = k => [...roots[k].querySelectorAll(':scope > .pg-text > .pg-hint:not([data-at="none"])')].filter(h => !proofHint(h) && !/^(after|old|wrong):/.test(h.dataset.at) && h.dataset.at !== 'solved')
    // (a hint in between: `after:cases`, once a line of the proof with the tactic cases is taken, at the
    // goals; the button Tips shows it again when the proof has such a line)
    const tacOf = line => line.trim().split(/[\s\[]/)[0]
    const afterTips = (k, tac) => [...roots[k].querySelectorAll(':scope > .pg-text > .pg-hint')].filter(h => h.dataset.at === `after:${tac}`)
      .map(h => ({ nodes: hintText(h), anchor: () => visible(roots[k].querySelector('.pg-goal-now')) ?? visible(roots[k].querySelector('.pg-goals')) }))
    const afterTipsNow = k => [...new Set((levels[k].proof?.lines ?? []).map(tacOf))].flatMap(t => afterTips(k, t))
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
    // (the first tip of a world, by itself: the short text of the world, when it has one)
    // (the tip that comes by itself: no text of the level when it has bubbles at the board, never the
    // text of the world, only its short hint)
    const boardTip = (k, withWorld, auto = false) => {
      // (`:::hint (anchor := "old:not")`, without text: `not` is not new here, though new on this page)
      const old = [...roots[k].querySelectorAll(':scope > .pg-text > .pg-hint')].map(h => h.dataset.at).filter(a => a.startsWith('old:')).map(a => a.slice(4))
      const hinted = new Set([...boardHints(k).map(h => h.dataset.at).filter(a => a.startsWith('move:')).map(a => a.slice(5)), ...old])
      const at = [...levelHints(k), ...newMoves(k).filter(m => !hinted.has(m[0].slice(m[0].indexOf(':') + 1))).map(m => ({ head: tr('New in this level'), nodes: [moveCard(m)], anchor: atMove(k, m[0]) }))]
      const first = auto && k === 0 && worldHint() ? [{ nodes: hintText(worldHint()) }]
        : packed(k) ? []
        : auto && at.length ? []
        : [{ nodes: [...levelText(k), ...(withWorld && !auto && !introHint() && worldText().length ? [el('div', 'pg-tip-sub', tr('This world')), ...worldText()] : [])] }]
      return [...first, ...at]
    }
    // (hints at an item of the inventory: `:::hint (anchor := "item:rfl")`; the tip that comes by
    // itself: no text of the proof when it has bubbles at the inventory)
    const proofTip = (k, auto = false) => {
      const all = [...roots[k].querySelectorAll(':scope > .pg-text > .pg-hint')].filter(proofHint)
      const hints = all.filter(h => h.dataset.at.startsWith('item:')), hinted = new Set(hints.map(h => h.dataset.at.slice(5)))
      const at = h => () => (h.dataset.at.startsWith('word:') ? visible(roots[k].querySelector(`.pg-proof-statement .pg-word[data-word="${CSS.escape(h.dataset.at.slice(5))}"]`)) ?? visible(roots[k].querySelector('.pg-proof-statement'))
        : PROOF_AT[h.dataset.at] ? visible(roots[k].querySelector(PROOF_AT[h.dataset.at]) ?? document.querySelector(PROOF_AT[h.dataset.at])) : null)
      // (a new item with a hint of its own: the hint alone, without the card of the item)
      const steps = [...all.filter(h => !h.dataset.at.startsWith('item:')).map(h => ({ nodes: hintText(h), anchor: at(h) })), ...hints.map(h => { const it = INVENTORY.find(i => i.name === h.dataset.at.slice(5)); return { head: it && newItems(k).includes(it) ? tr('New in this proof') : undefined, nodes: hintText(h), anchor: atItem(k, h.dataset.at.slice(5)) } }),
        ...cards(newItems(k).filter(it => !hinted.has(it.name)), k)]
      return [...(auto && steps.length ? [] : [{ nodes: clone(levels[k].proof?.texts ?? []) }]), ...steps]
    }
    // (the new items as cards, one each; a package of four or more: one card with all of them)
    // (many new at once: one tip of the level, not pinned to one of them)
    // (in a level in Lean only, its text goes on top of that one card: one tip, not two)
    const itemHinted = k => new Set([...roots[k].querySelectorAll(':scope > .pg-text > .pg-hint')].map(h => h.dataset.at).filter(a => a.startsWith('item:')).map(a => a.slice(5)))
    const packed = k => levels[k] instanceof LeanOnly && newItems(k).filter(it => !itemHinted(k).has(it.name)).length >= 4
    const cards = (its, k) => its.length >= 4 ? [{ head: tr('New in this proof'), nodes: [...(packed(k) ? levelText(k) : []), ...[...its].sort((x, y) => x.name.localeCompare(y.name, 'en')).map(itemCard)] }]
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
    const pointing = k => levels[k] instanceof LeanOnly && !(k === 0 && worldHint()) && proofTip(k, true).some(s => s.anchor)
    const showBoardTip = k => (quiet(k) || pointing(k)) ? (introSteps(k).length && once(`${levels[k].key}:intro`, mark => tipBox(tr('Tip'), introSteps(k), mark)))
      : once(`${levels[k].key}:tip`, mark => tipBox(tr('Tip'), [...introSteps(k), ...boardTip(k, k === 0, true)], mark))
    const showProofTip = k => (quiet(k) && (levels[k] instanceof LeanOnly || !proofTip(k, true).some(s => s.anchor))) || once(`${levels[k].key}:proof-tip`, mark => tipBox(tr('Tip'), proofTip(k, true), mark))

    // the tool bar
    const undo = barButton('pg-undo', '↶', tr('Undo')), restart = barButton('pg-restart', '⟲', tr('Start over'), tr('Restart'))
    const lean = barButton('pg-lean-button', 'λ', 'Lean'), tips = barButton('pg-tips-button', '💡', tr('Tips'))
    const next = barButton('pg-next-button', '›', tr('Next ›'), tr('Next'))
    const types = barButton('pg-types-button', '↑:', tr('Types at the arrows'), tr('Types'))
    const nextWorld = document.querySelector('nav.prev-next-buttons a[rel="next"]')
    // On phones the gates of a circuit are behind ＋ (as in the IPM): a popover above the tool bar;
    // a tap takes a gate, a finger held on one drags it onto the board.
    const add = barButton('pg-add-button', '＋', tr('Add a gate'), tr('Gate')), pop = el('div', 'pg-popover')
    pop.hidden = true
    const closePop = () => { pop.hidden = true; pop.classList.remove('pg-pop-dragging'); add.setAttribute('aria-expanded', 'false') }
    const openPop = () => {
      const l = levels[current]
      const head = el('div', 'pg-pop-head'), close = el('button', 'pg-pop-close', '✕'), list = el('div', 'pg-pop-list')
      close.type = 'button'; close.addEventListener('click', closePop)
      head.append(el('span', 'pg-pop-title', tr('Add a gate')), close)
      for (const kind of l.paletteKinds) {
        const b = el('button', 'pg-move pg-gate-item')
        b.append(gateIcon(kind)); b.title = kind.startsWith('dist:') ? distName(kind.slice(5)) : tr(kind.startsWith('map:') ? MAPS[kind.slice(4)].label : GATES[kind].label)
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
    let leanOpen = false
    try { leanOpen = localStorage.getItem('pg:lean') === '1' } catch {}
    types.addEventListener('click', () => { try { localStorage.setItem('pg:types', typesOn() ? '0' : '1') } catch {}; refresh(); levels[current].proof?.update() })
    lean.addEventListener('click', () => { leanOpen = !leanOpen; try { localStorage.setItem('pg:lean', leanOpen ? '1' : '0') } catch {}; refresh() })
    // (the button Tips: exactly the tips that come by themselves, in a quiet level too (where none
    // come by themselves); greyed out in a level without any)
    const sameTips = k => [...(view() !== 'proof' || levels[k] instanceof LeanOnly ? introSteps(k) : []), ...(view() !== 'proof' ? boardTip(k, k === 0, true)
      : [...(levels[k] instanceof LeanOnly ? [...(pointing(k) ? [] : boardTip(k, k === 0, true)), ...proofTip(k, true)] : proofTip(k, true)), ...afterTipsNow(k)])].filter(s => s.nodes.length)
    tips.addEventListener('click', () => { const t = sameTips(current); if (t.length) tipBox(tr('Tips'), t) })
    tabBoard.addEventListener('click', () => setView('board'))
    tabLean.addEventListener('click', () => { if (levels[current].solved) setView('proof') })
    // Next: from the board to the Lean proof of the same level, from there to the next level
    const toLean = () => { const l = levels[current]; return !!l.proof && view() === 'board' && l.solved }
    const goNext = () => {
      if (toLean()) setView('proof')
      else if (current < levels.length - 1) show(current + 1)
      else if (nextWorld) location.href = nextWorld.getAttribute('href').replace(/#.*$/, '')
    }
    next.addEventListener('click', goNext)
    // (the Lean line of a board is gone, the user: the inventory of a board are its gates)
    // (the slider for p, in the tool bar: in a board with coins p; the picture for this p)
    const pBox = el('label', 'pg-slider pg-bar-slider'), pIn = el('input'), pVal = el('span', 'pg-slider-val')
    pIn.type = 'range'; pIn.min = '0.05'; pIn.max = '0.95'; pIn.step = '0.05'
    pIn.addEventListener('input', () => {
      P = Number(pIn.value); try { localStorage.setItem('pg:p', pIn.value) } catch {}
      const l = levels[current]; l.counts = l.rows?.map(() => 0); l.thrown = 0; l.render(); refresh()
    })
    pBox.title = tr('(only an example; the masses hold for every p)')
    pBox.append(pVal, pIn)
    bar.append(undo, restart, pBox, types, tips, next)
    bar.before(pop)

    const refresh = () => {
      const l = levels[current], v = view()
      dots.replaceChildren(...levels.map((x, k) => {
        // (half: the board solved, the proof not yet; a level in Lean only has no board, so no half)
        const d = el('button', 'pg-dot' + (done(x) ? ' pg-dot-done' : x.solved && !(x instanceof LeanOnly) ? ' pg-dot-half' : '') + (k === current ? ' pg-dot-current' : ''))
        d.type = 'button'
        d.title = tr('Level {i} of {n}', { i: k + 1, n: levels.length })
        d.addEventListener('click', () => show(k))
        return d
      }))
      levels.forEach(x => x.proof?.update())
      levelTitle.textContent = levelName(current)
      status.textContent = (v === 'proof' ? l.proof.status() : l.status?.()) ?? ''
      // (the part shown solved: the status line and the frame of the level green)
      // (what is on the screen now: after Start over no longer, though the level stays solved, ✓)
      const shownDone = v === 'proof' ? !!l.proof?.done : !!(l.done ?? l.checked?.ok)
      status.classList.toggle('pg-status-done', shownDone)
      for (const x of levels) x.root.classList.toggle('pg-level-done', x === l && shownDone)
      undo.disabled = v === 'proof' ? !l.proof.canUndo : !l.canUndo
      tips.disabled = !sameTips(current).length
      restart.disabled = v === 'proof' ? !l.proof.canUndo : !(l.canReset ?? l.canUndo)
      lean.hidden = v === 'proof'
      types.hidden = v !== 'proof' || !typesHere(); types.setAttribute('aria-pressed', String(typesOn()))
      add.hidden = !(l instanceof Circuit) || v === 'proof'
      pBox.hidden = !(l instanceof Circuit && l.random) || v === 'proof'
      pIn.value = String(P); pVal.textContent = `p = ${P.toFixed(2)}`
      if (add.hidden || pop.dataset.level !== String(current)) { closePop(); pop.dataset.level = String(current) }
      lean.setAttribute('aria-pressed', String(leanOpen))
      leanBox.hidden = true
      if (!leanBox.hidden) leanBox.replaceChildren(...l.leanParts)
      tabs.hidden = !l.proof || l instanceof LeanOnly
      tabBoard.textContent = `▦ ${tr('Board')}${l.solved ? ' ✓' : ''}`
      tabLean.textContent = `∀ Lean${l.proof?.proved ? ' ✓' : ''}`
      tabBoard.classList.toggle('pg-tab-on', v === 'board'); tabLean.classList.toggle('pg-tab-on', v === 'proof')
      tabBoard.classList.toggle('pg-tab-done', !!l.solved); tabLean.classList.toggle('pg-tab-done', !!l.proof?.proved)
      tabLean.disabled = !l.solved
      tabLean.title = l.solved ? '' : tr('Solve the board first.')
      const last = current === levels.length - 1, lean2 = toLean()
      next.disabled = last && !nextWorld && !lean2
      for (const e of next.querySelectorAll('.pg-lbl')) e.textContent = tr(last && !lean2 ? 'Next world ›' : 'Next ›')
      next.classList.toggle('pg-glow', (lean2 || done(l)) && !next.disabled)
      const n = levels.filter(done).length
      if (n !== doneBefore) { doneBefore = n; worldMap() }
    }
    let doneBefore = -1
    levels.forEach(l => { l.onRendered = () => { if (l === levels[current]) refresh() } })
    const show = k => {
      current = Math.max(0, Math.min(levels.length - 1, k))
      roots.forEach((r, i) => { r.hidden = i !== current; r.classList.remove('pg-view-proof') })
      history.replaceState(null, '', `${location.pathname}${location.search}#level-${current + 1}`)
      try { localStorage.setItem(`pg:last:${siteRoot()}`, JSON.stringify({ href: `${location.pathname}#level-${current + 1}`, title: `${worldTitle.textContent} · ${levelName(current) || current + 1}` })) } catch {}
      levels[current].render()
      if (levels[current] instanceof LeanOnly) { showBoardTip(current); setView('proof'); return }
      refresh()
      showBoardTip(current)
    }
    levels.forEach((l, k) => {
      l.onNextLevel = l.onNext = () => { if (levels[current] === l) goNext() }
      if (l.proof) l.proof.onLine = line => {
        const t = tacOf(line), steps = afterTips(k, t)
        if (steps.length && levels[current] === l) once(`${l.key}:after:${t}`, mark => tipBox(tr('Tip'), steps, mark))
      }
    })
    // ← and → go to the previous and next level (not while typing)
    document.addEventListener('keydown', ev => {
      if (ev.target.closest?.('input, textarea') || ev.altKey || ev.ctrlKey || ev.metaKey || document.querySelector('.pg-tip-overlay')) return
      // → as Next (the Lean proof first); ← back: from the proof to its board, else the level before
      if (ev.key === 'ArrowLeft') { if (view() === 'proof' && !(levels[current] instanceof LeanOnly)) setView('board'); else show(current - 1) }
      if (ev.key === 'ArrowRight' && !next.disabled) goNext()
    })
    try { localStorage.setItem(levelsKey(location.pathname), JSON.stringify(levels.map(l => l instanceof LeanOnly ? 2 : l.proof ? 1 : 0))) } catch {}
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
  Object.assign(DE, { 'Start the game over': 'Spiel neu beginnen', 'Yes, delete': 'Ja, löschen', No: 'Nein',
    'Delete all progress in this browser?': 'Allen Fortschritt in diesem Browser löschen?', Worlds: 'Welten', 'Lexicon': 'Lexikon', '📖 Lexicon': '📖 Lexikon', '▶ Start': '▶ Start', '▶ Continue': '▶ Weiterspielen',
    'Continue: {w}': 'Weiter: {w}' })
  const siteRoot = () => new URL('.', document.baseURI).pathname
  const worldLinks = () => [...document.querySelectorAll('#toc .split-toc.book tr')].map(tr => {
    const a = tr.querySelector('a'); if (!a) return null
    return { a, num: tr.querySelector('.num')?.textContent.trim().replace(/\.$/, '') ?? '', path: new URL(a.href).pathname }
  }).filter(w => w && !/\/Lexicon\/$/.test(w.path))
  // (the version: when levels move between worlds, the cached shapes are read anew)
  const levelsKey = path => `pg:levels26:${path}`
  // the worlds on a side way: which world they come after (not the one above them on the map)
  // The map as a graph, as in verso-nng: each world with the worlds it needs (else the one before it),
  // a branch in a column of its own, the names to the right of the tree.
  const PREDS = { 'Conditioning': ['Multi-Stage-Experiments'], 'ENNReal': [], 'Discrete': ['Circuits', 'ENNReal'], 'Unit-Interval': [], 'Bernoulli': ['Discrete', 'Unit-Interval'], 'Real-Numbers': [], 'Uniform': ['Hypergeometric', 'Conditioning'], 'Binomial': ['Counting'], 'Sequences': ['Binomial'], 'Geometric': ['Binomial', 'Conditioning'], 'Thinning': ['Geometric'], 'Hypergeometric': ['Binomial', 'Real-Numbers'] }
  const COLUMN = { 'Conditioning': 2, 'ENNReal': 1, 'Unit-Interval': 1, 'Real-Numbers': 2, 'Hypergeometric': 1, 'Uniform': 1 }
  const fetched = new Set()
  function worldMap() {
    const toc = document.querySelector('#toc'), worlds = worldLinks()
    if (!toc || !worlds.length) return
    const info = w => { try { return JSON.parse(localStorage.getItem(levelsKey(w.path))) } catch { return null } }
    for (const w of worlds) if (!info(w) && !fetched.has(w.path)) {
      fetched.add(w.path)
      fetch(w.a.href.replace(/#.*$/, '')).then(r => r.text()).then(html => {
        const doc = new DOMParser().parseFromString(html, 'text/html')
        const levels = [...doc.querySelectorAll('.pg-level')].map(r => r.classList.contains('pg-leanonly') ? 2 : r.dataset.proof ? 1 : 0)
        try { localStorage.setItem(levelsKey(w.path), JSON.stringify(levels)) } catch {}
        worldMap()
      }).catch(() => {})
    }
    const ls = k => { try { return localStorage.getItem(k) } catch { return null } }
    const count = w => {
      const levels = info(w)
      if (!levels) return null
      // (a level in Lean only: solved when its proof is; 2 in the list, 1 a level with a proof, 0 one without)
      return [levels.filter((kind, i) => (kind === 2 || ls(`pg:${w.path}:${i}`) === '1') && (!kind || ls(`pg:${w.path}:${i}:proofd`) === '1')).length, levels.length]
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
        const a = at(j), b = at(i), m = (a.y + b.y) / 2
        map.append(svg('path', { class: 'pg-map-edge' + (finished(worlds[j]) ? ' pg-map-edge-done' : ''),
          d: a.x === b.x ? `M${a.x},${a.y}L${b.x},${b.y}` : `M${a.x},${a.y}C${a.x},${m} ${b.x},${m} ${b.x},${b.y}` }))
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
      const sign = /True-and-False\/$/.test(w.path) ? '⊤' : /Walking-on-the-Grid\/$/.test(w.path) ? '⌗' : /Circuits\/$/.test(w.path) ? '∧' : /(Masses|DiscreteMeasure|Discrete)\/$/.test(w.path) ? 'P' : /ENNReal\/$/.test(w.path) ? '∞' : /Real-Numbers\/$/.test(w.path) ? 'ℝ' : /Unit-Interval\/$/.test(w.path) ? 'I' : '•'
      // (the worlds of chance: a sign of their own too; a two-stage tree for the stages, a ring for the coin)
      const SIGNS = { 'Bernoulli': '€', 'Counting': 'ℕ', 'Conditioning': '|', 'Sequences': '[ ]', 'Binomial': 'B', 'Geometric': 'G', 'Thinning': 'T', 'Hypergeometric': 'H', 'Uniform': 'U' }
      const ws = slug(w)
      if (ws === 'Multi-Stage-Experiments') {
        const d = [[0, -9, -7, 0], [0, -9, 7, 0], [-7, 0, -11, 9], [-7, 0, -3, 9], [7, 0, 3, 9], [7, 0, 11, 9]].map(([a, b, c, e]) => `M${x + a},${y + b}L${x + c},${y + e}`).join('')
        g.append(svg('path', { d, class: 'pg-map-tree' }))
      } else {
        if (ws === 'Bernoulli') g.append(svg('circle', { cx: x, cy: y, r: r - 4, class: 'pg-map-coin' }))
        g.append(svg('text', { x, y: y + 5.5, 'text-anchor': 'middle', class: 'pg-map-n' + (/^(Masses|DiscreteMeasure|Discrete)$/.test(ws) ? ' pg-map-bf' : '') }, SIGNS[ws] ?? (/^(Masses|DiscreteMeasure|Discrete)$/.test(ws) ? 'P' : w.num || sign)))
      }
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
    // (small, under the worlds: who holds the game, and its legal notice, in a box of the game)
    const legal = el('div', 'pg-legal'), imp = el('a', '', tr('Legal notice'))
    imp.href = '#'; imp.addEventListener('click', ev => { ev.preventDefault(); tipBox(tr('Legal notice'), [{ nodes: legalNotice(), full: true }]) })
    legal.append('© 2026 Mathlib Initiative · ', imp)
    box.append(legal)
    ;(toc.querySelector('.first') ?? toc).prepend(box)
    toc.classList.add('pg-has-map')
  }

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
    if (document.querySelector('.pg-level, .pg-lexicon')) return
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
    h1.after(box)
    document.documentElement.classList.add('pg-front')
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
    group(tr('Building blocks of the circuits'), ['not', 'and', 'or', 'xor', 'alwaysT', 'alwaysF', 'toNat', 'plus', 'bind', 'f']
      .filter(g => GATES[g]).map(g => ['circuit:' + g, tr(GATES[g].label), gateIcon(g)]))
    {
      parts.push(el('h2', '', tr('Tactics and rules')))
      // what the levels of this edition bring (ProbGame/Level.lean)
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
    applyLang()
    translatePage()
    languageSwitch()
    stage()
    lexicon()
    startButton()
    worldMap()
  }
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init)
  else init()
})()
