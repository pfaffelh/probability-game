// A screenshot of a level after tapping an inventory item (its choice open), as on a phone.
//   node tests/tapshot.mjs <World-path> <level> <item> <out.png> [width height]
//   BASE, BACKEND as in shot.mjs; the tips are closed first.
import { chromium } from 'playwright-core'
const [world, level, item, out, w = '390', h = '800'] = process.argv.slice(2)
const base = (process.env.BASE ?? 'http://127.0.0.1:8004/main/').replace(/\/?$/, '/')
const browser = await chromium.launch({ executablePath: '/usr/bin/google-chrome', headless: true })
const page = await (await browser.newContext({ viewport: { width: +w, height: +h }, hasTouch: +w < 700, isMobile: +w < 700 })).newPage()
page.on('pageerror', e => console.log('PAGEERROR', e.message))
await page.goto(base)
await page.evaluate(([b, l]) => { localStorage.clear(); localStorage.setItem('pg:lang', l); if (b) localStorage.setItem('pg:backend', b) }, [process.env.BACKEND ?? 'http://127.0.0.1:8091', process.env.LANG_GAME ?? 'en'])
await page.goto(`${base}${world}/#level-${level}`)
await page.waitForTimeout(5000)
// (every tip closed first, with its own button)
for (let k = 0; k < 12; k++) {
  const b = page.locator('.pg-tip-card button').last()
  if (!(await b.count())) break
  await b.click({ timeout: 3000 }).catch(() => {}); await page.waitForTimeout(700)
}
const chip = page.locator(`.pg-inventory button.pg-chip:text-is("${item}")`).first()
await chip.scrollIntoViewIfNeeded()
// (TOP=1: the item at the top of the scrolled inventory, right under the input, the worst place)
if (process.env.TOP) await chip.evaluate(c => { const s = c.closest('.pg-side-scroll'); if (s) s.scrollTop += c.getBoundingClientRect().top - s.getBoundingClientRect().top - 2; c.click() })
else await chip.click()
await page.waitForTimeout(800)
await page.screenshot({ path: out })
const info = await page.evaluate(() => {
  const p = document.querySelector('.pg-chip-pop-above'), f = document.querySelector('.pg-proof-foot'), s = document.querySelector('.pg-side-scroll')
  const r = x => x && (({ top, bottom }) => ({ top: Math.round(top), bottom: Math.round(bottom) }))(x.getBoundingClientRect())
  return { pop: r(p), foot: r(f), scroll: r(s) }
})
console.log(JSON.stringify(info))
await browser.close()
