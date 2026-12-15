// Builds the tile picture of the game, ProbGame/img/pg-image.webp (an animated WebP, 1000 x 400):
// galton.html frame by frame (25 fps), one cycle from empty to empty, put together with ffmpeg.
//   node tools/pg-image/render.mjs [out.webp]
// Needs Chrome, ffmpeg and the playwright-core of tests/ (npm install there).
import { execFileSync } from 'node:child_process'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { chromium } from '../../tests/node_modules/playwright-core/index.mjs'

const here = path.dirname(new URL(import.meta.url).pathname)
const out = path.resolve(process.argv[2] ?? path.join(here, '../../ProbGame/img/pg-image.webp'))
const frames = fs.mkdtempSync(path.join(os.tmpdir(), 'pg-image-'))
const browser = await chromium.launch({ executablePath: process.env.CHROME ?? '/usr/bin/google-chrome', headless: true })
const page = await browser.newPage()
page.on('pageerror', e => console.log('PAGEERROR', e.message))
await page.goto('file://' + path.join(here, 'galton.html'))
let n = 0, done = false
while (!done && n < 3000) {
  done = await page.evaluate(() => window.tick(40))
  const url = await page.evaluate(() => window.frame())
  fs.writeFileSync(path.join(frames, `${String(n).padStart(4, '0')}.png`), Buffer.from(url.split(',')[1], 'base64'))
  n++
}
await browser.close()
execFileSync('ffmpeg', ['-loglevel', 'error', '-y', '-framerate', '25', '-i', path.join(frames, '%04d.png'),
  '-c:v', 'libwebp_anim', '-lossless', '0', '-quality', '75', '-loop', '0', out])
fs.rmSync(frames, { recursive: true, force: true })
console.log(`${n} frames -> ${out} (${fs.statSync(out).size} bytes)`)
