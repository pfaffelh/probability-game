"""Writes the sitemap of the site, for search engines: the start page and the pages of the games
(their front page, their worlds, the lexicon), with the date each was built. On the server, after a
deploy of any of the games (deploy.sh here, fg.sh, ag.sh, nng-repl.sh):

    python3 ~/lean/probability-game/server/sitemap.py ~/lean/sites

It writes sites/home/sitemap.xml (served at /sitemap.xml; server/home/robots.txt names it).
"""
import sys, time
from pathlib import Path

SITE = 'https://lean.mathematik.uni-freiburg.de'
GAMES = ['pg', 'fg', 'ag']       # the folders of sites/ that are games, in this order (not nng-repl:
                                 # it runs on, but is to be played at Düsseldorf; no tile, no sitemap)
SKIP = {'find', 'search', 'img'}        # pages of a site that are no content (search) or no pages


def main():
    sites = Path(sys.argv[1] if len(sys.argv) > 1 else '~/lean/sites').expanduser()
    home = sites / 'home'
    if not home.is_dir():
        return
    day = lambda p: time.strftime('%Y-%m-%d', time.gmtime(p.stat().st_mtime))
    urls = [(f'{SITE}/', day(home / 'index.html'), '1.0')]
    for g in GAMES:
        front = sites / g / 'index.html'
        if not front.is_file():
            continue
        urls.append((f'{SITE}/{g}/', day(front), '0.9'))
        for page in sorted((sites / g).glob('*/index.html')):
            name = page.parent.name
            if name in SKIP or name.startswith('-'):
                continue
            urls.append((f'{SITE}/{g}/{name}/', day(page), '0.6'))
    xml = ['<?xml version="1.0" encoding="UTF-8"?>', '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">']
    for loc, mod, prio in urls:
        xml.append(f'  <url><loc>{loc}</loc><lastmod>{mod}</lastmod><priority>{prio}</priority></url>')
    xml.append('</urlset>')
    tmp = home / 'sitemap.xml.new'
    tmp.write_text('\n'.join(xml) + '\n')
    tmp.replace(home / 'sitemap.xml')
    print(f'sitemap: {len(urls)} pages')


if __name__ == '__main__':
    main()
