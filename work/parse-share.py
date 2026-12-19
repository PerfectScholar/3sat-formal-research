from html.parser import HTMLParser
from pathlib import Path
import json
class Scripts(HTMLParser):
    def __init__(self):
        super().__init__()
        self.current = None
        self.data = {}
    def handle_starttag(self, tag, attrs):
        if tag == 'script': self.current = dict(attrs).get('id')
    def handle_endtag(self, tag):
        if tag == 'script': self.current = None
    def handle_data(self, data):
        if self.current: self.data[self.current] = data
s = Scripts()
s.feed(Path('work/share-browser.html').read_text(encoding='utf-8'))
for k,v in s.data.items():
    print(k, len(v), [(q,v.find(q)) for q in ['你的假說現在','最近關於黎曼猜想','ac9bdece']])
    if '你的假說現在' in v:
        d = json.loads(v)
        print(type(d),list(d)[:15] if isinstance(d,dict) else len(d))
        Path('work/' + k + '.json').write_text(v,encoding='utf-8')
