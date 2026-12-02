"""Assemble enc_dev.lean (imports E13Base olean) and enc.lean (single file: fin.lean in section FinBase + body)."""
import os
d = os.path.dirname(os.path.abspath(__file__))
s = open(os.path.join(d, 'encbody1.part'), encoding='utf-8').read()
b2 = open(os.path.join(d, 'encbody2.part'), encoding='utf-8').read()
open(os.path.join(d, 'enc_dev.lean'), 'w', encoding='utf-8', newline='\n').write("import E13Base\n\n" + s + b2)
base = open(os.path.join(d, '..', 'E5_CLOSED', 'fin.lean'), encoding='utf-8').read().rstrip('\n').split('\n')
assert base[0].startswith('import ')
full = "\n".join([base[0], "", "section FinBase"] + base[1:] + ["", "end FinBase"]) + "\n\n" + s + b2
open(os.path.join(d, 'enc.lean'), 'w', encoding='utf-8', newline='\n').write(full)
print('ok', len(full))
