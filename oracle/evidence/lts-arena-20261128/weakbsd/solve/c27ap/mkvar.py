import os
os.chdir(os.path.dirname(os.path.abspath(__file__)))
s = open('c27a_tail.lean', encoding='utf-8').read()
s = s.replace("      rw [hS]\n", "      rw [hS]; simp\n")
for tag, suf in [('A', ' <;> (try push_cast) <;> (try norm_num) <;> (try rfl)'),
                 ('B', ' <;> (try norm_cast) <;> (try simp only [map_neg, map_ofNat]) <;> (try rfl)')]:
    t = s
    for old in ["ext <;> simp [C27Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩⟩",
                "ext <;> simp [W', C27Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]\n",
                "ext <;> simp [W', E, WeierstrassCurve.map]\n"]:
        assert old in t, old
        if old.endswith('⟩⟩'):
            t = t.replace(old, old[:-2] + suf + '⟩⟩')
        else:
            t = t.replace(old, old[:-1] + suf + '\n')
    open('c27a_tail' + tag + '.lean', 'w', encoding='utf-8').write(t)
print('ok')
