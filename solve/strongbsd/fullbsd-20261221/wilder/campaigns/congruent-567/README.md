# Congruent numbers n ≡ 5, 6, 7 (mod 8): the campaign record (26 December 2026)

Problem: [WP-bsd-congruent-567.md](../../WP-bsd-congruent-567.md). The campaign ran 50 rounds on a rented Lean box, Mathlib d13f23b7 and Lean v4.34.1. Every receipt below is the kernel's own record in [receipts/](receipts), and its statement and proof are in [obligations/](obligations).

## Kernel-checked on the standard axioms, no hypotheses

| Theorem | Statement |
|---|---|
| `bsd-congruent-567-equiv` | For every $n>0$: $n$ is a congruent number exactly when $y^2=x^3-n^2x$ has a rational point with $y\ne0$ |
| `bsd-congruent-567-rank-congruent` | For every $n>0$: positive Mordell–Weil rank of $y^2=x^3-n^2x$ makes $n$ congruent |
| `bsd-congruent-567-point` | For every $n>0$: a rational point of infinite order gives a rational right triangle of area $n$ |
| `bsd-congruent-567-finrank-nontors` | A finitely generated abelian group of positive rank has an element of infinite order |
| `bsd-congruent-567-nontors` | A point of infinite order on $y^2=x^3-n^2x$ has $y\ne0$ |
| `bsd-congruent-567-bridge` | A rational point with $y\ne0$ gives the triangle $a=(x^2-n^2)/y$, $b=2nx/y$, $c=(x^2+n^2)/y$ |
| `bsd-congruent-567-converse` | A rational right triangle of area $n$ gives the point $(c^2/4,\ c(b^2-a^2)/8)$ |
| `bsd-congruent-567-a-ne-b` | No rational right triangle has two equal legs |
| `bsd-congruent-567-rootno-table` | The root-number sign table equals $-1$ exactly when $n\equiv5,6,7\pmod8$ |
| `bsd-congruent-567-chi8prime` | For odd $n$ that table is Mathlib's Kronecker character $\chi_8'(n)$ |
| `bsd-congruent-567-chi4even` | For $n=2m$ it is Mathlib's $\chi_4(m)$ |
| `bsd-congruent-567-fricke-arith` | The Fricke-side sign for odd $n$ equals $\chi_8'(n)$ |
| `bsd-congruent-567-twist-count` | The quadratic-twist law for the point counts of $y^2=x^3-n^2x$ modulo every prime |
| `bsd-congruent-567-a3-zero` | When $3\mid n$, the character sum of $x^3-n^2x$ modulo 3 vanishes ($a_3=0$, the case `En_family_coeff_sqfree` left out) |
| `bsd-congruent-567-inst567`, `-inst5mod8` | Explicit triangles of area 5, 6, 7, 13, 29, 37, 53 and 61 |

Measured: PARI's root number of $y^2=x^3-n^2x$ is $-1$ exactly on $n\equiv5,6,7\pmod8$ for every squarefree $n<2000$, with 0 mismatches ([p1_rootno.py](p1_rootno.py), [metrics.jsonl](metrics.jsonl)).

## The close, reduced to one named statement

`bsd-congruent-567-all-hole` compiles `congruent_of_mod8`, for every squarefree $n\equiv5,6,7\pmod8$, with one open input, `TIE_ALL`. It is the twisted Fricke sign of the newform of $y^2=x^3-n^2x$: $(-1)^{\mathrm{rank}}$ equals $\chi_8'(n)$ for odd $n$ and $\chi_4(n/2)$ for even $n$. The first half comes from `LC_parity_of_rank` (LC67a). The second half is the twisted Fricke identity on OpenAI's newforms, skeleton `bsd-congruent-567-five-skel` ([obligation](obligations/hard_skeleton_oai.json)). The odd, even and n ≡ 5 cells are `-odd-hole`, `-even-hole` and `-five-hole`. The skeleton needs openai/math 25d68c07 in the kernel's environment; that library was compiled on a second box, and its build is archived on Backblaze.
