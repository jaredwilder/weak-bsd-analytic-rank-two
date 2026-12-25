# The real period of the curve is a period of its own lattice

**Jared Wilder, 2026-12-24.** Twenty-seven theorems, each proved by the Lean kernel on the standard axioms
`[propext, Classical.choice, Quot.sound]`, with zero errors in every file. Together they carry the real period
integral of an elliptic curve over $\mathbb Q$,

$$\int \frac{dx}{\sqrt{\Psi_2^2(x)}},$$

onto the lattice that uniformizes the curve. This is the curve half of the period comparison that rank-0
rationality in the Birch and Swinnerton-Dyer formula rests on.

Each `.lean` file here is one standalone probe: it holds the theorem named in the table and the lemmas under it, and
the `.out` file beside it is the kernel's output, ending in the `#print axioms` line. Hashes are in
[`SHA256SUMS`](SHA256SUMS). The namespace is `FullBSDQ.LC`.

## The headline

| Theorem | What the kernel proved | File |
|---|---|---|
| `tail_half_period` | **The tail is the half period.** For the smallest positive real period $a$ of the curve's lattice, the curve's period integral over $(\mathrm{Re}\,X(a/2),\infty)$ equals $a/2$ | [lean](LCProbe_probe_half2.lean) · [out](LCProbe_probe_half2.out) |
| `oval_eq_tail` | **The bounded oval has the same period integral as the unbounded tail.** For the cubic $4(x-e_0)(x-e_1)(x-e_2)$ with $e_1<e_2<e_0$, translation by the 2-torsion point $(e_1,0)$ carries $(e_0,\infty)$ onto $(e_1,e_2)$ and preserves $dx/\sqrt{\Psi_2^2}$ | [lean](LCProbe_probe_count4.lean) · [out](LCProbe_probe_count4.out) |
| `below_eq_tail` | **Three real roots:** below the largest root the period integral is exactly the tail | [lean](LCProbe_probe_count4.lean) · [out](LCProbe_probe_count4.out) |
| `curve_pair`, `torus_rational` | **The curve's own lattice has rational invariants.** With the standard lattice scaled by $u^{-1}$: $g_2=-2b_4+b_2^2/12$ and $g_3=-b_6+b_2b_4/6-b_2^3/216$, read off the curve over $\mathbb Q$ | [lean](LCProbe_probe_pair.lean) · [out](LCProbe_probe_pair.out) |
| `torus_ode` | **The torus coordinate solves the curve's period equation.** With $X(t)=u^2\wp(ut)+r$: $X'(s)=u^3\wp'(us)$ and $X'(s)^2=\Psi_2^2(X(s))$ off the lattice | [lean](LCProbe_probe_ode.lean) · [out](LCProbe_probe_ode.out) |

Inside the whole proof [`LC17c_fullBSD_Q.lean`](../../whole-proof/frontier/LC17c_fullBSD_Q.lean) these give the count:
for every elliptic curve over $\mathbb Q$, the real period integral is once or twice the smallest positive real
period of the curve's own lattice. With it, the rank-0 lattice goal of that proof rests on one statement, the
comparison of the newform's periods with that lattice.

## All twenty-seven

**The torus coordinate $X(t)=u^2\wp(ut)+r$**

| Theorem | What it says | File |
|---|---|---|
| `psi_on_torus` | The 2-torsion cubic in the torus coordinate: $\Psi_2^2(u^2X+r)=u^6(4X^3-g_2X-g_3)$ | [lean](LCProbe_probe_psi.lean) · [out](LCProbe_probe_psi.out) |
| `torus_ode` | $X'^2=\Psi_2^2(X)$ off the lattice | [lean](LCProbe_probe_ode.lean) · [out](LCProbe_probe_ode.out) |
| `torus_rational` | The lattice invariants and the shift $r=-b_2/12$ are rational | [lean](LCProbe_probe_real.lean) · [out](LCProbe_probe_real.out) |
| `torus_turning` | The turning points are exactly the half-lattice points: $X'(s)=0$ iff $2us$ is in the lattice | [lean](LCProbe_probe_real.lean) · [out](LCProbe_probe_real.out) |
| `torus_pole` | A double pole with leading coefficient exactly 1 at the origin | [lean](LCProbe_probe_pole.lean) · [out](LCProbe_probe_pole.out) |
| `torus_reflect` | Reflection at a half-lattice point: the coordinate retraces its values after a turning point | [lean](LCProbe_probe_reflect.lean) · [out](LCProbe_probe_reflect.out) |
| `curve_pair` | The curve's own period pair exists, with rational $g_2$, $g_3$ | [lean](LCProbe_probe_pair.lean) · [out](LCProbe_probe_pair.out) |

**The real structure**

| Theorem | What it says | File |
|---|---|---|
| `conj_pair_exists` | The conjugate period pair exists and its lattice is the complex conjugate of the lattice | [lean](LCProbe_probe_conj.lean) · [out](LCProbe_probe_conj.out) |
| `wp_real_on_reals` | The Weierstrass function of a conjugation-stable lattice is real on the real line | [lean](LCProbe_probe_conj2.lean) · [out](LCProbe_probe_conj2.out) |
| `torus_real` | The torus coordinate of the curve is real on the real line | [lean](LCProbe_probe_treal.lean) · [out](LCProbe_probe_treal.out) |
| `real_branch` | A complex-differentiable function that is real near a real point has a real derivative there | [lean](LCProbe_probe_realb.lean) · [out](LCProbe_probe_realb.out) |
| `torus_real_ode` | The real period equation: $(\mathrm{Re}\,X)'^2=\Psi_2^2(\mathrm{Re}\,X)$ over $\mathbb R$ | [lean](LCProbe_probe_rode.lean) · [out](LCProbe_probe_rode.out) |
| `ratio_of_lattice` | Two real numbers that land in the rational span of the lattice after the same complex scaling are rationally proportional | [lean](LCProbe_probe_ratio.lean) · [out](LCProbe_probe_ratio.out) |

**The period integral along the real branch**

| Theorem | What it says | File |
|---|---|---|
| `tail_deriv` | The tail $y\mapsto\int_y^\infty f$ has derivative $-f(x)$ | [lean](LCProbe_probe_tail.lean) · [out](LCProbe_probe_tail.out) |
| `tail_continuous` | The tail integral is continuous in its lower end | [lean](LCProbe_probe_tcont.lean) · [out](LCProbe_probe_tcont.out) |
| `tail_tendsto_zero` | The tail goes to 0 at $+\infty$ | [lean](LCProbe_probe_tend.lean) · [out](LCProbe_probe_tend.out) |
| `tail_along` | The tail carried along a real solution of the period equation has derivative exactly 1 | [lean](LCProbe_probe_along.lean) · [out](LCProbe_probe_along.out) |
| `tail_length` | The period integral between two points of a decreasing solution equals the distance between their parameters | [lean](LCProbe_probe_along.lean) · [out](LCProbe_probe_along.out) |
| `branch_length` | The same on the curve's own real branch: the integral between $X(y)$ and $X(x)$ equals $y-x$ | [lean](LCProbe_probe_branch.lean) · [out](LCProbe_probe_branch.out) |
| `sign_const_on_Ioo` | A continuous real function with no zero on an open interval keeps its sign | [lean](LCProbe_probe_sign.lean) · [out](LCProbe_probe_sign.out) |
| `tail_half_period` | The tail is the half period | [lean](LCProbe_probe_half2.lean) · [out](LCProbe_probe_half2.out) |

**Counting the real components**

| Theorem | What it says | File |
|---|---|---|
| `whole_split` | The whole-line integral splits at any real point into the part below and the tail above | [lean](LCProbe_probe_split.lean) · [out](LCProbe_probe_split.out) |
| `psi_pos_above` | The cubic is positive above the torus value at the half period, so that value is the largest real root | [lean](LCProbe_probe_count1.lean) · [out](LCProbe_probe_count1.out) |
| `cubic_factor` | The cubic factors through any real root $e$ | [lean](LCProbe_probe_count2.lean) · [out](LCProbe_probe_count2.out) |
| `delta_factor` | The discriminant through a real root: $\Delta=16\cdot\mathrm{disc}(\text{quadratic factor})\cdot(\text{quadratic factor at }e)^2$ | [lean](LCProbe_probe_count3.lean) · [out](LCProbe_probe_count3.out) |
| `oval_eq_tail` | The bounded oval has the same period integral as the unbounded tail | [lean](LCProbe_probe_count4.lean) · [out](LCProbe_probe_count4.out) |
| `below_eq_tail` | With three real roots, the integral below the largest root is exactly the tail | [lean](LCProbe_probe_count4.lean) · [out](LCProbe_probe_count4.out) |

## Check it

In the pinned workspace of [REPLAY.md](../../../../../REPLAY.md):

```sh
lake env lean solve/strongbsd/fullbsd-20261221/lemmas/period-lattice/LCProbe_probe_half2.lean
```

The kernel prints `'_private.LCProbe_probe_half2.0.FullBSDQ.LC.tail_half_period' depends on axioms: [propext, Classical.choice, Quot.sound]`.
