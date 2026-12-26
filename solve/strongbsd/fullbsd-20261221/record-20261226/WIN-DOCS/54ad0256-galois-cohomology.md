# Galois cohomology for strong BSD: from the δ map to Mazur's control theorem, on the Lean kernel

Session 54ad0256, 2026-12-25. Every result below is checked by the Lean kernel with **0 `sorry`**. Each uses exactly the three standard axioms `[propext, Classical.choice, Quot.sound]`.

## The wins

**1. Continuous Galois cohomology has its long exact sequence.** Mathlib's continuous cohomology had none; now there is one.
- For any short exact sequence 0 → A → B → C → 0 of discrete G-modules (G any topological group, e.g. Gal(ℚ̄/ℚ)), there is a connecting map δ : C^G → H¹(G, A).
- The sequence 0 → A^G → B^G → C^G → H¹(A) → H¹(B) → H¹(C) is exact.

**2. The Kummer map and the descent sequence hold with no hypothesis.**
- E(K)/nE(K) ↪ H¹(G_K, E[n]).
- For every elliptic curve over a characteristic-0 field (ℚ and every number field included) and every n ≠ 0:
  **0 → E(K)/nE(K) → Sel⁽ⁿ⁾(E/K) → Ш(E/K)[n] → 0**
- The divisibility of E(K̄) it needs comes from the TauCeti isogeny theory.

**3. #E(K̄)[m] = m²** in characteristic 0, for every m ≠ 0, over K̄ and over L̄ for any characteristic-0 L.

**4. Base change up a tower, in the library's own objects.**
- E(K̄) restricted to G_L is isomorphic to E_L(L̄) as topological representations.
- Restriction carries the library's `tateShafarevich` and Sel⁽ⁿ⁾ from K to L, at every infinite and finite place.
- Selmer and Ш groups map up any tower of number fields.

**5. Mazur's control theorem over any ℤ_p-extension**, for E over a characteristic-0 field. Consider the map
  Sel^{p^k}(E/K) → Sel^{p^k}(E/K_∞)^Γ
- Its **kernel has at most p^{2k} elements**, the same bound at every layer.
- Its **cokernel is at most the local kernel #ker γ**.
- These inputs are proved on the kernel along the way:
  - inflation–restriction;
  - H¹ of a topologically cyclic group (#H¹(Γ, B) ≤ #B);
  - **H²(Γ, ·) = 0** (restriction onto the Γ-invariants is surjective);
  - **projectivity of ℤ_p** (every ℤ_p-quotient of a profinite group splits, G = N ⋊ ℤ_p);
  - profiniteness of G_K.

**6. The local kernel is bounded by m² times a points term.** At each place,
  #ker(H¹(L_v, E)[m] → H¹(L_{∞,w}, E)) ≤ m² · #(E(L_{∞,w}) / (E(L_v) + m·E(L_{∞,w})))

## Every kernel-checked result

Repo folder: `oracle/evidence/solve-strongbsd-20261221/logs/selmer/`. Each file inlines the ones before it, so each file checks standalone.

### SEL1–SEL5: δ map, Kummer, Selmer and Ш, and the descent sequence
| File (sha256 prefix) | Theorems |
|---|---|
| `SEL1_delta_LES.lean` (7686202a) | `delta`, `delta_eq`, `exact_A`, `exact_B`, `exact_C`, `exact_H1A`, `exact_H1B` |
| `SEL2_kummer.lean` (a1f709ec) | `kummer_shortExact`, `kummer_injective`, `kummerDelta_eq`, `galDiscrete`, `toInv_surjective` (E(K) = E(K̄)^{G_K}), `kummerEC_injective`, `kummerEK_injective` |
| `SEL3_selmer_sha.lean` (89881cb1) | `delta_natural`, `H1map_H1pair`, `mem_selmer_iff_kummer`, `selmer_exact`, `selToSha_nsmul`, `selToSha_onto` |
| `SEL4_ec_selmer.lean` (6540c046) | `galDiscreteL`, `locCompat`, `ecKummerSel_injective`, `ec_selmer_exact`, `ec_selToSha_nsmul`, `ec_selToSha_onto` |
| `SEL5_descent_unconditional.lean` (b97f3b32) | `ebar_divisible`, **`ec_descent_sequence`**, `kummer_EK_injective_charZero` |

### SEL6–SEL8 and SEL10: base change and the tower, in the library picture
| File (sha256 prefix) | Theorems |
|---|---|
| `SEL6_basechange.lean` (43b5916d) | `ι_surjective`, `eB_intertwines`, `eB_surjective`, **`bcIso`**, `eval_map`, `resBC_local_zero` |
| `SEL7_sha_basechange.lean` (9a18c024) | **`resBC_sha`** (Ш(E/K) → Ш(E_L/L), all places) |
| `SEL8_selmer_basechange.lean` (08648ca8) | `inclH_torsRes`, **`torsRes_selmer`** |
| `SEL10_selmer_tower.lean` (797b5f93) | `Etow`, `selStep_mem`, `selIter_mem`, `shaStep_mem`, `step_compat` |

### SEL9 and SEL11–SEL14: the control theorem
| File (sha256 prefix) | Theorems |
|---|---|
| `SEL9_control_kernel.lean` (34057478) | `infH_injective`, `infres_exact`, `card_H1_le`, `card_ker_resH_le`, **`card_tors`** (#E[m] = m²), **`ec_control_kernel`**, `ec_selmer_control_kernel` |
| `SEL11_control_cokernel.lean` (eb04ac06) | `resH_conj`, `ctrl`, **`control_cokernel`**, `control_kernel_le`, `ec_control` |
| `SEL12_h2_vanish.lean` (60c76d62) | `act_eq`, `W_mul`, `Phi_all`, `extZ_crossed`, **`resInv_surjective_split`** (H² = 0), `ec_control_split` |
| `SEL13_zp_splitting.lean` (d95d1512) | `exists_prop_lift`, `Csub_disj`, **`splitOfZp`** (projectivity of ℤ_p), `cycOfZp`, `absGal_sep`, **`ec_control_Zp_galois`** |
| `SEL14_local_kernel.lean` (bf715892) | `card_le_of_fibers`, `tors_lift`, **`local_snake`**, `card_torsL`, **`ec_local_kernel`** |

Each `.lean` file has a `.kernel.txt` beside it. It holds the kernel's own output, including the `#print axioms` lines.

## Ledger keys (vvc_ledger, each banked from its kernel output file)
`strongbsd/selmer-delta-les`, `strongbsd/selmer-kummer-map`, `strongbsd/selmer-sha-sequence`, `strongbsd/selmer-sha-ec-sequence` (two rows: conditional, then unconditional), `strongbsd/basechange-galrep-iso`, `strongbsd/basechange-sha`, `strongbsd/basechange-selmer`, `strongbsd/control-kernel`, `strongbsd/selmer-tower`, `strongbsd/control-cokernel`, `strongbsd/h2-vanish-split`, `strongbsd/zp-splitting`, `strongbsd/local-kernel`.

Three entries are on the finds ledger: the δ/Kummer brick, the Selmer–Sha sequence, and the control kernel.

## What is still open, exactly as the kernel states it

The control theorem `ec_control_Zp_galois` takes one hypothesis on the local side:

```lean
[Finite γ.ker]
-- γ : (∀ v, H1 (absoluteGaloisGroup (Lv v)) (EbarL W (Lv v))) →+ (∀ w, H1 (H₂ w) (M₂ w)),
-- with the square hsq : ∀ h, lamN (p^k) N hc₂ (resInv N h) = γ (lamG (p^k) _ h)
```

`ec_local_kernel` reduces each local factor to one points term, the **points defect**:

```lean
[Finite (ptsDefect (B := EbarL W L) m N')]
-- ptsDefect n N' = inv N' (mulRange B n) ⧸ ((resPts n N').range ⊔ (invMap (mulN N' B n)).range)
--               = E(L_{∞,w}) / (E(L_v) + m·E(L_{∞,w}))
```

The open problem is to bound #(points defect). At primes away from p this needs Lang's theorem and Tamagawa numbers. At ordinary primes above p it needs the formal group and universal norms. After that, the per-place bounds are assembled into γ, with the decomposition groups N'_w as data.

## Where everything lives

- **Repo:** `oracle/evidence/solve-strongbsd-20261221/logs/selmer/`. That folder holds:
  - SEL1–SEL14 `.lean` files and their `.kernel.txt` outputs;
  - `HANDOVER-selmer-delta-kummer-20261225.md`, the full technical hand-over;
  - `scratch-54ad0256/`, every draft, ledger row and fire log from the session scratchpad (62 files).
- **Backblaze B2:** `b2://oracle-data-corpus/datasets/data-bridge/solve-oraclehope/strongbsd-selmer-54ad0256/`. It holds the same 91 files, uploaded by `oracle/tools/oh_solve_offload.py`.
  - B2 checked each file's size and sha256 by HEAD before the Netcup staging copy was dropped.
  - All 91 manifest hashes match the local sha256 list. Nothing local was deleted.

## Regenerating each headline

**Files that need only Mathlib and OAI** (SEL1–SEL4, SEL6–SEL8, SEL10), run from the repo root:

```bash
python oracle/frontier_formalizer/offense_probe.py ask --root oracle/evidence/solve-strongbsd-20261221 oracle/evidence/solve-strongbsd-20261221/logs/selmer/SEL1_delta_LES.lean
```
For another file, swap in its name.

**Files that use TauCeti** (SEL5, SEL9, SEL11–SEL14) need the private overlay `/root/c16_build` on Vast 67380529. Swap in the file name:

```bash
F=oracle/evidence/solve-strongbsd-20261221/logs/selmer/SEL13_zp_splitting.lean; scp -P 15138 -i ~/.ssh/oracle_vast_ed25519 $F root@ssh6.vast.ai:/tmp/x.lean && ssh -p 15138 -i ~/.ssh/oracle_vast_ed25519 root@ssh6.vast.ai 'cd /root/oai/lean && export PATH=/root/.elan/bin:$PATH && LEAN_PATH=/root/c16_build:$(lake env printenv LEAN_PATH) lean /tmp/x.lean'
```

**Which file proves each headline:**
| Headline | File | Theorem |
|---|---|---|
| δ map and exactness | SEL1 | `exact_H1A` |
| Unconditional descent sequence | SEL5 | `ec_descent_sequence` |
| #E[m] = m² | SEL9 | `card_tors` |
| Base-change iso | SEL6 | `bcIso` |
| Ш maps up | SEL7 | `resBC_sha` |
| H² = 0 | SEL12 | `resInv_surjective_split` |
| ℤ_p splitting and the control theorem | SEL13 | `ec_control_Zp_galois` |
| Local kernel bound | SEL14 | `ec_local_kernel` |

A healthy run ends with the `#print axioms` lines showing `[propext, Classical.choice, Quot.sound]`, and the overlay run ends with `EXIT 0`.
