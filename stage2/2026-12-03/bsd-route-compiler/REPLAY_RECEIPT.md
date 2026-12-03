# Fresh kernel replay and route-compiler receipt

Date: 2026-12-03 UTC. Existing imported olean artifacts; not a clean rebuild of their entire dependency trees.

## kernel

Exit: 0

~~~text
'BSDRoute.order_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'BSDRoute.assemble' depends on axioms: [propext, Classical.choice, Quot.sound]
'BSDRoute.decompose' depends on axioms: [propext, Classical.choice, Quot.sound]
'BSDRoute.exact_debt' depends on axioms: [propext, Classical.choice, Quot.sound]
'BSDRoute.finite_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'BSDRoute.assemble_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rat_weakBSD_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rat_continuation_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
'count_bridge_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'LFc_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
'GapDLoc.euler_inv_mul_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

## continuation

Exit: 0

~~~text
'cuspAF1_mult' depends on axioms: [propext, Classical.choice, Quot.sound]
'cusp_prime_power_rec1' depends on axioms: [propext, Classical.choice, Quot.sound]
'coeff_eq_off_bad1' depends on axioms: [propext, Classical.choice, Quot.sound]
'BSDRoute_cont_of_modularity1' depends on axioms: [propext, Classical.choice, Quot.sound]
'fc_modularity_false' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

## index

Exit: 0

~~~text
~~~

## continuation_index

Exit: 0

~~~text
'BSDRoute.cont_of_modularity' depends on axioms: [propext, Classical.choice, Quot.sound]
'BSDRoute.assemble_modularity' depends on axioms: [propext, Classical.choice, Quot.sound]
'BSDRoute.exact_rank_debt' depends on axioms: [propext, Classical.choice, Quot.sound]
'BSDRoute.all_orders_of_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

## threshold

Exit: 0

~~~text
'BSDRoute.indep_iff_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'BSDRoute.lower_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'BSDRoute.upper_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'BSDRoute.rank_threshold_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'BSDRoute.close_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

## probe

Exit: 0

~~~text
PROBE_JSON {"applied":true,"candidate":"BSDRoute.assemble","residual_goals":["BSDRoute.Cont E","BSDRoute.Lower E","BSDRoute.Upper E"]}
PROBE_JSON {"applied":true,"candidate":"BSDRoute.assemble_modularity","residual_goals":["modularity1 E","BSDRoute.Lower E","BSDRoute.Upper E"]}
PROBE_JSON {"applied":true,"candidate":"Rat_weakBSD_of_inputs","residual_goals":["ModularityConjecture.modularityConjecture E","∀ (N : ℕ+) (f : CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma0 ↑N)) 2),\n  ModularityConjecture.IsNormalisedEigenform f →\n    ∀ (S : Finset ℕ),\n      (∀ (n : ℕ), (∀ p ∈ S, ¬p ∣ n) → (LFc E) n = (cuspAF f) n) →\n        ∃ R, Meromorphic R ∧ ∀ (s : ℂ), 3 / 2 < s.re → ModularForm.L ⋯ f s * R s = WeierstrassCurve.LSeries E s","∀ (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = ↑(Module.finrank ℤ E.Point)"]}
PROBE_JSON {"applied":true,"candidate":"fc_route_collapses","residual_goals":["ModularityConjecture.modularityConjecture E"]}
PROBE_JSON {"applied":true,"candidate":"BSDRoute.assemble_witness","residual_goals":["HasseWeil.HasMeromorphicContinuation E ?L","↑(Module.finrank ℤ E.Point) ≤ meromorphicOrderAt ?L 1","meromorphicOrderAt ?L 1 ≤ ↑(Module.finrank ℤ E.Point)","ℂ → ℂ"]}
PROBE_JSON {"applied":false,"candidate":"BSDRoute.decompose"}
~~~

## Route compiler regression checks
~~~text
self-tests PASS: no circular route, no malformed modularity route, no hypothesis laundering
live residual assertions PASS
~~~

## Receipt statistics
24 indexed declarations, all standard axioms; 946 unique directly used constant names; 6 probes (5 applicable, 2 with impossible FC modularity premise).
12,610 unique source hashes; 9,111 historical receipt rows. Not all BSD-specific and not a theorem count.
Exact S84 snapshot and full inventory, kernel logs, compiled local modules, and SHA manifest are on the shared box.
