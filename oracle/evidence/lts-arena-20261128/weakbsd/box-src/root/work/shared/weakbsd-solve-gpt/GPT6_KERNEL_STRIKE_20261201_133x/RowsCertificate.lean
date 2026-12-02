import RowsCore
import CellRealSound
import Mathlib
/-!
Promote ALL independently kernel-decided 617 fixed-point cell inequalities
from the 31 witness blocks to corresponding sound real lower bounds.
No reliance on generated numbers beyond their proved integer inequalities.
-/
namespace GPT6Strike
open FearlessGridWitness
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000


private theorem valid_prefix_0 :
  ∀ v ∈ FearlessGridWitness.cells0, FearlessGridWitness.valid v :=
  FearlessGridWitness.cells0_valid

private theorem valid_prefix_1 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_0, FearlessGridWitness.cells1_valid⟩

private theorem valid_prefix_2 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_1, FearlessGridWitness.cells2_valid⟩

private theorem valid_prefix_3 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_2, FearlessGridWitness.cells3_valid⟩

private theorem valid_prefix_4 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_3, FearlessGridWitness.cells4_valid⟩

private theorem valid_prefix_5 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_4, FearlessGridWitness.cells5_valid⟩

private theorem valid_prefix_6 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_5, FearlessGridWitness.cells6_valid⟩

private theorem valid_prefix_7 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_6, FearlessGridWitness.cells7_valid⟩

private theorem valid_prefix_8 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7 ++ FearlessGridWitness.cells8),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_7, FearlessGridWitness.cells8_valid⟩

private theorem valid_prefix_9 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7 ++ FearlessGridWitness.cells8 ++ FearlessGridWitness.cells9),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_8, FearlessGridWitness.cells9_valid⟩

private theorem valid_prefix_10 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7 ++ FearlessGridWitness.cells8 ++ FearlessGridWitness.cells9 ++ FearlessGridWitness.cells10),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_9, FearlessGridWitness.cells10_valid⟩

private theorem valid_prefix_11 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7 ++ FearlessGridWitness.cells8 ++ FearlessGridWitness.cells9 ++ FearlessGridWitness.cells10 ++ FearlessGridWitness.cells11),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_10, FearlessGridWitness.cells11_valid⟩

private theorem valid_prefix_12 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7 ++ FearlessGridWitness.cells8 ++ FearlessGridWitness.cells9 ++ FearlessGridWitness.cells10 ++ FearlessGridWitness.cells11 ++ FearlessGridWitness.cells12),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_11, FearlessGridWitness.cells12_valid⟩

private theorem valid_prefix_13 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7 ++ FearlessGridWitness.cells8 ++ FearlessGridWitness.cells9 ++ FearlessGridWitness.cells10 ++ FearlessGridWitness.cells11 ++ FearlessGridWitness.cells12 ++ FearlessGridWitness.cells13),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_12, FearlessGridWitness.cells13_valid⟩

private theorem valid_prefix_14 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7 ++ FearlessGridWitness.cells8 ++ FearlessGridWitness.cells9 ++ FearlessGridWitness.cells10 ++ FearlessGridWitness.cells11 ++ FearlessGridWitness.cells12 ++ FearlessGridWitness.cells13 ++ FearlessGridWitness.cells14),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_13, FearlessGridWitness.cells14_valid⟩

private theorem valid_prefix_15 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7 ++ FearlessGridWitness.cells8 ++ FearlessGridWitness.cells9 ++ FearlessGridWitness.cells10 ++ FearlessGridWitness.cells11 ++ FearlessGridWitness.cells12 ++ FearlessGridWitness.cells13 ++ FearlessGridWitness.cells14 ++ FearlessGridWitness.cells15),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_14, FearlessGridWitness.cells15_valid⟩

private theorem valid_prefix_16 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7 ++ FearlessGridWitness.cells8 ++ FearlessGridWitness.cells9 ++ FearlessGridWitness.cells10 ++ FearlessGridWitness.cells11 ++ FearlessGridWitness.cells12 ++ FearlessGridWitness.cells13 ++ FearlessGridWitness.cells14 ++ FearlessGridWitness.cells15 ++ FearlessGridWitness.cells16),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_15, FearlessGridWitness.cells16_valid⟩

private theorem valid_prefix_17 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7 ++ FearlessGridWitness.cells8 ++ FearlessGridWitness.cells9 ++ FearlessGridWitness.cells10 ++ FearlessGridWitness.cells11 ++ FearlessGridWitness.cells12 ++ FearlessGridWitness.cells13 ++ FearlessGridWitness.cells14 ++ FearlessGridWitness.cells15 ++ FearlessGridWitness.cells16 ++ FearlessGridWitness.cells17),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_16, FearlessGridWitness.cells17_valid⟩

private theorem valid_prefix_18 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7 ++ FearlessGridWitness.cells8 ++ FearlessGridWitness.cells9 ++ FearlessGridWitness.cells10 ++ FearlessGridWitness.cells11 ++ FearlessGridWitness.cells12 ++ FearlessGridWitness.cells13 ++ FearlessGridWitness.cells14 ++ FearlessGridWitness.cells15 ++ FearlessGridWitness.cells16 ++ FearlessGridWitness.cells17 ++ FearlessGridWitness.cells18),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_17, FearlessGridWitness.cells18_valid⟩

private theorem valid_prefix_19 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7 ++ FearlessGridWitness.cells8 ++ FearlessGridWitness.cells9 ++ FearlessGridWitness.cells10 ++ FearlessGridWitness.cells11 ++ FearlessGridWitness.cells12 ++ FearlessGridWitness.cells13 ++ FearlessGridWitness.cells14 ++ FearlessGridWitness.cells15 ++ FearlessGridWitness.cells16 ++ FearlessGridWitness.cells17 ++ FearlessGridWitness.cells18 ++ FearlessGridWitness.cells19),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_18, FearlessGridWitness.cells19_valid⟩

private theorem valid_prefix_20 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7 ++ FearlessGridWitness.cells8 ++ FearlessGridWitness.cells9 ++ FearlessGridWitness.cells10 ++ FearlessGridWitness.cells11 ++ FearlessGridWitness.cells12 ++ FearlessGridWitness.cells13 ++ FearlessGridWitness.cells14 ++ FearlessGridWitness.cells15 ++ FearlessGridWitness.cells16 ++ FearlessGridWitness.cells17 ++ FearlessGridWitness.cells18 ++ FearlessGridWitness.cells19 ++ FearlessGridWitness.cells20),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_19, FearlessGridWitness.cells20_valid⟩

private theorem valid_prefix_21 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7 ++ FearlessGridWitness.cells8 ++ FearlessGridWitness.cells9 ++ FearlessGridWitness.cells10 ++ FearlessGridWitness.cells11 ++ FearlessGridWitness.cells12 ++ FearlessGridWitness.cells13 ++ FearlessGridWitness.cells14 ++ FearlessGridWitness.cells15 ++ FearlessGridWitness.cells16 ++ FearlessGridWitness.cells17 ++ FearlessGridWitness.cells18 ++ FearlessGridWitness.cells19 ++ FearlessGridWitness.cells20 ++ FearlessGridWitness.cells21),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_20, FearlessGridWitness.cells21_valid⟩

private theorem valid_prefix_22 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7 ++ FearlessGridWitness.cells8 ++ FearlessGridWitness.cells9 ++ FearlessGridWitness.cells10 ++ FearlessGridWitness.cells11 ++ FearlessGridWitness.cells12 ++ FearlessGridWitness.cells13 ++ FearlessGridWitness.cells14 ++ FearlessGridWitness.cells15 ++ FearlessGridWitness.cells16 ++ FearlessGridWitness.cells17 ++ FearlessGridWitness.cells18 ++ FearlessGridWitness.cells19 ++ FearlessGridWitness.cells20 ++ FearlessGridWitness.cells21 ++ FearlessGridWitness.cells22),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_21, FearlessGridWitness.cells22_valid⟩

private theorem valid_prefix_23 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7 ++ FearlessGridWitness.cells8 ++ FearlessGridWitness.cells9 ++ FearlessGridWitness.cells10 ++ FearlessGridWitness.cells11 ++ FearlessGridWitness.cells12 ++ FearlessGridWitness.cells13 ++ FearlessGridWitness.cells14 ++ FearlessGridWitness.cells15 ++ FearlessGridWitness.cells16 ++ FearlessGridWitness.cells17 ++ FearlessGridWitness.cells18 ++ FearlessGridWitness.cells19 ++ FearlessGridWitness.cells20 ++ FearlessGridWitness.cells21 ++ FearlessGridWitness.cells22 ++ FearlessGridWitness.cells23),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_22, FearlessGridWitness.cells23_valid⟩

private theorem valid_prefix_24 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7 ++ FearlessGridWitness.cells8 ++ FearlessGridWitness.cells9 ++ FearlessGridWitness.cells10 ++ FearlessGridWitness.cells11 ++ FearlessGridWitness.cells12 ++ FearlessGridWitness.cells13 ++ FearlessGridWitness.cells14 ++ FearlessGridWitness.cells15 ++ FearlessGridWitness.cells16 ++ FearlessGridWitness.cells17 ++ FearlessGridWitness.cells18 ++ FearlessGridWitness.cells19 ++ FearlessGridWitness.cells20 ++ FearlessGridWitness.cells21 ++ FearlessGridWitness.cells22 ++ FearlessGridWitness.cells23 ++ FearlessGridWitness.cells24),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_23, FearlessGridWitness.cells24_valid⟩

private theorem valid_prefix_25 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7 ++ FearlessGridWitness.cells8 ++ FearlessGridWitness.cells9 ++ FearlessGridWitness.cells10 ++ FearlessGridWitness.cells11 ++ FearlessGridWitness.cells12 ++ FearlessGridWitness.cells13 ++ FearlessGridWitness.cells14 ++ FearlessGridWitness.cells15 ++ FearlessGridWitness.cells16 ++ FearlessGridWitness.cells17 ++ FearlessGridWitness.cells18 ++ FearlessGridWitness.cells19 ++ FearlessGridWitness.cells20 ++ FearlessGridWitness.cells21 ++ FearlessGridWitness.cells22 ++ FearlessGridWitness.cells23 ++ FearlessGridWitness.cells24 ++ FearlessGridWitness.cells25),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_24, FearlessGridWitness.cells25_valid⟩

private theorem valid_prefix_26 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7 ++ FearlessGridWitness.cells8 ++ FearlessGridWitness.cells9 ++ FearlessGridWitness.cells10 ++ FearlessGridWitness.cells11 ++ FearlessGridWitness.cells12 ++ FearlessGridWitness.cells13 ++ FearlessGridWitness.cells14 ++ FearlessGridWitness.cells15 ++ FearlessGridWitness.cells16 ++ FearlessGridWitness.cells17 ++ FearlessGridWitness.cells18 ++ FearlessGridWitness.cells19 ++ FearlessGridWitness.cells20 ++ FearlessGridWitness.cells21 ++ FearlessGridWitness.cells22 ++ FearlessGridWitness.cells23 ++ FearlessGridWitness.cells24 ++ FearlessGridWitness.cells25 ++ FearlessGridWitness.cells26),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_25, FearlessGridWitness.cells26_valid⟩

private theorem valid_prefix_27 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7 ++ FearlessGridWitness.cells8 ++ FearlessGridWitness.cells9 ++ FearlessGridWitness.cells10 ++ FearlessGridWitness.cells11 ++ FearlessGridWitness.cells12 ++ FearlessGridWitness.cells13 ++ FearlessGridWitness.cells14 ++ FearlessGridWitness.cells15 ++ FearlessGridWitness.cells16 ++ FearlessGridWitness.cells17 ++ FearlessGridWitness.cells18 ++ FearlessGridWitness.cells19 ++ FearlessGridWitness.cells20 ++ FearlessGridWitness.cells21 ++ FearlessGridWitness.cells22 ++ FearlessGridWitness.cells23 ++ FearlessGridWitness.cells24 ++ FearlessGridWitness.cells25 ++ FearlessGridWitness.cells26 ++ FearlessGridWitness.cells27),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_26, FearlessGridWitness.cells27_valid⟩

private theorem valid_prefix_28 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7 ++ FearlessGridWitness.cells8 ++ FearlessGridWitness.cells9 ++ FearlessGridWitness.cells10 ++ FearlessGridWitness.cells11 ++ FearlessGridWitness.cells12 ++ FearlessGridWitness.cells13 ++ FearlessGridWitness.cells14 ++ FearlessGridWitness.cells15 ++ FearlessGridWitness.cells16 ++ FearlessGridWitness.cells17 ++ FearlessGridWitness.cells18 ++ FearlessGridWitness.cells19 ++ FearlessGridWitness.cells20 ++ FearlessGridWitness.cells21 ++ FearlessGridWitness.cells22 ++ FearlessGridWitness.cells23 ++ FearlessGridWitness.cells24 ++ FearlessGridWitness.cells25 ++ FearlessGridWitness.cells26 ++ FearlessGridWitness.cells27 ++ FearlessGridWitness.cells28),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_27, FearlessGridWitness.cells28_valid⟩

private theorem valid_prefix_29 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7 ++ FearlessGridWitness.cells8 ++ FearlessGridWitness.cells9 ++ FearlessGridWitness.cells10 ++ FearlessGridWitness.cells11 ++ FearlessGridWitness.cells12 ++ FearlessGridWitness.cells13 ++ FearlessGridWitness.cells14 ++ FearlessGridWitness.cells15 ++ FearlessGridWitness.cells16 ++ FearlessGridWitness.cells17 ++ FearlessGridWitness.cells18 ++ FearlessGridWitness.cells19 ++ FearlessGridWitness.cells20 ++ FearlessGridWitness.cells21 ++ FearlessGridWitness.cells22 ++ FearlessGridWitness.cells23 ++ FearlessGridWitness.cells24 ++ FearlessGridWitness.cells25 ++ FearlessGridWitness.cells26 ++ FearlessGridWitness.cells27 ++ FearlessGridWitness.cells28 ++ FearlessGridWitness.cells29),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_28, FearlessGridWitness.cells29_valid⟩

private theorem valid_prefix_30 :
  ∀ v ∈ (FearlessGridWitness.cells0 ++ FearlessGridWitness.cells1 ++ FearlessGridWitness.cells2 ++ FearlessGridWitness.cells3 ++ FearlessGridWitness.cells4 ++ FearlessGridWitness.cells5 ++ FearlessGridWitness.cells6 ++ FearlessGridWitness.cells7 ++ FearlessGridWitness.cells8 ++ FearlessGridWitness.cells9 ++ FearlessGridWitness.cells10 ++ FearlessGridWitness.cells11 ++ FearlessGridWitness.cells12 ++ FearlessGridWitness.cells13 ++ FearlessGridWitness.cells14 ++ FearlessGridWitness.cells15 ++ FearlessGridWitness.cells16 ++ FearlessGridWitness.cells17 ++ FearlessGridWitness.cells18 ++ FearlessGridWitness.cells19 ++ FearlessGridWitness.cells20 ++ FearlessGridWitness.cells21 ++ FearlessGridWitness.cells22 ++ FearlessGridWitness.cells23 ++ FearlessGridWitness.cells24 ++ FearlessGridWitness.cells25 ++ FearlessGridWitness.cells26 ++ FearlessGridWitness.cells27 ++ FearlessGridWitness.cells28 ++ FearlessGridWitness.cells29 ++ FearlessGridWitness.cells30),
    FearlessGridWitness.valid v :=
  (List.forall_mem_append).2 ⟨valid_prefix_29, FearlessGridWitness.cells30_valid⟩

theorem E2605_witness_all_rows_valid :
    ∀ v ∈ FearlessGridWitness.rows, FearlessGridWitness.valid v := by
  exact valid_prefix_30

/-- The actual, full witness record inherits the real-number lower
inequality from exact integer validity. -/
theorem E2605_witness_all_real_lower :
    ∀ v ∈ FearlessGridWitness.rows,
      ((v.d:ℝ)/(FearlessGridWitness.S:ℝ)) ≤
      (((v.b-v.a:ℤ):ℝ)/(FearlessGridWitness.S:ℝ)) *
      ((((v.p-v.n:ℤ):ℝ)/(FearlessGridWitness.S:ℝ))-1/10000) *
      (if 0 ≤ (((v.p-v.n:ℤ):ℝ)/(FearlessGridWitness.S:ℝ))-1/10000
        then ((v.l:ℝ)/(FearlessGridWitness.S:ℝ))
        else ((v.u:ℝ)/(FearlessGridWitness.S:ℝ))) := by
  intro v hv
  exact valid_cell_real_lower v (E2605_witness_all_rows_valid v hv)

/-- Consequently the *sum* of those real interval lower expressions is
strictly larger than 1. This closes the whole 617-panel positivity
algebra; analytic endpoint enclosures remain separately required. -/
theorem E2605_witness_real_panels_sum_gt_one :
    (1:ℝ) <
      (FearlessGridWitness.rows.map (fun v =>
        (((v.b-v.a:ℤ):ℝ)/(FearlessGridWitness.S:ℝ)) *
        ((((v.p-v.n:ℤ):ℝ)/(FearlessGridWitness.S:ℝ))-1/10000) *
        (if 0 ≤ (((v.p-v.n:ℤ):ℝ)/(FearlessGridWitness.S:ℝ))-1/10000
          then ((v.l:ℝ)/(FearlessGridWitness.S:ℝ))
          else ((v.u:ℝ)/(FearlessGridWitness.S:ℝ))))).sum := by
  exact E2605_witness_real_dominance _ E2605_witness_all_real_lower

#print axioms E2605_witness_all_rows_valid
#print axioms E2605_witness_all_real_lower
#print axioms E2605_witness_real_panels_sum_gt_one
end GPT6Strike
