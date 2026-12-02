import HeegnerPointTrace
import Mathlib.Analysis.Complex.Liouville
/-! Remove the pole in the inverse, reduce to a compact square, and apply Liouville. -/
namespace GPT62Night
open Complex Filter Set PeriodPair FearlessGeometry
open scoped Topology
set_option maxHeartbeats 10000000
noncomputable def poleInv (u z : ℂ) : ℂ := by
  classical
  exact
  if z ∈ square.lattice then 0 else (X0 square z-u)⁻¹
theorem poleInv_zero (u : ℂ) : poleInv u 0=0 := by simp [poleInv]
theorem poleInv_period (u z : ℂ) (l : square.lattice) :
    poleInv u (z+l)=poleInv u z := by
  have he : z+(l:ℂ)∈square.lattice ↔ z∈square.lattice := by
    constructor
    · intro h
      simpa using sub_mem h l.property
    · intro h
      exact add_mem h l.property
  unfold poleInv
  rw [he]
  unfold X0
  rw [square.weierstrassP_add_coe]
theorem poleInv_analytic_zero (u:ℂ) : AnalyticAt ℂ (poleInv u) 0 := by
  have hD := den_analytic square u
  have ha : AnalyticAt ℂ (fun z:ℂ => z^2/den square u z) 0 :=
    (analyticAt_id.pow 2).div hD (by simp [den_zero])
  apply ha.congr
  have h := square.compl_lattice_sdiff_singleton_mem_nhds 0
  filter_upwards [h,hD.continuousAt.eventually_ne (show den square u 0≠0 by simp [den_zero])] with z hz hd
  by_cases h0:z=0
  · subst z
    simp [poleInv_zero,den_zero]
  · have hnot : z∉square.lattice := by
      intro hh
      exact hz ⟨hh,h0⟩
    rw [poleInv,if_neg hnot]
    have he : X0 square z-u=den square u z/z^2 := by
      unfold X0
      rw [raw_expansion]
      unfold den
      field_simp [h0] <;> ring
    rw [he,inv_div]
theorem poleInv_entire (u:ℂ) (hu:∀ z:ℂ, z∉square.lattice → X0 square z≠u) :
    Differentiable ℂ (poleInv u) := by
  intro z
  apply AnalyticAt.differentiableAt
  by_cases hz:z∈square.lattice
  · have hf : AnalyticAt ℂ (fun w:ℂ => w-z) z := by fun_prop
    have hg : AnalyticAt ℂ (poleInv u) ((fun w:ℂ => w-z) z) := by simpa using poleInv_analytic_zero u
    apply (AnalyticAt.comp (g:=poleInv u) (f:=fun w:ℂ => w-z) hg hf).congr
    filter_upwards [] with w
    change poleInv u (w-z)=poleInv u w
    have hh := poleInv_period u (w-z) ⟨z,hz⟩
    simpa using hh.symm
  · have hf : AnalyticAt ℂ (fun w:ℂ => X0 square w-u) z :=
      (square.analyticOnNhd_weierstrassP z hz).sub analyticAt_const
    apply (hf.inv (sub_ne_zero.mpr (hu z hz))).congr
    filter_upwards [square.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    simp [poleInv,show w∉square.lattice from hw]
theorem square_reduce (z:ℂ) : ∃ w:ℂ, ‖w‖≤2 ∧ z-w∈square.lattice := by
  let a : ℤ := ⌊z.re⌋
  let b : ℤ := ⌊z.im⌋
  let l : ℂ := (a:ℂ)+(b:ℂ)*I
  refine ⟨z-l,?_,?_⟩
  · have ha1 : (a:ℝ)≤z.re := Int.floor_le _
    have ha2 : z.re<(a:ℝ)+1 := Int.lt_floor_add_one _
    have hb1 : (b:ℝ)≤z.im := Int.floor_le _
    have hb2 : z.im<(b:ℝ)+1 := Int.lt_floor_add_one _
    have hr : (z-l).re=z.re-a := by simp [l,Complex.mul_re]
    have hi : (z-l).im=z.im-b := by simp [l,Complex.mul_im]
    calc
      ‖z-l‖ ≤ |(z-l).re|+|(z-l).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 := by rw [hr,hi,abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]; linarith
  · have he : z-(z-l)=l := by ring
    rw [he,PeriodPair.mem_lattice]
    exact ⟨a,b,by simp [square,l]⟩
theorem square_wp_surj (u:ℂ) : ∃ z:ℂ, z∉square.lattice ∧ X0 square z=u := by
  by_contra! h
  have hf := poleInv_entire u h
  have hb : Bornology.IsBounded (Set.range (poleInv u)) := by
    apply ((isCompact_closedBall (0:ℂ) 2).image hf.continuous).isBounded.subset
    rintro x ⟨z,rfl⟩
    obtain ⟨w,hw,hl⟩ := square_reduce z
    refine ⟨w,by simpa [Metric.mem_closedBall,dist_zero_right] using hw,?_⟩
    have hh := poleInv_period u w ⟨z-w,hl⟩
    simpa [show w+(z-w)=z by ring] using hh.symm
  obtain ⟨z,hz⟩ := (near_zero_off_lattice square).exists
  have he := hf.apply_eq_apply_of_bounded hb z 0
  rw [poleInv_zero,poleInv,if_neg hz] at he
  exact (inv_ne_zero (sub_ne_zero.mpr (h z hz))) he
#print axioms square_wp_surj
end GPT62Night
