module

public import MAKH.CTWRealReg
public import MAKH.DifferenceCoefficientsHolder

@[expose] public section
noncomputable section
open Metric Set Filter Topology
open scoped NNReal ContDiff
namespace MAKH.Boot

variable {V Z : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {p : V} {z : V → Z} {u : V → ℝ} {U : Set V} {α : ℝ≥0}

omit [InnerProductSpace ℝ V] [NormedSpace ℝ Z] in
theorem LocalHolder.prod_mk {Y : Type} [NormedAddCommGroup Y] {g : V → Y}
    (hz : LocalHolder α U z) (hg : LocalHolder α U g) :
    LocalHolder α U (fun x => (z x,g x)) := by
  intro p hp
  obtain ⟨S,hS,K,hK⟩ := hz p hp
  obtain ⟨T,hT,L,hL⟩ := hg p hp
  refine ⟨S ∩ T,inter_mem hS hT,max K L, HolderOnWith.of_dist_le ?_⟩
  intro x hx y hy
  rw [Prod.dist_eq]
  exact max_le ((hK.mono_const (le_max_left K L)).dist_le hx.1 hy.1)
    ((hL.mono_const (le_max_right K L)).dist_le hx.2 hy.2)

/-- A common ball keeps the full state in the prescribed open
neighborhood and controls z, Du and both derivatives needed for the
difference quotient, with a single Hölder exponent. -/
theorem local_state (hα : 0 < α) (hα' : α < 1) (ho : IsOpen U) (hp : p ∈ U)
    (hz : ContDiffOn ℝ 1 z U) (hdz : LocalHolder α U (fderiv ℝ z))
    (hu : ContDiffOn ℝ 2 u U) (hdu : LocalHolder α U (fderiv ℝ (fderiv ℝ u)))
    {W : Set (Data V Z)} (hw : W ∈ 𝓝 (state z u p)) :
    ∃ R : ℝ, 0 < R ∧ ball p (3*R) ⊆ U ∧ MapsTo (state z u) (ball p (3*R)) W ∧
    ∃ N H M : ℝ≥0, HolderOnWith N α (state z u) (ball p (3*R)) ∧
      HolderOnWith H α (fderiv ℝ z) (ball p (3*R)) ∧
      (∀ x ∈ ball p (3*R), ‖fderiv ℝ z x‖ ≤ M ∧ ‖Jet.d2 u x‖ ≤ M) := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ u) U := hu.fderiv_of_isOpen ho (by norm_num)
  have hs : LocalHolder α U (state z u) := (LocalHolder.of_one hα'.le ho hz).prod_mk
    ((LocalHolder.of_one hα'.le ho h1).prod_mk hdu)
  obtain ⟨S,hS,N,hN⟩ := hs p hp
  obtain ⟨T,hT,H,hH⟩ := hdz p hp
  let M := max ‖fderiv ℝ z p‖₊ ‖Jet.d2 u p‖₊ + 1
  have hM : ‖fderiv ℝ z p‖ < (M:ℝ) ∧ ‖Jet.d2 u p‖ < (M:ℝ) := by
    simp only [M,NNReal.coe_add,NNReal.coe_max,coe_nnNorm,NNReal.coe_one]
    exact ⟨(le_max_left _ _).trans_lt (lt_add_one _),
      (le_max_right _ _).trans_lt (lt_add_one _)⟩
  have hW := (hN.continuousOn hα |>.continuousAt hS).eventually hw
  have hZ := (hH.continuousOn hα |>.continuousAt hT).norm.eventually (gt_mem_nhds hM.1)
  have hD := ((h1.contDiffAt (ho.mem_nhds hp)).continuousAt_fderiv (by simp)).norm.eventually
    (gt_mem_nhds hM.2)
  have he : ∀ᶠ x in 𝓝 p, x ∈ U ∧ state z u x ∈ W ∧ x ∈ S ∧ x ∈ T ∧
      ‖fderiv ℝ z x‖ ≤ (M:ℝ) ∧ ‖Jet.d2 u x‖ ≤ (M:ℝ) := by
    filter_upwards [ho.mem_nhds hp,hW,hS,hT,hZ,hD] with x hx hw' hs' ht' hz' hd'
    exact ⟨hx,hw',hs',ht',hz'.le,hd'.le⟩
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r/3,by positivity,?_⟩
  rw [show (3:ℝ)*(r/3)=r by ring]
  exact ⟨fun _ hx => (hr' hx).1,fun _ hx => (hr' hx).2.1,N,H,M,
    hN.mono (fun _ hx => (hr' hx).2.2.1),hH.mono (fun _ hx => (hr' hx).2.2.2.1),
    fun _ hx => (hr' hx).2.2.2.2⟩

end MAKH.Boot
