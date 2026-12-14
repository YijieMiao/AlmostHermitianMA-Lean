module

public import MAKH.TraceSchauderTools
public import MAKH.SharpAbsorb

@[expose] public section

noncomputable section
open Set Filter Topology Metric MAKH.Chart TauCeti.PDE
open scoped ContDiff NNReal
namespace MAKH.TraceSchauder

variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "X" => EuclideanSpace ℝ (Fin (n+1))
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

/-- A two-radius estimate for the seminorm of the Hessian. The free
interpolation length is a small fixed fraction of the radial gap. -/
theorem recursive_step (p : X) {R : ℝ} (_hR : 0 < R) (hR₁ : R ≤ 1)
    {α Ka : ℝ≥0} (hα : 0 < α) (hα' : α < 1)
    {l L B : ℝ} (hB : 0 ≤ B)
    {a : X → Matrix d d ℝ} {b : X → (X →L[ℝ] ℝ) →L[ℝ] ℝ}
    (he : UniformlyEllipticOn (closedBall p R) a l L)
    (ha : ∀ i j, HolderOnWith Ka α (fun z => a z i j) (closedBall p R))
    (hb : Frozen.Controlled b (closedBall p R) B) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ (M : ℝ≥0) (u f : X → ℝ),
    (∀ z ∈ closedBall p R, ContDiffAt ℝ 2 u z) →
    (∀ z ∈ closedBall p R, |u z| ≤ M) →
    HolderOnWith M α f (closedBall p R) →
    (∀ z ∈ closedBall p R, Sharp.pair (a z) (Sharp.N u z) + b z (fderiv ℝ u z) = f z) →
    ∀ s t : ℝ, 3*R/4 ≤ s → s < t → t ≤ R →
    ∀ H : ℝ≥0, HolderOnWith H α (iteratedFDeriv ℝ 2 u) (closedBall p t) →
    HolderOnWith (1/2*(H:ℝ) + A*M*(t-s)^(-(2+(α:ℝ))) + C*M).toNNReal α
      (iteratedFDeriv ℝ 2 u) (closedBall p s) := by
  obtain ⟨C,hC,hsch⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_of_mul_rpow_le
      (n:=n) hα hα' l L Ka
  obtain ⟨κ,hκ,hκ₁,hsmall⟩ := choose_fraction (show 0 < (α:ℝ) from hα) (C*(2*B)+2)
  let A := (C+(C*(2*B)+2)*2/κ^2) * (1/4:ℝ)^(-(2+(α:ℝ)))
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A,C,hA,hC,?_⟩
  intro M u f hu hm hf heq s t hs hst ht H hh
  let r := 1/4 * (t-s)
  have hr : 0 < r := mul_pos (by norm_num) (sub_pos.mpr hst)
  have hr₁ : r ≤ 1 := by unfold r; linarith only [hR₁,hst,ht,hs]
  have hr₂ : 4*r ≤ 1 := by unfold r; linarith only [hR₁,hst,ht,hs]
  have hgap : s+4*r = t := by unfold r; ring
  let E := 2*(M:ℝ)/(κ*r)^2 + 3*(H:ℝ)*(κ*r)^(α:ℝ)
  have hE : 0 ≤ E := by unfold E; positivity
  let U := {z | ContDiffAt ℝ 2 u z}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun z hz ↦
    (show ContDiffAt ℝ 2 u z from hz).eventually (by simp)
  have huc : ContDiffOn ℝ 2 u U := ho.contDiffOn_iff.mpr fun _ hz ↦ hz
  have htR : closedBall p t ⊆ closedBall p R := closedBall_subset_closedBall ht
  have hsub : closedBall p t ⊆ U := fun z hz ↦ hu z (htR hz)
  have hinner (z) (hz : z ∈ closedBall p (s+2*r)) :
      ‖fderiv ℝ u z‖ ≤ E ∧ ‖Jet.d2 u z‖ ≤ E ∧ ‖iteratedFDeriv ℝ 2 u z‖ ≤ E := by
    refine interpolate ho huc hsub hh M.coe_nonneg
      (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hm y (htR hy))
      (mul_pos hκ hr) ((mul_le_of_le_one_left hr.le hκ₁).trans hr₁) ?_
    intro y hy
    exact mem_closedBall.mpr (by linarith only [dist_triangle y z p, mem_closedBall.mp hz, mem_closedBall.mp hy, mul_le_of_le_one_left hr.le hκ₁, hgap])
  have hnear (x) (hx : x ∈ closedBall p s) :
      HolderOnWith (C*(r^(-(2+(α:ℝ)))*(M:ℝ)+((M:ℝ)+2*B*E))).toNNReal α
        (iteratedFDeriv ℝ 2 u) (closedBall x r) := by
    have hball : ball x (2*r) ⊆ closedBall p (s+2*r) := by
      intro y hy
      exact mem_closedBall.mpr (by linarith only [dist_triangle y x p,mem_ball.mp hy, mem_closedBall.mp hx])
    have hsub' : ball x (2*r) ⊆ closedBall p t :=
      hball.trans (closedBall_subset_closedBall (by linarith only [hgap,hr]))
    have hsub'' := hsub'.trans htR
    have hbc : Frozen.Controlled b (ball x (2*r)) B :=
      ⟨fun z hz ↦ hb.1 z (hsub'' hz),fun y hy z hz ↦ hb.2 y (hsub'' hy) z (hsub'' hz)⟩
    have hsrc := drift_holder (convex_ball x (2*r))
      (fun y hy z hz ↦ by linarith only [dist_triangle_right y z x,mem_ball.mp hy, mem_ball.mp hz,hr₂]) hα'.le hbc hB hE (hf.mono hsub'')
      (fun z hz ↦ hu z (hsub'' hz)) (fun z hz ↦
        ⟨(hinner z (hball hz)).1,(hinner z (hball hz)).2.1⟩)
    obtain ⟨hl,hL,hx'⟩ := uniformlyEllipticOn_iff.mp he
    have he' : UniformlyEllipticOn (ball x (2*r)) a l L :=
      uniformlyEllipticOn_iff.mpr ⟨hl,hL,fun _ hz ↦ hx' (hsub'' hz)⟩
    have hhsrc : HolderOnWith ⟨(M:ℝ)+2*B*E, by positivity⟩ α
        (fun z ↦ Sharp.pair (a z) (Sharp.N u z)) (ball x (2*r)) :=
      hsrc.congr fun z hz ↦ (eq_sub_iff_add_eq.mpr (heq z (hsub'' hz))).symm
    exact hsch (Ka:=Ka) (Mu:=M) (K:=⟨(M:ℝ)+2*B*E, by positivity⟩) hr he'
      (fun i j ↦ (ha i j).mono hsub'')
      (mul_le_of_le_one_right Ka.coe_nonneg (Real.rpow_le_one hr.le hr₁ α.coe_nonneg))
      (huc.mono (hsub'.trans hsub)) (fun z hz ↦ hm z (hsub'' hz))
      (fun ρ hρ ↦ ⟨H,hh.mono ((closedBall_subset_ball hρ).trans hsub')⟩) hhsrc
  have ht' : closedBall p s ⊆ closedBall p (s+2*r) :=
    closedBall_subset_closedBall (by linarith only [hr])
  have hfar : ∀ x ∈ closedBall p s, ∀ y ∈ closedBall p s,
      dist (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u y) ≤ ((⟨2*E,by positivity⟩:ℝ≥0):ℝ) := by
    intro x hx y hy
    refine (dist_le_norm_add_norm _ _).trans ?_
    change _ ≤ 2*E
    linarith only [(hinner x (ht' hx)).2.2,(hinner y (ht' hy)).2.2]
  have hcov := HolderOnWith.of_dist_lt_of_dist_le (show 0 < (⟨r,hr.le⟩:ℝ≥0) from hr)
    (fun x hx y _ hxy ↦ (hnear x hx).dist_le (mem_closedBall_self hr.le)
      (mem_closedBall.mpr (by rw [dist_comm]; exact hxy.le))) hfar
  apply hcov.mono_const
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [Real.coe_toNNReal _ (by positivity)]
  refine le_trans ?_ (Real.le_coe_toNNReal _)
  refine (step_arithmetic hκ hC hB M.coe_nonneg H.coe_nonneg hr hr₁ hα hsmall).trans ?_
  unfold A r
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/4) (sub_nonneg.mpr hst.le)]
  exact le_of_eq (by ring!)

end MAKH.TraceSchauder

