module

public import MAKH.TraceSchauderStep
public import MAKH.Ascoli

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

/-- Interior linear Schauder estimate with drift. The constant is fixed
before the solution and the data. Only the oscillation seminorm of the
right hand side appears. The individual third derivatives need no bound. -/
theorem interior (p : X) {R : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1)
    {α Ka : ℝ≥0} (hα : 0 < α) (hα' : α < 1)
    {l L B : ℝ} (hB : 0 ≤ B)
    {a : X → Matrix d d ℝ} {b : X → (X →L[ℝ] ℝ) →L[ℝ] ℝ}
    (he : UniformlyEllipticOn (closedBall p R) a l L)
    (ha : ∀ i j, HolderOnWith Ka α (fun z => a z i j) (closedBall p R))
    (hb : Frozen.Controlled b (closedBall p R) B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ≥0) (u f : X → ℝ),
    (∀ z ∈ closedBall p R, ContDiffAt ℝ 3 u z) →
    (∀ z ∈ closedBall p R, |u z| ≤ M) →
    HolderOnWith M α f (closedBall p R) →
    (∀ z ∈ closedBall p R, Sharp.pair (a z) (Sharp.N u z) + b z (fderiv ℝ u z) = f z) →
    (∀ z ∈ closedBall p (R/2), JetBound (C*M) u z) ∧
    HolderOnWith (C*M).toNNReal α (Jet.d2 u) (closedBall p (R/2)) := by
  obtain ⟨A,C,hA,hC,hrec⟩ := recursive_step p hR hR₁ hα hα' hB he ha hb
  obtain ⟨G,hG,hiter⟩ := TauCeti.exists_le_mul_mul_rpow_add_of_le_mul_add
    (θ:=1/2) (by norm_num) (by norm_num) (2+(α:ℝ))
  let ρ := R/8
  have hr : 0 < ρ := by unfold ρ; positivity
  have hr₁ : ρ ≤ 1 := by unfold ρ; linarith
  have hg : 3*R/4 < R := by linarith
  let D := G*(A*(R-3*R/4)^(-(2+(α:ℝ)))+C)
  have hD : 0 ≤ D := by unfold D; have := sub_pos.mpr hg; positivity
  let K := 1+D+(2/ρ^2+3*D*ρ^(α:ℝ))
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro M u f hu hm hf heq
  have hc : ContDiffOn ℝ 1 (iteratedFDeriv ℝ 2 u) (closedBall p R) :=
    fun x hx ↦ ((hu x hx).iteratedFDeriv_right (by norm_num)).contDiffWithinAt
  obtain ⟨N,hN⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_closedBall p R)
    (isCompact_closedBall _ _)
  obtain ⟨w,hw⟩ := (isCompact_closedBall p R).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨V,hV⟩ : ∃ V, HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall p R) :=
    ⟨_,hN.holderOnWith_of_norm_le (M:=w.toNNReal)
      (fun z hz ↦ (hw z hz).trans (Real.le_coe_toNNReal _)) hα'.le⟩
  let Φ : ℝ → ℝ≥0 := fun s ↦ nnHolderNorm α
    ((closedBall p s).domRestrict (iteratedFDeriv ℝ 2 u))
  have hh (s) (hs : s ≤ R) :
      HolderOnWith (Φ s) α (iteratedFDeriv ℝ 2 u) (closedBall p s) :=
    HolderWith.restrict_iff.1
      (hV.mono (closedBall_subset_closedBall hs)).holderWith.memHolder.holderWith
  have hub : BddAbove ((fun s ↦ (Φ s : ℝ)) '' Icc (3*R/4) R) := by
    refine ⟨V,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact NNReal.coe_le_coe.2
      (hV.mono (closedBall_subset_closedBall hs.2)).holderWith.nnholderNorm_le
  have hu₂ (z) (hz : z ∈ closedBall p R) : ContDiffAt ℝ 2 u z := (hu z hz).of_le (by norm_num)
  have hstep (s t : ℝ) (hs : 3*R/4 ≤ s) (hst : s < t) (ht : t ≤ R) :
      (Φ s : ℝ) ≤ 1/2 * Φ t + A*M * (t-s)^(-(2+(α:ℝ))) + C*M := by
    have h := hrec M u f hu₂ hm hf heq s t hs hst ht _ (hh t ht)
    have hh' := NNReal.coe_le_coe.mpr h.holderWith.nnholderNorm_le
    rw [Real.coe_toNNReal _ (by have := sub_pos.mpr hst; positivity)] at hh'
    exact hh'
  have hΦ : (Φ (3*R/4):ℝ) ≤ D*M := by
    refine (hiter (f:=fun s ↦ (Φ s : ℝ)) hg (mul_nonneg hA M.coe_nonneg)
      (mul_nonneg hC M.coe_nonneg) hub hstep).trans ?_
    unfold D
    exact le_of_eq (by ring!)
  have hs : closedBall p (R/2) ⊆ closedBall p (3*R/4) :=
    closedBall_subset_closedBall (by linarith)
  have hsub : closedBall p (3*R/4) ⊆ closedBall p R := closedBall_subset_closedBall hg.le
  have hc₁ : 0 ≤ 2/ρ^2+3*D*ρ^(α:ℝ) := by positivity
  have hK₁ : 1 ≤ K := by unfold K; linarith
  have hKD : D ≤ K := by unfold K; linarith
  refine ⟨?_,(TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).mpr
    (((hh _ hg.le).mono hs).mono_const (NNReal.coe_le_coe.mp
      (hΦ.trans ((mul_le_mul_of_nonneg_right hKD M.coe_nonneg).trans
        (Real.le_coe_toNNReal _)))))⟩
  intro x hx
  let U := {z | ContDiffAt ℝ 2 u z}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun z hz ↦
    (show ContDiffAt ℝ 2 u z from hz).eventually (by simp)
  have huc : ContDiffOn ℝ 2 u U := ho.contDiffOn_iff.mpr fun _ hz ↦ hz
  have hρ : closedBall x (2*ρ) ⊆ closedBall p (3*R/4) := by
    intro y hy
    have := mem_closedBall.mp hy
    unfold ρ at this
    exact mem_closedBall.mpr (by linarith only [this,mem_closedBall.mp hx,dist_triangle y x p])
  have hi := interpolate ho huc (fun z hz ↦ hu₂ z (hsub hz)) (hh _ hg.le)
    M.coe_nonneg (fun z hz ↦ by rw [Real.norm_eq_abs]; exact hm z (hsub hz)) hr hr₁ hρ
  have hbnd : 2*(M:ℝ)/ρ^2+3*(Φ (3*R/4):ℝ)*ρ^(α:ℝ) ≤ K*M := by
    have hi' := mul_le_mul_of_nonneg_right hΦ (show 0 ≤ 3*ρ^(α:ℝ) by positivity)
    unfold K
    rw [div_eq_mul_inv _ (ρ^2),div_eq_mul_inv _ (ρ^2)]
    linarith only [hi',M.coe_nonneg,mul_nonneg hD M.coe_nonneg]
  refine ⟨?_,hi.1.trans hbnd,hi.2.1.trans hbnd⟩
  rw [Real.norm_eq_abs]
  exact (hm x (hsub (hs hx))).trans (le_mul_of_one_le_left M.coe_nonneg hK₁)

end MAKH.TraceSchauder

