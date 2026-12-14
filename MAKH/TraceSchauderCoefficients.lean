module

public import MAKH.TraceSchauder
public import MAKH.CTWEnergy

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

local notation "e" => EuclideanSpace.basisFun d ℝ

/-- On a compact Euclidean ball, positivity and smoothness of the
coefficient pair suffice. The drift is given in vector coordinates. -/
theorem smooth_coefficients (p : X) {R : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1)
    {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1)
    {a : X → Matrix d d ℝ} {b : X → X}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun z ↦ a z i j) (closedBall p R))
    (hb : ContDiffOn ℝ ∞ b (closedBall p R))
    (hp : ∀ z ∈ closedBall p R, (a z).PosDef) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ≥0) (u f : X → ℝ),
    (∀ z ∈ closedBall p R, ContDiffAt ℝ 3 u z) →
    (∀ z ∈ closedBall p R, |u z| ≤ M) →
    HolderOnWith M α f (closedBall p R) →
    (∀ z ∈ closedBall p R, (∑ i, ∑ j, a z i j * fderiv ℝ (fderiv ℝ u) z (e i) (e j)) +
      fderiv ℝ u z (b z) = f z) →
    (∀ z ∈ closedBall p (R/2), JetBound (C*M) u z) ∧
    HolderOnWith (C*M).toNNReal α (Jet.d2 u) (closedBall p (R/2)) := by
  have hc : ContinuousOn a (closedBall p R) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact continuous_matrix fun i j ↦
      continuousOn_iff_continuous_domRestrict.mp (ha i j).continuousOn
  obtain ⟨l,L,hell⟩ := CTW.energy_elliptic_compact (isCompact_closedBall p R) a hc hp
  have hh (i j : d) : ∃ H, HolderOnWith H α (fun z ↦ a z i j) (closedBall p R) := by
    obtain ⟨K,hK⟩ := (ha i j).exists_lipschitzOnWith (by simp) (convex_closedBall p R)
      (isCompact_closedBall p R)
    obtain ⟨N,hN⟩ := (isCompact_closedBall p R).exists_bound_of_continuousOn
      (ha i j).continuousOn
    exact ⟨_,hK.holderOnWith_of_norm_le (M:=N.toNNReal)
      (fun z hz ↦ (hN z hz).trans (Real.le_coe_toNNReal _)) hα'.le⟩
  choose H hH using hh
  let Ka := Finset.univ.sup fun i ↦ Finset.univ.sup (H i)
  have hela (i j : d) : HolderOnWith Ka α (fun z ↦ a z i j) (closedBall p R) := by
    apply (hH i j).mono_const
    exact (Finset.le_sup (f:=H i) (Finset.mem_univ j)).trans
      (Finset.le_sup (f:=fun i ↦ Finset.univ.sup (H i)) (Finset.mem_univ i))
  let b' : X → (X →L[ℝ] ℝ) →L[ℝ] ℝ := fun z ↦ ContinuousLinearMap.apply ℝ ℝ (b z)
  obtain ⟨B,hB,hbc⟩ := Frozen.controlled_of_smooth hb
  have hb' : Frozen.Controlled b' (closedBall p R) B := by
    constructor
    · intro z hz
      apply ContinuousLinearMap.opNorm_le_bound _ hB.le
      intro v
      rw [mul_comm]
      exact (v.le_opNorm (b z)).trans (mul_le_mul_of_nonneg_left (hbc.1 z hz) (norm_nonneg _))
    · intro y hy z hz
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      change ‖v (b y) - v (b z)‖ ≤ B * dist y z * ‖v‖
      rw [← map_sub,mul_comm]
      exact (v.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hbc.2 y hy z hz) (norm_nonneg _))
  obtain ⟨C,hC,h⟩ := interior p hR hR₁ hα hα' hB.le hell hela hb'
  refine ⟨C,hC,?_⟩
  intro M u f hu hm hf heq
  apply h M u f hu hm hf
  intro z hz
  have heq' := heq z hz
  simp only [EuclideanSpace.basisFun_apply] at heq'
  exact heq'

end MAKH.TraceSchauder

