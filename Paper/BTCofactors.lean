module
public import Paper.BTMinorFrames

/-! # Multiplication of the lower power by a smooth (1,1)-form

The definition only uses multiplication of coefficient measures by
continuous functions. The cofactor identity is imposed on smooth matrices
and proved by polarization, independently of weak convergence.
-/
@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT
set_option maxHeartbeats 1800000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {J : E →L[ℝ] E} {z : E} {R : ℝ} {p u g : E → ℝ} {v : Fin (n+1) → E}

/-- The frame expansion of the mixed determinant on smooth test potentials. -/
def Expands (J : E →L[ℝ] E) (v : Fin (n+1) → E) (z : E) (R : ℝ) (p : E → ℝ)
    (w : MinorIndex n → Fin n → E) (c : MinorIndex n → E → ℝ) : Prop :=
  (∀ i, ContinuousOn (c i) (closedBall z R)) ∧
  ∀ a : E → ℝ, SmoothPSH J a (closedBall z R) → ∀ x ∈ closedBall z R,
      mixedDensity J v a p x = ∑ i, c i x * density J (w i) a x

omit [InnerProductSpace ℝ E] in
theorem mul_test_coefficient {f : E → ℝ} (hf : ContinuousOn f (closedBall z R))
    (hg : Continuous g) (hs : tsupport g ⊆ ball z R) : Continuous (fun x => g x * f x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x ∈ tsupport g
  · have hm : closedBall z R ∈ 𝓝 x := mem_of_superset
      (isOpen_ball.mem_nhds (hs h)) ball_subset_closedBall
    exact hg.continuousAt.mul (hf.continuousAt hm)
  · apply (continuousAt_const (y:=(0:ℝ))).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
    simp [hy]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A smooth factor contracts the lower coefficient measures in a finite
frame expansion. The predicate P supplies the lower power for each frame.
No regularization of the potential appears in this definition. -/
def Contraction (J : E →L[ℝ] E) (v : Fin (n+1) → E) (z : E) (R : ℝ) (p : E → ℝ)
    (P : (Fin n → E) → Measure (ball z R) → Prop) (μ : Measure (ball z R)) : Prop :=
  μ.Regular ∧
  ∃ (w : MinorIndex n → Fin n → E) (c : MinorIndex n → E → ℝ)
    (σ : MinorIndex n → Measure (ball z R)),
    Expands J v z R p w c ∧ (∀ i, P (w i) (σ i)) ∧
    ∀ g : E → ℝ, Continuous g → tsupport g ⊆ ball z R →
      (∫ x : ball z R, g x ∂μ) = ∑ i, ∫ x : ball z R, g x * c i x ∂σ i

/-- The action is independent of the cofactor expansion. This also proves
independence of auxiliary frames, including linearly dependent frames. -/
theorem MixedRep.cofactor_action {w : MinorIndex n → Fin n → E}
    {c : MinorIndex n → E → ℝ} {σ : MinorIndex n → Measure (ball z R)}
    {μ : Measure (ball z R)} (hm : MixedRep J v z R u p μ)
    (hu : DecreasingPSH J z R u) (hp : SmoothPSH J p (closedBall z R))
    (he : Expands J v z R p w c) (hσ : ∀ i, Represents J (w i) z R u (σ i))
    (hg : Continuous g) (hs : tsupport g ⊆ ball z R) :
    (∫ x : ball z R, g x ∂μ) = ∑ i, ∫ x : ball z R, g x * c i x ∂σ i := by
  obtain ⟨a,ha⟩ := hu
  have ht (i) := (hσ i).2 _ ha _ (mul_test_coefficient (he.1 i) hg hs)
    (tsupport_mul_subset_left.trans hs)
  apply tendsto_nhds_unique (hm.2 _ _ ha hp.constant_approx g hg hs)
  refine (tendsto_finsetSum Finset.univ fun i _ => ht i).congr'
    (Eventually.of_forall fun j => ?_)
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    rw [he.2 (a j) (ha.1 j) x hx,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  · intro i _
    exact ((hg.continuousOn.mul (he.1 i)).mul ((ha.1 j).continuousOn (w i))).integrableOn_compact
      (isCompact_closedBall z R)

theorem mixed_iff_contraction {P : (Fin n → E) → Measure (ball z R) → Prop}
    {μ : Measure (ball z R)} (hJ : ∀ X, J (J X) = -X) (hr : 0 < R)
    (hu : DecreasingPSH J z R u) (bu : BallBound z R u)
    (hp : SmoothPSH J p (closedBall z R))
    (ih : ∀ (w : Fin n → E) (σ : Measure (ball z R)), Represents J w z R u σ ↔ P w σ) :
    MixedRep J v z R u p μ ↔ Contraction J v z R p P μ := by
  constructor
  · intro hm
    obtain ⟨w,c,hc,he⟩ := minor_expansion hJ v hp
    choose σ hσ using fun i => (exists_unique_measure hJ (w i) hr hu bu).exists
    refine ⟨hm.1,w,c,σ,⟨hc,he⟩,fun i => (ih _ _).mp (hσ i),fun g hg hs => ?_⟩
    exact hm.cofactor_action hu hp ⟨hc,he⟩ hσ hg hs
  · rintro ⟨hm,w,c,σ,he,hσ,ha⟩
    obtain ⟨ν,hn,_⟩ := exists_unique_mixed hJ (Nat.succ_pos n) v hr hu hp.bounded.1 bu hp.bounded.2
    have heq : μ = ν := equal_on_tests hm hn.1 fun g hg hs =>
      (ha g hg hs).trans (hn.cofactor_action hu hp he
        (fun i => (ih _ _).mpr (hσ i)) hg hs).symm
    exact heq.symm ▸ hn

end MAKH.BT
