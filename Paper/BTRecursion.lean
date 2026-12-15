module
public import Paper.BTTransfer

/-! # Distributional Bedford–Taylor identity

In the fixed frame, M(a,u) is the measure corresponding to n times
(ddᶜa)^(n−1) ∧ ddᶜu in the local normalization. The formula below tests
ddᶜ(u (ddᶜa)^(n−1)) against a compactly supported smooth function.
The two positive measures on the right are formed before multiplying by
the bounded, possibly discontinuous, u. -/
@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff MatrixOrder ComplexOrder
namespace MAKH.BT
set_option maxHeartbeats 1800000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J : E →L[ℝ] E} {n : ℕ} {z : E} {R : ℝ} {v : Fin n → E}
  {u a p q η g : E → ℝ} {w b : ℕ → E → ℝ}

theorem mixed_green (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (ha : SmoothPSH J a (closedBall z R)) (hu : SmoothPSH J u (closedBall z R))
    (hp : SmoothPSH J p (closedBall z R)) (hq : SmoothPSH J q (closedBall z R))
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ ball z R) (he : g = p-q)
    (hc : Continuous η) (hη : EqOn η 1 (tsupport g)) :
    (∫ x in closedBall z R, η x * u x * mixedDensity J v a p x) -
      (∫ x in closedBall z R, η x * u x * mixedDensity J v a q x) =
      ∫ x in closedBall z R, g x * mixedDensity J v a u x := by
  have hi (f) (hf : SmoothPSH J f (closedBall z R)) :
      IntegrableOn (fun x => η x * u x * mixedDensity J v a f x) (closedBall z R) volume := by
    have h : ContinuousOn u (closedBall z R) :=
      fun x hx => (hu x hx).1.continuousAt.continuousWithinAt
    exact ((hc.continuousOn.mul h).mul (lin_cont hJ v (fun x hx => (ha x hx).1)
      (fun x hx => (hf x hx).1))).integrableOn_compact (isCompact_closedBall z R)
  rw [← integral_sub (hi p hp) (hi q hq)]
  refine Eq.trans ?_ (green hJ v (fun x hx => (ha x hx).1)
    (fun x hx => (ha.posSemidef hJ v x hx).isHermitian) (fun x hx => (hu x hx).1)
    (fun _ _ => hg.contDiffAt) (support_boundary hs))
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
  have hx' : matrix J v g x = matrix J v p x - matrix J v q x := by
    rw [he]
    exact matrix_sub J v ((hp x hx).1.of_le (by simp)) ((hq x hx).1.of_le (by simp))
  simp only [mixedDensity, ← mul_sub, ← Complex.sub_re, ← lin_sub, ← hx']
  by_cases h : x ∈ tsupport g
  · rw [hη h,Pi.one_apply,one_mul]
  · have h0 (A : Matrix (Fin n) (Fin n) ℂ) : lin A 0 = 0 := by simpa using lin_smul A 0 0
    rw [matrix_eq_zero_off_support J v h,h0,Complex.zero_re,mul_zero,mul_zero]

/-- The two potentials admit independent bounded decreasing approximations.
Only the first one occurs in the two measures on the right. -/
theorem MixedRep.recursion {σ μ ν : Measure (ball z R)}
    (hJ : ∀ X, J (J X) = -X) (ha : DecreasingPSH J z R a)
    (hu : DecreasingPSH J z R u) (bu : BallBound z R u)
    (hp : SmoothPSH J p (closedBall z R)) (hq : SmoothPSH J q (closedBall z R))
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ ball z R) (he : g = p-q)
    (hc : Continuous η) (hcs : tsupport η ⊆ ball z R) (hη : EqOn η 1 (tsupport g))
    (hl : MixedRep J v z R a u σ) (hm : MixedRep J v z R a p μ)
    (hn : MixedRep J v z R a q ν) :
    (∫ x : ball z R, g x ∂σ) =
      (∫ x : ball z R, η x * u x ∂μ) - ∫ x : ball z R, η x * u x ∂ν := by
  obtain ⟨w,hw⟩ := hu
  obtain ⟨b,hb⟩ := ha
  have ht := (weighted_test_limit hm.1 hw bu hc hcs).sub
    (weighted_test_limit hn.1 hw bu hc hcs)
  symm
  apply iterated_diagonal (F:=fun i j => ∫ x in closedBall z R,
      g x * mixedDensity J v (b j) (w i) x) _ ht
  · intro i j hi hj
    exact hl.2 _ _ (hb.comp hj) (hw.comp hi) _ hg.continuous hs
  · intro i
    have hcont := mul_regularization (hw.1 i) hc hcs
    have hts : tsupport (fun x => η x * w i x) ⊆ ball z R :=
      tsupport_mul_subset_left.trans hcs
    have hm' := hm.2 _ _ hb hp.constant_approx _ hcont hts
    have hn' := hn.2 _ _ hb hq.constant_approx _ hcont hts
    exact (hm'.sub hn').congr' (Eventually.of_forall fun j =>
      mixed_green hJ v (hb.1 j) (hw.1 i) hp hq hg hs he hc hη)

/-- A bounded psh potential and an arbitrary smooth test. Both regular
mixed measures exist, and the test identity holds for every admissible
cutoff and every decomposition as a difference of smooth psh functions. -/
theorem Represents.recursion {σ : Measure (ball z R)}
    (hJ : ∀ X, J (J X) = -X) (hn : 0 < n) (hr : 0 < R)
    (hu : DecreasingPSH J z R u) (bu : BallBound z R u) (hl : Represents J v z R u σ)
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ ball z R)
    (hp : SmoothPSH J p (closedBall z R)) (hq : SmoothPSH J q (closedBall z R))
    (he : g = p-q) (hc : Continuous η) (hcs : tsupport η ⊆ ball z R)
    (hη : EqOn η 1 (tsupport g)) :
    ∃ μ ν, MixedRep J v z R u p μ ∧ MixedRep J v z R u q ν ∧
      (n:ℝ) * (∫ x : ball z R, g x ∂σ) =
      (∫ x : ball z R, η x * u x ∂μ) - ∫ x : ball z R, η x * u x ∂ν := by
  obtain ⟨μ,hm,_⟩ := exists_unique_mixed hJ hn v hr hu hp.bounded.1 bu hp.bounded.2
  obtain ⟨ν,hν,_⟩ := exists_unique_mixed hJ hn v hr hu hq.bounded.1 bu hq.bounded.2
  obtain ⟨δ,hδ,_⟩ := exists_unique_mixed hJ hn v hr hu hu bu bu
  refine ⟨μ,ν,hm,hν,Eq.trans ?_ (hδ.recursion hJ hu hu bu hp hq hg hs he hc hcs hη hm hν)⟩
  obtain ⟨w,hw⟩ := hu
  apply tendsto_nhds_unique _ (hδ.2 _ _ hw hw _ hg.continuous hs)
  refine ((hl.2 _ hw _ hg.continuous hs).const_mul (n:ℝ)).congr'
    (Eventually.of_forall fun j => ?_)
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [mixedDensity,lin_self_re,density]
    ring)
end MAKH.BT
