module

public import TauCeti.Topology.MetricSpace.Holder
public import TauCeti.Analysis.SpecificLimits.Absorption
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
open Set Metric
open scoped NNReal
noncomputable section
namespace MAKH.Sharp
variable {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]

/-- Covering and absorption for the sharp exponent. No uniform estimate on the
qualitative Hölder constant is needed. Input on doubled balls only. -/
theorem absorb (α M : ℝ≥0) {R δ A B : ℝ} (hr : 0 < R) (hr' : R ≤ 1)
    (hd : 0 < δ) (ha : 0 ≤ A) (hb : 0 ≤ B) (p : X) :
    ∃ K : ℝ≥0, ∀ f : X → Y, (∃ V : ℝ≥0, HolderOnWith V α f (closedBall p R)) →
    (∀ x ∈ closedBall p R, ‖f x‖ ≤ M) →
    (∀ x ∈ closedBall p R, ∀ r : ℝ, 0 < r → 2 * r ≤ δ →
      ball x (2*r) ⊆ closedBall p R →
      ∀ H : ℝ≥0, HolderOnWith H α f (ball x (2*r)) →
      HolderOnWith (A * r ^ (-(2 + (α : ℝ))) + B + (H:ℝ)/2).toNNReal α f (closedBall x r)) →
    HolderOnWith K α f (closedBall p (R/2)) := by
  obtain ⟨C, hC, hiter⟩ := TauCeti.exists_le_mul_mul_rpow_add_of_le_mul_add
    (θ := 1/2) (by norm_num) (by norm_num) (2 + (α:ℝ))
  let k := min (1/2:ℝ) (δ/2)
  have hk : 0 < k := lt_min (by norm_num) (half_pos hd)
  have hk₁ : k ≤ 1/2 := min_le_left _ _
  have hk₂ : k ≤ δ/2 := min_le_right _ _
  let D := (A + 2 * M) * k ^ (-(2 + (α:ℝ)))
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨(C * (D * (R - R/2) ^ (-(2 + (α:ℝ))) + B)).toNNReal, ?_⟩
  rintro f ⟨V,hV⟩ hm hloc
  let Φ : ℝ → ℝ≥0 := fun s => nnHolderNorm α ((closedBall p s).domRestrict f)
  have hh (s) (hs : s ≤ R) : HolderOnWith (Φ s) α f (closedBall p s) :=
    HolderWith.restrict_iff.1
      (hV.mono (closedBall_subset_closedBall hs)).holderWith.memHolder.holderWith
  have hu : BddAbove ((fun s => (Φ s : ℝ)) '' Icc (R/2) R) := by
    refine ⟨V,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact NNReal.coe_le_coe.2
      (hV.mono (closedBall_subset_closedBall hs.2)).holderWith.nnholderNorm_le
  have hstep (s t : ℝ) (hs : R/2 ≤ s) (hst : s < t) (ht : t ≤ R) :
      (Φ s : ℝ) ≤ 1/2 * Φ t + D * (t-s) ^ (-(2 + (α:ℝ))) + B := by
    have hst' := sub_pos.mpr hst
    let r : ℝ≥0 := ⟨k * (t-s), mul_nonneg hk.le hst'.le⟩
    have hrr : (r:ℝ) = k * (t-s) := rfl
    have hr₀ : 0 < (r:ℝ) := mul_pos hk hst'
    have hrt : 2 * (r:ℝ) ≤ t-s := by rw [hrr]; nlinarith
    have hr₁ : (r:ℝ) ≤ 1 := by linarith
    have hrδ : 2 * (r:ℝ) ≤ δ := by rw [hrr]; nlinarith [show t-s ≤ 1 by linarith]
    have hsub : closedBall p s ⊆ closedBall p R :=
      closedBall_subset_closedBall (hst.le.trans ht)
    have hfar : ∀ x ∈ closedBall p s, ∀ y ∈ closedBall p s,
        dist (f x) (f y) ≤ ((2*M:ℝ≥0):ℝ) := by
      intro x hx y hy
      refine (dist_le_norm_add_norm _ _).trans ?_
      push_cast
      linarith [hm x (hsub hx),hm y (hsub hy)]
    have hnear (x) (hx : x ∈ closedBall p s) :
        HolderOnWith (A * (r:ℝ) ^ (-(2 + (α:ℝ))) + B + (Φ t : ℝ)/2).toNNReal
          α f (closedBall x r) := by
      have hball : ball x (2*r) ⊆ closedBall p t := by
        intro z hz
        exact mem_closedBall.2 (by linarith [dist_triangle z x p, mem_ball.1 hz, mem_closedBall.1 hx])
      exact hloc x (hsub hx) r hr₀ hrδ (hball.trans (closedBall_subset_closedBall ht))
        (Φ t) ((hh t ht).mono hball)
    have hcov := HolderOnWith.of_dist_lt_of_dist_le (show 0 < r from hr₀)
      (fun x hx y _ hxy => (hnear x hx).dist_le (mem_closedBall_self hr₀.le)
        (mem_closedBall.2 (by rw [dist_comm]; exact hxy.le))) hfar
    have hbound := NNReal.coe_le_coe.2 hcov.holderWith.nnholderNorm_le
    push_cast at hbound
    rw [Real.coe_toNNReal _ (by positivity)] at hbound
    have hpow : (r:ℝ) ^ (-(α:ℝ)) ≤ (r:ℝ) ^ (-(2+(α:ℝ))) :=
      Real.rpow_le_rpow_of_exponent_ge hr₀ hr₁ (by linarith)
    refine hbound.trans ?_
    have he : D * (t-s) ^ (-(2+(α:ℝ))) =
        (A + 2 * M) * (r:ℝ) ^ (-(2+(α:ℝ))) := by
      rw [hrr, Real.mul_rpow hk.le hst'.le, ← mul_assoc]
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 2 * (M:ℝ))]
  have hres := hiter (f := fun s => (Φ s : ℝ)) (half_lt_self hr) hD hb hu hstep
  exact (hh (R/2) (half_le_self hr.le)).mono_const
    (NNReal.coe_le_coe.mp (hres.trans (Real.le_coe_toNNReal _)))

end MAKH.Sharp
