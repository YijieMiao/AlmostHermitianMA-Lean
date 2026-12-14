module

public import MAKH.BTWeak

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

/-- Lipschitz control only on the bounded range of the potentials. -/
theorem weight_diff {x y q B Q : ℝ} (hle : y ≤ x) (hx : |x| ≤ B)
    (hy : |y| ≤ B) (hq : |q| ≤ Q) :
    (max (x-q) 0)^2 ≤ (max (y-q) 0)^2 + (2*(B+Q))*(x-y) := by
  have hx' : max (x-q) 0 ≤ B+Q := max_le
    ((le_abs_self _).trans ((abs_sub _ _).trans (add_le_add hx hq)))
    (add_nonneg ((abs_nonneg _).trans hx) ((abs_nonneg _).trans hq))
  have hy' : max (y-q) 0 ≤ B+Q := max_le
    ((le_abs_self _).trans ((abs_sub _ _).trans (add_le_add hy hq)))
    (add_nonneg ((abs_nonneg _).trans hy) ((abs_nonneg _).trans hq))
  have hd : max (x-q) 0 - max (y-q) 0 ≤ x-y := by
    apply sub_le_iff_le_add.mpr
    exact max_le (by linarith [le_max_left (y-q) (0:ℝ)])
      (add_nonneg (sub_nonneg.mpr hle) (le_max_right _ _))
  have hp : 0 ≤ max (x-q) 0 + max (y-q) 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  nlinarith [mul_le_mul_of_nonneg_left hd hp, mul_le_mul_of_nonneg_right
    (add_le_add hx' hy') (sub_nonneg.mpr hle)]

theorem weights_tendsto {w : ℕ → E → ℝ} {K : Set E} (hK : IsCompact K)
    (hw : ∀ j, ContinuousOn (w j) K)
    {B : ℝ} (hb : ∀ j, ∀ x ∈ K, |w j x| ≤ B)
    (ht : ∀ x ∈ K, Tendsto (fun j => w j x) atTop (𝓝 (u x)))
    (hq : ContinuousOn q K) (hf : ContinuousOn f K) :
    Tendsto (fun j => ∫ x in K, (max (w j x - q x) 0)^2 * f x) atTop
      (𝓝 (∫ x in K, (max (u x - q x) 0)^2 * f x)) := by
  obtain ⟨Q,hQ⟩ := hK.exists_bound_of_continuousOn hq
  have hs := hK.measurableSet
  have hc (j : ℕ) : ContinuousOn (fun x => (max (w j x - q x) 0)^2 * f x) K :=
    ((((hw j).sub hq).sup (continuousOn_const (c := (0:ℝ)))).pow 2).mul hf
  refine tendsto_integral_of_dominated_convergence (fun x => (B+Q)^2 * |f x|)
    (fun j => (hc j).aestronglyMeasurable hs) ((hf.abs.const_mul _).integrableOn_compact hK)
    (fun j => ?_) ?_
  · filter_upwards [ae_restrict_mem hs] with x hx
    have hB := (abs_nonneg _).trans (hb j x hx)
    have hQ' := (norm_nonneg _).trans (hQ x hx)
    have hle : max (w j x - q x) 0 ≤ B+Q :=
      max_le ((le_abs_self _).trans ((abs_sub _ _).trans (add_le_add (hb j x hx) (hQ x hx))))
        (add_nonneg hB hQ')
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) hle _) (abs_nonneg _)
  · filter_upwards [ae_restrict_mem hs] with x hx
    exact ((((ht x hx).sub_const _).max tendsto_const_nhds).pow _).mul_const _

theorem weight_cost {w s d : E → ℝ} {K : Set E} (hK : IsCompact K)
    (hw : ContinuousOn w K) (hs : ContinuousOn s K) (hq : ContinuousOn q K)
    (hd : ContinuousOn d K) (hpos : ∀ x ∈ K, 0 ≤ d x)
    {B Q C : ℝ} (hC : 0 ≤ 2*(B+Q)) (hb : ∀ x ∈ K, |w x| ≤ B)
    (hb' : ∀ x ∈ K, |s x| ≤ B) (hQ : ∀ x ∈ K, |q x| ≤ Q) (hle : ∀ x ∈ K, s x ≤ w x)
    (he : (∫ x in K, (w x - s x)*d x) ≤ C) :
    (∫ x in K, (max (w x-q x) 0)^2*d x) ≤
      (∫ x in K, (max (s x-q x) 0)^2*d x) + 2*(B+Q)*C := by
  have h₁ : IntegrableOn (fun x => (max (w x - q x) 0)^2 * d x) K volume :=
    ((((hw.sub hq).sup (continuousOn_const (c := (0:ℝ)))).pow 2).mul hd).integrableOn_compact (μ := volume) hK
  have h₂ : IntegrableOn (fun x => (max (s x - q x) 0)^2 * d x) K volume :=
    ((((hs.sub hq).sup (continuousOn_const (c := (0:ℝ)))).pow 2).mul hd).integrableOn_compact (μ := volume) hK
  have h₃ : IntegrableOn (fun x => (w x - s x)*d x) K volume :=
    ((hw.sub hs).mul hd).integrableOn_compact (μ := volume) hK
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hC))
  rw [← integral_const_mul, ← integral_add h₂ (h₃.const_mul (2*(B+Q)))]
  apply setIntegral_mono_on h₁ (h₂.add (h₃.const_mul (2*(B+Q)))) hK.measurableSet
  intro x hx
  have h := mul_le_mul_of_nonneg_right (weight_diff (hle x hx) (hb x hx) (hb' x hx)
    (hQ x hx)) (hpos x hx)
  simpa only [Pi.add_apply, add_mul, mul_assoc] using! h

end MAKH.BT
