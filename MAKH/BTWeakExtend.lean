module

public import MAKH.BTTestSpan

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

theorem test_bound {K : Set E} (hK : IsCompact K) {d a b : E → ℝ}
    (hd : ContinuousOn d K) (hp : ∀ x ∈ K, 0 ≤ d x)
    (ha : ContinuousOn a K) (hb : ContinuousOn b K)
    {C ε : ℝ} (hε : 0 ≤ ε) (hC : (∫ x in K, d x) ≤ C)
    (h : ∀ x ∈ K, |a x - b x| ≤ ε) :
    |(∫ x in K, a x * d x) - (∫ x in K, b x * d x)| ≤ ε * C := by
  have hi : IntegrableOn (fun x => a x * d x) K volume := (ha.mul hd).integrableOn_compact hK
  have hj : IntegrableOn (fun x => b x * d x) K volume := (hb.mul hd).integrableOn_compact hK
  rw [← integral_sub hi hj, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hC hε))
  rw [← integral_const_mul]
  apply setIntegral_mono_on (hi.sub hj).norm ((hd.const_mul ε).integrableOn_compact hK) hK.measurableSet
  intro x hx
  change ‖a x*d x - b x*d x‖ ≤ ε*d x
  rw [← sub_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp x hx)]
  exact mul_le_mul_of_nonneg_right (h x hx) (hp x hx)

/-- Uniform mass control extends agreement on psh tests to agreement
on every continuous test. -/
theorem same_tests {K : Set E} (hK : IsCompact K)
    {d d' : ℕ → E → ℝ} (hd : ∀ j, ContinuousOn (d j) K)
    (hd' : ∀ j, ContinuousOn (d' j) K)
    (hp : ∀ j, ∀ x ∈ K, 0 ≤ d j x) (hp' : ∀ j, ∀ x ∈ K, 0 ≤ d' j x)
    {C : ℝ} (hc : 0 < C) (hb : ∀ j, (∫ x in K, d j x) ≤ C)
    (hb' : ∀ j, (∫ x in K, d' j x) ≤ C)
    (ht : ∀ q : E → ℝ, SmoothPSH J q K →
      Tendsto (fun j => (∫ x in K, q x*d j x) - ∫ x in K, q x*d' j x) atTop (𝓝 0))
    (hg : Continuous f) :
    Tendsto (fun j => (∫ x in K, f x*d j x) - ∫ x in K, f x*d' j x) atTop (𝓝 0) := by
  have hs (g : E → ℝ) (h : ContDiff ℝ ∞ g) :
      Tendsto (fun j => (∫ x in K, g x*d j x) - ∫ x in K, g x*d' j x) atTop (𝓝 0) := by
    obtain ⟨a,b,ha,hb,rfl⟩ := test_span J hK h
    have h₁ : ContinuousOn a K := fun x hx => (ha x hx).1.continuousAt.continuousWithinAt
    have h₂ : ContinuousOn b K := fun x hx => (hb x hx).1.continuousAt.continuousWithinAt
    have he (r : E → ℝ) (hr : ContinuousOn r K) :
        (∫ x in K, (a-b) x * r x) = (∫ x in K, a x*r x) - ∫ x in K, b x*r x := by
      have hi : IntegrableOn (fun x => a x * r x) K volume := (h₁.mul hr).integrableOn_compact hK
      have hj : IntegrableOn (fun x => b x * r x) K volume := (h₂.mul hr).integrableOn_compact hK
      simp only [Pi.sub_apply,sub_mul,integral_sub hi hj]
    have hh := (ht a ha).sub (ht b hb)
    rw [sub_zero] at hh
    exact hh.congr' (Eventually.of_forall fun j => by
      dsimp only
      rw [he _ (hd j),he _ (hd' j)]
      ring)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := (ε/4)/C
  have hδ : 0 < δ := div_pos (by positivity) hc
  have hδ' : δ*C = ε/4 := div_mul_cancel₀ _ hc.ne'
  obtain ⟨g,hg',ha,_⟩ := hg.exists_contDiff_approx ⊤ (ε := fun _ => δ)
    continuous_const (fun _ => hδ)
  have hfg (x : E) (_ : x ∈ K) : |f x-g x| ≤ δ := by
    rw [←Real.dist_eq,dist_comm]
    exact (ha x).le
  filter_upwards [Metric.tendsto_nhds.mp (hs g hg') (ε/2) (by positivity)] with j hj
  have h := test_bound hK (hd j) (hp j) hg.continuousOn hg'.continuous.continuousOn
    hδ.le (hb j) hfg
  have h' := test_bound hK (hd' j) (hp' j) hg.continuousOn hg'.continuous.continuousOn
    hδ.le (hb' j) hfg
  rw [hδ'] at h h'
  rw [Real.dist_eq,sub_zero] at hj ⊢
  exact abs_lt.mpr (by constructor <;> linarith [abs_le.mp h, abs_le.mp h', abs_lt.mp hj])

end MAKH.BT
