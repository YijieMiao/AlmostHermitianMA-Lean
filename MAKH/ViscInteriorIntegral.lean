module

public import MAKH.ViscInteriorMean

@[expose] public section

noncomputable section
namespace MAKH.ViscInterior
open Set Metric Filter Topology InnerProductSpace MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- For a nonnegative average, some translate minus the average admits a
harmonic upper contact. The averaging and the harmonic replacement take
place in two distinct variables. -/
theorem exists_harmonic_contact {k f q : V → ℝ} (hc : Continuous k)
    (hs : HasCompactSupport k) (hn : ∀ z, 0 ≤ k z) (hi : ∫ z, k z ∂μ = 1)
    (hf : Continuous f) (hq : Continuous q)
    (he : ∀ x, q x = ∫ z, k z * f (x-z) ∂μ)
    {r : ℝ} (hr : 0 < r) {S : V → V} (hS : Continuous S) :
    ∃ z, k z ≠ 0 ∧ ∃ h : V → ℝ, HarmonicOnNhd h (ball 0 r) ∧
      ∃ y ∈ ball (0:V) r, IsLocalMax ((fun t => f (S t-z) - q (S t)) - h) y := by
  by_contra! h
  obtain ⟨D,hD⟩ := mean_defect (V := V) hr
  let K := closedBall (0:V) r
  let W (z : V) : C(↥K,ℝ) := ⟨fun t => f (S t-z) - q (S t), by fun_prop⟩
  have hw : Continuous W := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : V × ↥K => f (S p.2-p.1) - q (S p.2))
    fun_prop
  have hp (z) (hz : k z ≠ 0) : 0 < D (W z) :=
    hD (fun t => f (S t-z) - q (S t)) (by fun_prop) (h z hz)
  let Z := k • W
  have hz : Continuous Z := hc.smul hw
  have his : Integrable Z μ := hz.integrable_of_hasCompactSupport hs.smul_right
  have hzero : ∫ z, Z z ∂μ = 0 := by
    ext t
    rw [ContinuousMap.integral_apply his]
    have h₁ : Integrable (fun z => k z * f (S t-z)) μ :=
      (hc.mul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (hs.mul_right (f' := fun z => f (S t-z)))
    have h₂ := (hc.integrable_of_hasCompactSupport (μ := μ) hs).mul_const (q (S t))
    change ∫ z, k z * (f (S t-z) - q (S t)) ∂μ = 0
    simp_rw [mul_sub]
    rw [integral_sub h₁ h₂,integral_mul_const,hi,one_mul,← he,sub_self]
  have hd (z) (hz' : k z ≠ 0) : 0 < (D ∘ Z) z := by
    change 0 < D (k z • W z)
    rw [map_smul,smul_eq_mul]
    exact mul_pos (lt_of_le_of_ne (hn z) (Ne.symm hz')) (hp z hz')
  have hdn : 0 ≤ D ∘ Z := by
    intro z
    by_cases hne : k z = 0
    · simp [Z,hne]
    exact (hd z hne).le
  obtain ⟨z,hz'⟩ : ∃ z, k z ≠ 0 := by
    by_contra! hall
    simp [hall] at hi
  have ha := integral_pos_of_integrable_nonneg_ne_zero (D.continuous.comp hz)
    (D.integrable_comp his) hdn (hd z hz').ne'
  simp only [Function.comp_apply,D.integral_comp_comm his,hzero,map_zero,lt_self_iff_false] at ha

end MAKH.ViscInterior
