module

public import MAKH.KahlerMeanBase
public import MAKH.KahlerMeanCharts

@[expose] public section
noncomputable section
open Bundle Filter Topology Set MeasureTheory
open scoped Manifold ContDiff
namespace MAKH.AH
open MAKH.Intrinsic MAKH.Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 680000

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [OpensMeasurableSpace M]
  {C : ℝ} {u : M → ℝ}

omit [ChartedSpace E M] in
/-- The normalized potential takes values in [-C,0]. Its mean lies in
the same interval, so the absolute bound itself is unchanged. -/
theorem centered_range (μ : Measure M) [IsProbabilityMeasure μ]
    (hu : Continuous u) (hn : sSup (range u) = 0) (hb : ∀ x, ‖u x‖ ≤ C) :
    |∫ x, u x ∂μ| ≤ C ∧ ∀ x, ‖u x - ∫ y, u y ∂μ‖ ≤ C := by
  have h₁ (x) : u x ≤ 0 :=
    (le_csSup (isCompact_range hu).bddAbove (mem_range_self x)).trans_eq hn
  have h₂ (x) : -C ≤ u x := (abs_le.mp (by simpa using hb x : |u x| ≤ C)).1
  have hi : Integrable u μ := by
    rw [← integrableOn_univ]
    exact hu.continuousOn.integrableOn_compact isCompact_univ
  have hl : -C ≤ ∫ x, u x ∂μ := by
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (integrable_const (-C)) hi h₂
  have hh : (∫ x, u x ∂μ) ≤ 0 := by
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono hi (integrable_const (0:ℝ)) h₁
  refine ⟨abs_le.mpr ⟨hl,by linarith only [hl,hh]⟩,fun x => ?_⟩
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [hl,hh,h₁ x,h₂ x]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [ConnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M}
    {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
    {F : M → ℝ} {b α : ℝ} {ι τ : Type*} [Fintype ι] [Fintype τ]
    {p : ι → M} {K : ι → Set E} {e : OrthonormalBasis τ ℝ E}

/-- Shift a normalized solution with the full estimated chart norms.
The exponent, reference form comparison, derivative bounds, individual
Hölder quotients and the constant in the equation are all unchanged. -/
theorem solution_mean_estimates (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hK : CoordinateCover p K) (hs : solution n hw hχ u F b)
    (hh : chartHolder p K e α u ≤ C) (hr : ReferenceBounds J ωg χ C u)
    (hb : ∀ a, ∀ y ∈ interior (K a), JetBound C (localPotential E u (p a)) y)
    (hp : ∀ a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
      partialHolderQuotient α (localPotential E u (p a)) (e j) (e k) x y ≤ C)
    (μ : Measure M) [IsProbabilityMeasure μ] :
    let w := fun x => u x - ∫ y, u y ∂μ
    MeanSolution μ n hw hχ w F b ∧
      (∀ v c, MeanSolution μ n hw hχ v F c → v = w ∧ c = b) ∧
      chartHolder p K e α w ≤ 2*C ∧ ReferenceBounds J ωg χ C w ∧
      (∀ a, ∀ y ∈ interior (K a), JetBound C (localPotential E w (p a)) y) ∧
      ∀ a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
        partialHolderQuotient α (localPotential E w (p a)) (e j) (e k) x y ≤ C := by
  intro w
  have hs' := solution_mean μ hs
  let d := ∫ y, u y ∂μ
  obtain ⟨hd',hw'⟩ := centered_range μ hs.1.continuous hs.2.1 (cover_global_value hK hb)
  refine ⟨hs',fun v c hv => mean_unique μ hd hJ hv hs',?_,?_,?_,?_⟩
  · exact (mean_chartHolder d α e hb).trans ((add_le_add hh hd').trans_eq (two_mul C).symm)
  · intro x X
    simp only [w,CTW.translate_form]
    exact hr x X
  · intro a y hy
    obtain ⟨h₁,h₂⟩ := mean_derivatives (E:=E) u (p a) d
    refine ⟨hw' _,?_,?_⟩
    · exact h₁.symm ▸ (hb a y hy).2.1
    · unfold Jet.d2 at h₂
      exact h₂.symm ▸ (hb a y hy).2.2
  · intro a j k x hx y hy hxy
    exact (mean_quotient u (p a) d α (e j) (e k) x y).le.trans (hp a j k x hx y hy hxy)

end MAKH.AH
