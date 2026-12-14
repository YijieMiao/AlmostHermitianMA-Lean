module

public import MAKH.AscoliExact
public import MAKH.Viscosity
public import MAKH.MollifyData

@[expose] public section

/-!
# Chart norm and the reference form in MA Theorem 1.1

Use a fixed finite coordinate cover. The C² part is the supremum of
the sum of the value and the first two derivative norms. The Hölder
part is the sum of the individual scalar seminorms. As with any real
supremum we retain actual bounds, to rule out the unbounded convention.
-/

noncomputable section
open Bundle Filter Set Topology
open scoped Manifold ContDiff

namespace MAKH.AH
open MAKH.Intrinsic MAKH.Chart

variable {ι τ : Type*}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {p : ι → M} {K : ι → Set E}

/-- The C² part of the chart norm on the fixed cover. -/
def chartC2 (p : ι → M) (K : ι → Set E) (u : M → ℝ) : ℝ :=
  sSup {r | ∃ a, ∃ z ∈ interior (K a),
    let v := localPotential E u (p a)
    ‖v z‖ + ‖fderiv ℝ v z‖ + ‖fderiv ℝ (fderiv ℝ v) z‖ = r}

/-- The full norm used for a fixed choice of smaller charts and coordinates. -/
def chartHolder [Fintype ι] [Fintype τ] (p : ι → M) (K : ι → Set E)
    (e : OrthonormalBasis τ ℝ E) (α : ℝ) (u : M → ℝ) : ℝ :=
  chartC2 p K u +
    ∑ a, ∑ j, ∑ k, partialHolderSeminorm α (localPotential E u (p a)) (e j) (e k)
      (interior (K a))

theorem chartC2_le {u : M → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ a, ∀ z ∈ interior (K a), JetBound C (localPotential E u (p a)) z) :
    chartC2 p K u ≤ 3*C := by
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨a,z,hz,rfl⟩
  obtain ⟨h₀,h₁,h₂⟩ := hb a z hz
  linarith only [h₀,h₁,h₂]

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

/-- Comparison with χ as stated in (holder). -/
def ReferenceBounds (J : EndField E M) (ωg χ : TwoField E M) (C : ℝ) (u : M → ℝ) : Prop :=
  ∀ x X, let Y := inFrame J x (chartAt E x x) X
    C⁻¹ * atCenter χ x X Y ≤ potentialForm u (inFrame J) (atCenter ωg) x X Y ∧
    potentialForm u (inFrame J) (atCenter ωg) x X Y ≤ C * atCenter χ x X Y

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M]

private theorem compare_centers (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x X, let Y := inFrame J x (chartAt E x x) X
      atCenter ωg x X Y ≤ A * atCenter χ x X Y := by
  obtain ⟨A,hA,ha⟩ := uniform_compare hJ hw hχ
  refine ⟨A,hA,fun x X ↦ ?_⟩
  let z := extChartAt 𝓘(ℝ,E) x x
  change ωg _ (Riemannian.chartTangent x z X)
    (Riemannian.chartTangent x z (inFrame J x z X)) ≤
    A * χ _ (Riemannian.chartTangent x z X) (Riemannian.chartTangent x z (inFrame J x z X))
  rw [frame_intertwines J x (mem_extChartAt_target x)]
  exact ha _ _

/-- Uniformity over all potentials, including enlargements of the final
constant so that the very same number can be used in both estimates. -/
theorem reference_of_window (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ L : ℝ, 0 < L ∧ ∀ C ≥ L, ∀ u, EllipticWindow J ωg κ u → ReferenceBounds J ωg χ C u := by
  obtain ⟨A,hA,ha⟩ := compare_centers hJ hw hχ
  obtain ⟨B,hB,hb⟩ := compare_centers hJ hχ hw
  let L := max (κ⁻¹ * A) (B * κ⁻¹)
  have hL : 0 < L := lt_max_of_lt_left (by positivity)
  refine ⟨L,hL,?_⟩
  intro C hC u hu x X
  have hc := hL.trans_le hC
  let Y := inFrame J x (chartAt E x x) X
  have hω : 0 ≤ atCenter ωg x X Y := by
    by_cases hx : X = 0
    · simp [hx]
    · exact (center_positive hw x X hx).le
  have hχ' : 0 ≤ atCenter χ x X Y := by
    by_cases hx : X = 0
    · simp [hx]
    · exact (center_positive hχ x X hx).le
  constructor
  · refine le_trans ?_ (hu x X).1
    apply (inv_mul_le_iff₀ hc).mpr
    refine (hb x X).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_inv_le_iff₀ hκ).mp ((le_max_right _ _).trans hC)) hω
  · refine (hu x X).2.trans ?_
    calc
      _ ≤ κ⁻¹ * (A * atCenter χ x X Y) := mul_le_mul_of_nonneg_left (ha x X) (by positivity)
      _ ≤ C * atCenter χ x X Y := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hC) hχ'

end MAKH.AH
