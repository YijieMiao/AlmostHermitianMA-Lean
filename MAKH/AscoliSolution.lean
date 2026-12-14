module

public import MAKH.AscoliChange
public import MAKH.AlmostDensity
public import MAKH.AlmostUnique

@[expose] public section

/-!
# MA §4.3. Existence of a normalized classical limit

All subsequence quantifiers are conclusions. The analytic inputs are
uniform bounds, ellipticity and equicontinuity for the approximants.
In particular no chart-center convergence outside the cover is assumed.
-/

noncomputable section

open Bundle Filter Topology Set
open scoped Manifold ContDiff

namespace MAKH.AH
open MAKH.Chart MAKH.Intrinsic

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {p : ι → M} {K : ι → Set E} {φ : ℕ → M → ℝ}
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
  {F : ℕ → M → ℝ} {f : M → ℝ} {β : ℕ → ℝ} {κ B C : ℝ}

/-- Two-sided comparison against the original positive form on real
vectors. The same κ is used before and after taking the limit. -/
def EllipticWindow (J : EndField E M) (ωg : TwoField E M) (κ : ℝ) (u : M → ℝ) : Prop :=
  ∀ x X, let Y := inFrame J x (chartAt E x x) X
    κ * atCenter ωg x X Y ≤ potentialForm u (inFrame J) (atCenter ωg) x X Y ∧
    potentialForm u (inFrame J) (atCenter ωg) x X Y ≤ κ⁻¹ * atCenter ωg x X Y

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [Finite ι]
  [CompactSpace M] [Nonempty M]

/-- Pass to the limit in the nonlinear exterior-power equation, the
supremum normalization and both ellipticity inequalities. -/
theorem solution_ascoli (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hs : ∀ i, solution n hw hχ (φ i) (F i) (β i))
    (hF : ∀ x, Tendsto (fun i ↦ F i x) atTop (𝓝 (f x)))
    (hK : CoordinateCover p K) (hb : ∀ i, |β i| ≤ B)
    (hκ : 0 < κ) (hell : ∀ i, EllipticWindow J ωg κ (φ i))
    (hC : 0 ≤ C) (hu : ∀ i a, ∀ x ∈ K a, JetBound C (localPotential E (φ i) (p a)) x)
    (he : ∀ a, UniformEquicontinuous
      (fun i (x : K a) ↦ fderiv ℝ (fderiv ℝ (localPotential E (φ i) (p a))) x)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (ψ : M → ℝ) (b : ℝ),
      Tendsto (β ∘ σ) atTop (𝓝 b) ∧ |b| ≤ B ∧ ChartConvergence p K (φ ∘ σ) ψ ∧
      solution n hw hχ ψ f b ∧ EllipticWindow J ωg κ ψ ∧
      ∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential E ψ (p a)) x := by
  obtain ⟨σ,hσ,ψ,b,hb',hbnd,hv,hconv,hest⟩ :=
    chart_ascoli hK (fun i ↦ (hs i).1) hb hC hu he
  have hnorm := normalized_uniform_limit (φ := φ ∘ σ)
    (fun i ↦ (hs (σ i)).1.continuous) (fun i ↦ (hs (σ i)).2.1) hconv.1
  have hc {u : M → ℝ} (h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 u) (x : M) :=
    (chartAt E x).open_target.contDiffOn_iff.mp
      (potential_smoothOn h x (Subset.refl _)) (mem_chart_target E x)
  have hj := hconv.center hK (fun i ↦ (hs (σ i)).1) hv
  have hl (x : M) := potentialForm_limit (φ := φ ∘ σ) (ψ := ψ) (J := inFrame J)
    («ω» := atCenter ωg) (χ := atCenter χ) (F := F ∘ σ) (G := f) (x := x) hd
    (fun i ↦ hc (hs (σ i)).1 x) (hc hv x) (hj x).1 (hj x).2
    (frame_differentiable hJ x) (frame_square hJ x (mem_extChartAt_target x))
    (center_skew hw x) (center_type hw x) (center_positive hw x)
    (center_skew hχ x) (center_type hχ x) (center_positive hχ x) hκ
    (fun i ↦ hell (σ i) x) ((hF x).comp hσ.tendsto_atTop) hb'
    (fun i ↦ (hs (σ i)).2.2.2 x)
  exact ⟨σ,hσ,ψ,b,hb',hbnd,hconv,
    ⟨hv,hnorm,fun x ↦ (hl x).2.1,fun x ↦ (hl x).2.2⟩,
    fun x ↦ (hl x).1,hest⟩

private theorem limit_distance {Y : Type*} [NormedAddCommGroup Y] {u v : ℕ → Y} {x y : Y}
    {A : ℝ} (h₁ : Tendsto u atTop (𝓝 x)) (h₂ : Tendsto v atTop (𝓝 y))
    (hb : ∀ i, ‖u i - v i‖ ≤ A) : ‖x-y‖ ≤ A :=
  le_of_tendsto (h₁.sub h₂).norm (Eventually.of_forall hb)

/-- The modulus version of the completion argument. The bound for the
constants is obtained from geometry and the data before the sequence
is quantified. The same chart modulus passes to the unique limit even
if it is supplied only at sufficiently small positive radii. -/
theorem solution_ascoli_modulus [ConnectedSpace M]
    (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (D : ℝ) :
    ∃ L : ℝ, 0 < L ∧
    ∀ (φ F : ℕ → M → ℝ) (β : ℕ → ℝ) (f : M → ℝ)
      (p : ι → M) (K : ι → Set E) (κ C r : ℝ) (Ω : ι → ℝ → ℝ),
    (∀ i, solution n hw hχ (φ i) (F i) (β i)) →
    (∀ i x, |F i x| ≤ D) → (∀ x, Tendsto (fun i ↦ F i x) atTop (𝓝 (f x))) →
    CoordinateCover p K → 0 < κ → (∀ i, EllipticWindow J ωg κ (φ i)) →
    0 ≤ C → (∀ i a, ∀ x ∈ K a, JetBound C (localPotential E (φ i) (p a)) x) →
    0 < r → (∀ a, Tendsto (Ω a) (𝓝[>] 0) (𝓝 0)) →
    (∀ i a, ∀ x ∈ K a, ∀ y ∈ K a, 0 < ‖x-y‖ → ‖x-y‖ < r →
      ‖fderiv ℝ (fderiv ℝ (localPotential E (φ i) (p a))) x -
        fderiv ℝ (fderiv ℝ (localPotential E (φ i) (p a))) y‖ ≤ Ω a ‖x-y‖) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (ψ : M → ℝ) (b : ℝ),
      Tendsto (β ∘ σ) atTop (𝓝 b) ∧ |b| ≤ L ∧ ChartConvergence p K (φ ∘ σ) ψ ∧
      solution n hw hχ ψ f b ∧ (∀ u c, solution n hw hχ u f c → ψ = u ∧ b = c) ∧
      EllipticWindow J ωg κ ψ ∧
      (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential E ψ (p a)) x) ∧
      ∀ a, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), 0 < ‖x-y‖ → ‖x-y‖ < r →
        ‖fderiv ℝ (fderiv ℝ (localPotential E ψ (p a))) x -
          fderiv ℝ (fderiv ℝ (localPotential E ψ (p a))) y‖ ≤ Ω a ‖x-y‖ := by
  obtain ⟨L,hL,hbound⟩ := density_bounds hd hJ hw hχ D
  refine ⟨L,hL,?_⟩
  intro φ F β f p K κ C r Ω hs hD hF hK hκ hell hC hu hr hΩ hm
  have hb (i : ℕ) := (hbound _ _ _ (hs i) (hD i)).1
  have he (a : ι) := uniform_of_modulus
    (f := fun i ↦ fderiv ℝ (fderiv ℝ (localPotential E (φ i) (p a)))) (K := K a)
    hr (hΩ a) (fun i ↦ hm i a)
  obtain ⟨σ,hσ,ψ,b,hβ,hb',hconv,hsol,hwin,hjet⟩ :=
    solution_ascoli hd hJ hw hχ hs hF hK hb hκ hell hC hu he
  refine ⟨σ,hσ,ψ,b,hβ,hb',hconv,hsol,
    fun _ _ h ↦ solution_unique hd hJ hw hχ hsol h,hwin,hjet,?_⟩
  intro a x hx y hy hpos hlt
  have ht := (hconv.2 a).2
  exact limit_distance (Y := E →L[ℝ] E →L[ℝ] ℝ)
    (ht.tendsto_at hx) (ht.tendsto_at hy) (fun i ↦
    hm (σ i) a x (interior_subset hx) y (interior_subset hy) hpos hlt)

end MAKH.AH
