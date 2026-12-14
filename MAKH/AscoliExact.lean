module

public import MAKH.AscoliClosure
public import MAKH.AscoliHolder
public import MAKH.AscoliSolution

@[expose] public section

/-! MA §4.3, lines 2015–2028. Uniform estimates on the open sets alone
give one subsequence with C² convergence and convergence in every smaller
Hölder seminorm. The exact original exponent and componentwise bounds
hold for the limit. -/

noncomputable section

open Bundle Filter Topology Set
open scoped Manifold ContDiff
namespace MAKH.AH
open MAKH.Chart

variable {ι τ : Type*} [Fintype ι] [Fintype τ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [ConnectedSpace M]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The fixed-exponent completion theorem, starting with normalized
approximating solutions and their a priori estimates. -/
theorem solution_ascoli_holder (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (D : ℝ)
    (e : OrthonormalBasis τ ℝ E) :
    ∃ L : ℝ, 0 < L ∧
    ∀ (φ F : ℕ → M → ℝ) (β : ℕ → ℝ) (f : M → ℝ)
      (p : ι → M) (K : ι → Set E) (κ C α : ℝ) (H : ι → τ → τ → ℝ),
    (∀ i, solution n hw hχ (φ i) (F i) (β i)) →
    (∀ i x, |F i x| ≤ D) → (∀ x, Tendsto (fun i ↦ F i x) atTop (𝓝 (f x))) →
    CoordinateCover p K → 0 < κ → (∀ i, EllipticWindow J ωg κ (φ i)) →
    0 ≤ C → (∀ i a, ∀ x ∈ interior (K a), JetBound C (localPotential E (φ i) (p a)) x) →
    0 < α → (∀ a j k, 0 ≤ H a j k) →
    (∀ i a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
      partialHolderQuotient α (localPotential E (φ i) (p a)) (e j) (e k) x y ≤ H a j k) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (ψ : M → ℝ) (b : ℝ),
      Tendsto (β ∘ σ) atTop (𝓝 b) ∧ |b| ≤ L ∧ ChartConvergence p K (φ ∘ σ) ψ ∧
      solution n hw hχ ψ f b ∧ (∀ u c, solution n hw hχ u f c → ψ = u ∧ b = c) ∧
      EllipticWindow J ωg κ ψ ∧
      (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential E ψ (p a)) x) ∧
      (∀ a j k, partialHolderSeminorm α (localPotential E ψ (p a)) (e j) (e k)
        (interior (K a)) ≤ H a j k) ∧
      ((∑ a, ∑ j, ∑ k, partialHolderSeminorm α (localPotential E ψ (p a)) (e j) (e k)
        (interior (K a))) ≤ ∑ a, ∑ j, ∑ k, H a j k) ∧
      ∀ γ : ℝ, 0 < γ → γ < α → ∀ a j k,
        Tendsto (fun i ↦ partialHolderSeminorm γ
          (localPotential E (φ (σ i)) (p a) - localPotential E ψ (p a))
          (e j) (e k) (interior (K a))) atTop (𝓝 0) := by
  obtain ⟨L,hL,ht⟩ := solution_ascoli_modulus (ι := ι) hd hJ hw hχ D
  refine ⟨L,hL,?_⟩
  intro φ F β f p K κ C α H hs hD hF hK hκ hell hC hu hα hH hquot
  let V (a : ι) := interior (K a)
  let A (a : ι) := closure (V a)
  obtain ⟨hA,he⟩ := hK.closed_interiors
  have hAV (a : ι) : interior (A a) = V a := he a
  let Ω (a : ι) (r : ℝ) := (∑ j, ∑ k, H a j k) * r ^ α
  let w := fun i a ↦ localPotential E (φ i) (p a)
  have hc {u : M → ℝ} (hsu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 u)
      (a : ι) (x : E) (hx : x ∈ A a) :
      ContDiffAt ℝ 2 (localPotential E u (p a)) x :=
    (chartAt E (p a)).open_target.contDiffOn_iff.mp
      (potential_smoothOn hsu (p a) (Subset.refl _)) (hA.2.2.1 a hx)
  have hb (i : ℕ) (a : ι) (x : E) (hx : x ∈ A a) : JetBound C (w i a) x :=
    jet_bound_closure (U := V a) hx (hc (hs i).1 a x hx) (hu i a)
  have hm (i : ℕ) (a : ι) (x : E) (hx : x ∈ A a) (y : E) (hy : y ∈ A a) :
      ‖fderiv ℝ (fderiv ℝ (w i a)) x - fderiv ℝ (fderiv ℝ (w i a)) y‖ ≤ Ω a ‖x-y‖ := by
    refine power_bound_closure (Y := E →L[ℝ] E →L[ℝ] ℝ) (U := V a)
      (f := fderiv ℝ (fderiv ℝ (w i a))) (C := ∑ j, ∑ k, H a j k) hα ?_ ?_ x hx y hy
    · exact fun z hz ↦ ((hc (hs i).1 a z hz).fderiv_right (m := 1) le_rfl).continuousAt_fderiv
        one_ne_zero
    · exact fun z hz t ht' hne ↦ second_modulus_of_partials e (w i a) (H a) hne
        (fun j k ↦ hquot i a j k z hz t ht' hne)
  obtain ⟨σ,hσ,ψ,b,hβ,hb',hconv,hsol,huniq,hwin,hjet,_⟩ :=
    ht φ F β f p A κ C 1 Ω hs hD hF hA hκ hell hC hb zero_lt_one
      (fun a ↦ power_modulus hα _) (fun i a x hx y hy _ _ ↦ hm i a x hx y hy)
  have hv : ChartConvergence p K (φ ∘ σ) ψ := by
    refine ⟨hconv.1,fun a ↦ ?_⟩
    have h' := hconv.2 a
    rw [hAV a] at h'
    exact h'
  have hjet' (a : ι) : ∀ x ∈ V a, JetBound C (localPotential E ψ (p a)) x := by
    rw [← hAV a]
    exact hjet a
  have hlim := finite_partial_limit (φ := φ ∘ σ) (ψ := ψ) (fun a ↦ (chartAt E (p a)).symm)
    V e α H hH (fun a z hz ↦ (hv.2 a).2.tendsto_at hz)
    (fun i ↦ hquot (σ i))
  refine ⟨σ,hσ,ψ,b,hβ,hb',hv,hsol,huniq,hwin,hjet',hlim.1,hlim.2,?_⟩
  intro γ hγ hγα a j k
  exact smaller_partial_limit (u := fun i ↦ w (σ i) a)
    (v := localPotential E ψ (p a)) (C := H a j k) hγ hγα
    (fun i z hz ↦ hc (hs (σ i)).1 a z (subset_closure hz))
    (fun z hz ↦ hc hsol.1 a z (subset_closure hz)) (hv.2 a).2 (e j) (e k)
    (fun i ↦ hquot (σ i) a j k)

end MAKH.AH
