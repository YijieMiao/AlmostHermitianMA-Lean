module

public import MAKH.AscoliApprox

@[expose] public section

/-!
# MA §4.2–4.4. Reduction to smooth solvability and estimates

The two outstanding analytic inputs are explicit hypotheses on smooth
right-hand sides and smooth potentials only. Mollification, simultaneous
subsequence extraction, preservation of the exponent, both comparisons
with χ and identification of continuous viscosity solutions are proved.
-/

noncomputable section

open Bundle Filter Set Topology
open scoped Manifold ContDiff
namespace MAKH.AH
open MAKH.Chart MAKH.Mollify

variable {ι τ : Type*} [Fintype ι] [Fintype τ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ} {p : ι → M} {K : ι → Set E}
  {A H α R : ℝ} {Ω : ℝ → ℝ}

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Conditional completion of Theorem 1.1 and the Hölder case of
Corollary 4.2. The final C is chosen before the possibly nonsmooth F. -/
theorem holder_completion (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (hK : CoordinateCover p K)
    (e : OrthonormalBasis τ ℝ E) (hA : 0 ≤ A) (hH : 0 ≤ H) (hα : 0 < α) (h1 : α < 1)
    (hex : ∀ G : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ G →
      ∃ u b, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u ∧ solution n hw hχ u G b)
    (hest : ∀ B : ℝ, 0 ≤ B → ∃ κ T : ℝ, 0 < κ ∧ 0 ≤ T ∧
      ∀ (u G : M → ℝ) (b : ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ G →
        (∀ x, |G x| ≤ A) → (∀ x y, |G x - G y| ≤ B * dist x y ^ α) →
        ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u → solution n hw hχ u G b →
        EllipticWindow J ωg κ u ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound T (localPotential E u (p a)) x) ∧
        ∀ a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
          partialHolderQuotient α (localPotential E u (p a)) (e j) (e k) x y ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : M → ℝ, (∀ x, |F x| ≤ A) →
      (∀ x y, |F x - F y| ≤ H * dist x y ^ α) →
      ∃ u b, solution n hw hχ u F b ∧
        (∀ v c, solution n hw hχ v F c → v = u ∧ c = b) ∧
        (∀ v c, viscosity n hw hχ v F c → v = u ∧ c = b) ∧
        |b| + chartHolder p K e α u ≤ C ∧ ReferenceBounds J ωg χ C u ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential E u (p a)) x) ∧
        ∀ a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
          partialHolderQuotient α (localPotential E u (p a)) (e j) (e k) x y ≤ C := by
  obtain ⟨B,hB,happrox⟩ := riemannian_holder_approximation (E := E) (M := M) hA hH hα h1.le
  obtain ⟨κ,T,hκ,hT,huniform⟩ := hest B hB
  obtain ⟨L,hL,hlim⟩ := solution_ascoli_holder (ι := ι) hd hJ hw hχ A e
  obtain ⟨P,hP,hcomp⟩ := reference_of_window hJ hw hχ hκ
  let H₀ : ι → τ → τ → ℝ := fun _ _ _ ↦ T
  let C := max P (max T (L + (3*T + ∑ a, ∑ j, ∑ k, H₀ a j k)))
  have hC : 0 < C := lt_max_of_lt_left hP
  have hTC : T ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro F hF hh
  obtain ⟨G,hG,hdata⟩ := happrox F hF hh
  choose φ β hφ hs using fun i ↦ hex (G i) (hdata i).1
  have hest' (i : ℕ) := huniform _ _ _ (hdata i).1 (hdata i).2.1 (hdata i).2.2.2
    (hφ i) (hs i)
  obtain ⟨σ,hσ,u,b,hβ,hb,hconv,hsol,huniq,hwin,hjet,_,hsum,_⟩ :=
    hlim φ G β F p K κ T α H₀ hs (fun i ↦ (hdata i).2.1) hG.tendsto_at hK hκ
      (fun i ↦ (hest' i).1) hT (fun i ↦ (hest' i).2.1) hα (fun _ _ _ ↦ hT)
      (fun i ↦ (hest' i).2.2)
  refine ⟨u,b,hsol,fun v c hv ↦ solution_unique hd hJ hw hχ hv hsol,
    fun v c hv ↦ viscosity_unique hd hJ hsol hv,?_,hcomp C (le_max_left _ _) u hwin,?_,?_⟩
  · exact (add_le_add hb (add_le_add (chartC2_le hT hjet) hsum)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · intro a x hx
    obtain ⟨h₀,h₁,h₂⟩ := hjet a x hx
    exact ⟨h₀.trans hTC,h₁.trans hTC,h₂.trans hTC⟩
  · intro a j k x hx y hy hne
    have ht (z : E) (hz : z ∈ interior (K a)) :
        Tendsto (fun i ↦ secondPartial (localPotential E (φ (σ i)) (p a)) (e j) (e k) z)
          atTop (𝓝 (secondPartial (localPotential E u (p a)) (e j) (e k) z)) :=
      (((hconv.2 a).2.tendsto_at hz).eval_const (e j)).eval_const (e k)
    exact le_of_tendsto (((ht x hx).sub (ht y hy)).abs.div_const (‖x-y‖ ^ α))
      (Eventually.of_forall fun i ↦ ((hest' (σ i)).2.2 a j k x hx y hy hne).trans hTC)

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Conditional completion of the C² existence assertion of Theorem 1.2
and of Corollary 4.2. The output modulus is uniform in the original F. -/
theorem root_dini_completion (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (hK : CoordinateCover p K)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R (1/2))
    (hex : ∀ G : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ G →
      ∃ u b, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u ∧ solution n hw hχ u G b)
    (hest : ∀ S : ℝ, 1 ≤ S → DiniAt (scaled S Ω) (R/S) (1/2) →
      ∃ (κ T r : ℝ) (m : ι → ℝ → ℝ), 0 < κ ∧ 0 ≤ T ∧ 0 < r ∧
      (∀ a, Tendsto (m a) (𝓝[>] 0) (𝓝 0)) ∧
      ∀ (u G : M → ℝ) (b : ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ G →
        (∀ x, |G x| ≤ A) → IsDataModulus G (scaled S Ω) (R/S) →
        ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u → solution n hw hχ u G b →
        EllipticWindow J ωg κ u ∧
        (∀ a, ∀ x ∈ K a, JetBound T (localPotential E u (p a)) x) ∧
        ∀ a, ∀ x ∈ K a, ∀ y ∈ K a, 0 < ‖x-y‖ → ‖x-y‖ < r →
          ‖fderiv ℝ (fderiv ℝ (localPotential E u (p a))) x -
            fderiv ℝ (fderiv ℝ (localPotential E u (p a))) y‖ ≤ m a ‖x-y‖) :
    ∃ (C r : ℝ) (m : ι → ℝ → ℝ), 0 < C ∧ 0 < r ∧
      (∀ a, Tendsto (m a) (𝓝[>] 0) (𝓝 0)) ∧
      ∀ F : M → ℝ, (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      ∃ u b, solution n hw hχ u F b ∧
        (∀ v c, solution n hw hχ v F c → v = u ∧ c = b) ∧
        (∀ v c, viscosity n hw hχ v F c → v = u ∧ c = b) ∧
        |b| + chartC2 p K u ≤ C ∧ ReferenceBounds J ωg χ C u ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential E u (p a)) x) ∧
        ∀ a, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), 0 < ‖x-y‖ → ‖x-y‖ < r →
          ‖fderiv ℝ (fderiv ℝ (localPotential E u (p a))) x -
            fderiv ℝ (fderiv ℝ (localPotential E u (p a))) y‖ ≤ m a ‖x-y‖ := by
  obtain ⟨S,hS,happrox⟩ := riemannian_smooth_approximation (E := E) (M := M) hA
  obtain ⟨κ,T,r,m,hκ,hT,hr,hm,huniform⟩ := hest S hS (scaled_root_dini hS hR hΩ hn hi)
  obtain ⟨L,hL,hlim⟩ := solution_ascoli_modulus (ι := ι) hd hJ hw hχ A
  obtain ⟨P,hP,hcomp⟩ := reference_of_window hJ hw hχ hκ
  let C := max P (max T (L + 3*T))
  have hC : 0 < C := lt_max_of_lt_left hP
  have hTC : T ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨C,r,m,hC,hr,hm,?_⟩
  intro F hF hmod
  obtain ⟨G,hG,hdata⟩ := (happrox F Ω R hmod hF).2.2
  choose φ β hφ hs using fun i ↦ hex (G i) (hdata i).1
  have hest' (i : ℕ) := huniform _ _ _ (hdata i).1 (hdata i).2.1 (hdata i).2.2.2
    (hφ i) (hs i)
  obtain ⟨_,_,u,b,_,hb,_,hsol,_,hwin,hjet,hfinal⟩ :=
    hlim φ G β F p K κ T r m hs (fun i ↦ (hdata i).2.1) hG.tendsto_at hK hκ
      (fun i ↦ (hest' i).1) hT (fun i ↦ (hest' i).2.1) hr hm (fun i ↦ (hest' i).2.2)
  refine ⟨u,b,hsol,fun v c hv ↦ solution_unique hd hJ hw hχ hv hsol,
    fun v c hv ↦ viscosity_unique hd hJ hsol hv,?_,hcomp C (le_max_left _ _) u hwin,?_,hfinal⟩
  · exact (add_le_add hb (chartC2_le hT hjet)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · intro a x hx
    obtain ⟨h₀,h₁,h₂⟩ := hjet a x hx
    exact ⟨h₀.trans hTC,h₁.trans hTC,h₂.trans hTC⟩

end MAKH.AH
