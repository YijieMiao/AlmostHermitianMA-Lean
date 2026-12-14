module

public import MAKH.TraceWindowCovariant

@[expose] public section
open TauCeti.Manifold MAKH.Riemannian MAKH.Mollify MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint Bundle Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace MAKH.Frozen

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField V M} {ωg χ : TwoField V M} {p : ι → M} {K : ι → Set V}
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable {A R : ℝ} {Ω : ℝ → ℝ}

/-- MA (bound), with every supremum on the actual manifold. Uniform
estimates, including the one for the covariant Hessian, apply also to
the normalized C² limit. No smoothness assumption on F or u remains. -/
theorem root_dini_bound (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hK : CoordinateCover p K)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R (1/2))
    (hex : ∀ G : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ G →
      ∃ u b, ContMDiff I₀ 𝓘(ℝ) ∞ u ∧ solution n hw hχ u G b)
    (htrace : ∀ S : ℝ, 1 ≤ S → DiniAt (scaled S Ω) (R/S) (1/2) →
      ∃ T : ℝ, ∀ (u G : M → ℝ) (b : ℝ) (τ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ G →
        (∀ x, |G x| ≤ A) → IsDataModulus G (scaled S Ω) (R/S) →
        ContMDiff I₀ 𝓘(ℝ) ∞ u → solution n hw hχ u G b →
        TraceDensity n hw hχ u τ → (⨆ x, τ x) ≤ T) :
    ∃ (C r : ℝ) (m : ι → ℝ → ℝ), 0 < C ∧ 0 < r ∧
      (∀ a, Tendsto (m a) (𝓝[>] 0) (𝓝 0)) ∧
      ∀ F : M → ℝ, (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      ∃ u b, solution n hw hχ u F b ∧
        (∀ v c, solution n hw hχ v F c → v = u ∧ c = b) ∧
        (∀ v c, viscosity n hw hχ v F c → v = u ∧ c = b) ∧
        (∃! τ, TraceDensity n hw hχ u τ ∧
          |b| + (⨆ x, |u x|) + (⨆ x, ‖mfderiv I₀ 𝓘(ℝ) u x‖) +
            hessianSup (E:=V) u + (⨆ x, τ x) ≤ C) ∧
        (∀ x (X Y : TangentSpace I₀ x),
          |TauCeti.Manifold.hessian I₀ u x X Y| ≤ C*‖X‖*‖Y‖) ∧
        ∀ a, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), 0 < ‖x-y‖ → ‖x-y‖ < r →
          ‖fderiv ℝ (fderiv ℝ (localPotential V u (p a))) x -
            fderiv ℝ (fderiv ℝ (localPotential V u (p a))) y‖ ≤ m a ‖x-y‖ := by
  obtain ⟨B,r,m,hB,hr,hm,hsol⟩ :=
    root_dini_of_smooth_trace hd hn hJ hw hχ hg hK hA hR hΩ hnn hi hex htrace
  obtain ⟨H,hH,hreal⟩ := covariant_of_jets hK hB.le
  obtain ⟨T,hT,htr⟩ := uniform_trace_converse hd hJ hw hχ hg hH.le
  have hdini := dini_half_implies_one hR (hΩ.mono Ioc_subset_Icc_self)
    (fun _ ht => hnn _ (Ioc_subset_Icc_self ht)) hi
  obtain ⟨G,hG,hgrad⟩ := dini_c1 hd hn hJ hw hχ hg R A Ω hdini
  refine ⟨G+H+T,r,m,by positivity,hr,hm,?_⟩
  intro F hF hmod
  obtain ⟨u,b,hs,huniq,hvis,_,_,hjet,hc⟩ := hsol F hF hmod
  have hh := hreal u hs.1 hjet
  have hess : hessianSup (E:=V) u ≤ H :=
    ciSup_le fun x => (norm_hessian_iff hH.le).mpr (hh x)
  obtain ⟨τ,ht,_,ht'⟩ := (htr u F b hs hh).exists
  refine ⟨u,b,hs,huniq,hvis,⟨τ,⟨ht,?_⟩,?_⟩,?_,hc⟩
  · exact add_le_add (add_le_add (hgrad u F b hs hF hmod) hess) ht'
  · exact fun _ ht'' => (trace_exists hd hJ hw hχ u).unique ht''.1 ht
  · intro x X Y
    exact (hh x X Y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hG,hT] : H ≤ G+H+T)
        (norm_nonneg _)) (norm_nonneg _))

end MAKH.Frozen
