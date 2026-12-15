module

public import MAKH.PaperDini
public import MAKH.PaperTrace

/-!
# Ordinary Dini data and smooth approximation

The argument here adapts AscoliData, TraceWindowCompletion, TraceWindowBound
and MainDiniChart to exponent one. The only outstanding smooth estimate is
explicit in the type of the last reduction. In particular no square root
Dini assumption enters the smoothing, compactness or identification steps.
-/

@[expose] public section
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
/-- Compactness for ordinary Dini moduli, given smooth estimates in charts. -/
theorem ordinary_completion (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (hK : CoordinateCover p K)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R 1)
    (hex : ∀ G : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ G →
      ∃ u b, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u ∧ solution n hw hχ u G b)
    (hest : ∀ S : ℝ, 1 ≤ S → DiniAt (scaled S Ω) (R/S) 1 →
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
  obtain ⟨κ,T,r,m,hκ,hT,hr,hm,huniform⟩ := hest S hS (scaled_dini hS hR hΩ hn hi)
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
end

@[expose] public section
open MAKH.Mollify MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint Bundle Set Filter Topology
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

/-- The full C² conclusion for ordinary Dini data follows from smooth
CTW solvability and a uniform intrinsic trace estimate on the smooth
approximation classes. Both inputs are restricted to smooth data. -/
theorem ordinary_of_smooth_trace (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hK : CoordinateCover p K)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R 1)
    (hex : ∀ G : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ G →
      ∃ u b, ContMDiff I₀ 𝓘(ℝ) ∞ u ∧ solution n hw hχ u G b)
    (htrace : ∀ S : ℝ, 1 ≤ S → DiniAt (scaled S Ω) (R/S) 1 →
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
        |b| + chartC2 p K u ≤ C ∧ ReferenceBounds J ωg χ C u ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential V u (p a)) x) ∧
        ∀ a, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), 0 < ‖x-y‖ → ‖x-y‖ < r →
          ‖fderiv ℝ (fderiv ℝ (localPotential V u (p a))) x -
            fderiv ℝ (fderiv ℝ (localPotential V u (p a))) y‖ ≤ m a ‖x-y‖ := by
  have : IsContinuousRiemannianBundle V (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=V)
      (V:=fun x : M ↦ TangentSpace I₀ x)
  refine ordinary_completion hd hJ hw hχ hK hA hR hΩ hnn hi hex ?_
  intro S hS hs
  obtain ⟨T,ht⟩ := htrace S hS hs
  obtain ⟨κ,B,r,m,hκ,_,hB,hr,_,_,hm,he⟩ :=
    estimates_of_trace hd hn hJ hw hχ hg hK (R/S) A T (scaled S Ω)
      (scaled_dini hS hR hΩ hnn hi)
  refine ⟨κ,B,r,fun _ => m,hκ,hB.le,hr,fun _ => hm,?_⟩
  intro u G b hG hA' hm' hu hsol
  obtain ⟨τ,hτ⟩ := (trace_exists hd hJ hw hχ u).exists
  obtain ⟨hwnd,hjet,hmod⟩ := he u G b τ hsol hu hA' hm' hτ
    (ht u G b τ hG hA' hm' hu hsol hτ)
  exact ⟨hwnd,hjet,fun a x hx y hy _ => hmod a x hx y hy⟩

end MAKH.Frozen
end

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
theorem ordinary_bound (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hK : CoordinateCover p K)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R 1)
    (hex : ∀ G : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ G →
      ∃ u b, ContMDiff I₀ 𝓘(ℝ) ∞ u ∧ solution n hw hχ u G b)
    (htrace : ∀ S : ℝ, 1 ≤ S → DiniAt (scaled S Ω) (R/S) 1 →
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
    ordinary_of_smooth_trace hd hn hJ hw hχ hg hK hA hR hΩ hnn hi hex htrace
  obtain ⟨H,hH,hreal⟩ := covariant_of_jets hK hB.le
  obtain ⟨T,hT,htr⟩ := uniform_trace_converse hd hJ hw hχ hg hH.le
  obtain ⟨G,hG,hgrad⟩ := dini_c1 hd hn hJ hw hχ hg R A Ω hi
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
end

open MAKH.Mollify MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint
open Bundle Set Filter Topology Metric
open scoped Manifold ContDiff
noncomputable section
namespace MAKH.PaperOne

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField V M} {ωg χ : TwoField V M}
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 140000

variable {A R : ℝ} {Ω : ℝ → ℝ}

/-- The trace hypothesis is required only on smooth approximate problems. -/
theorem ordinary_pullback_modulus (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R 1)
    (htrace : ∀ t : ℝ, 1 ≤ t → DiniAt (scaled t Ω) (R/t) 1 →
      ∃ T : ℝ, ∀ (u G : M → ℝ) (b : ℝ) (τ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ G →
        (∀ x, |G x| ≤ A) → IsDataModulus G (scaled t Ω) (R/t) →
        ContMDiff I₀ 𝓘(ℝ) ∞ u → solution n hw hχ u G b →
        TraceDensity n hw hχ u τ → (⨆ x, τ x) ≤ T)
    (γ : V → M) (S : Set V) (hs : IsCompact S)
    (hγ : ∀ z ∈ S, ContMDiffAt I₀ I₀ 2 γ z) :
    ∃ m : ℝ → ℝ, Monotone m ∧ m 0 = 0 ∧
      Tendsto m (𝓝[>] 0) (𝓝 0) ∧
    ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      ∀ x ∈ S, ∀ y ∈ S,
        ‖fderiv ℝ (fderiv ℝ (u ∘ γ)) x - fderiv ℝ (fderiv ℝ (u ∘ γ)) y‖ ≤ m ‖x-y‖ := by
  classical
  obtain ⟨s,r,_,hK⟩ := exists_coordinateCover (E:=V) (M:=M)
  let K := fun a : s => closedBall (chartAt V a.val a.val) (r a.val)
  obtain ⟨C,d,m,hC,hd',hm,hsol⟩ :=
    Frozen.ordinary_of_smooth_trace hd hn hJ hw hχ hg hK hA hR hΩ hnn hi
      (CTW.smooth_exists hd hn hJ hw hχ hg) htrace
  let Z := {u : M → ℝ // ∃ (F : M → ℝ) (b : ℝ), solution n hw hχ u F b ∧
    (∀ x, |F x| ≤ A) ∧ IsDataModulus F Ω R}
  let w := fun i : Z => i.val ∘ γ
  let f := fun i : Z => Jet.d2 (w i)
  have hl (z) (hz : z ∈ S) :
      ∃ U ∈ 𝓝 z, (∃ D : ℝ, ∀ i : Z, ∀ x ∈ U, ‖f i x‖ ≤ D) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ i : Z, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ δ → dist (f i x) (f i y) < ε := by
    obtain ⟨a,ha,hz'⟩ := hK.2.2.2 (γ z)
    let e := chartAt V a.val
    let g := e ∘ γ
    have hsm : ContMDiffAt I₀ I₀ 2 e (γ z) :=
      ((contMDiffOn_chart (I:=I₀) (n:=∞) (x:=a.val)).contMDiffAt
        (e.open_source.mem_nhds ha)).of_le (by simp)
    have hdg : ContDiffAt ℝ 2 g z := (hsm.comp z (hγ z hz)).contDiffAt
    have hs' : ∀ᶠ x in 𝓝 z, γ x ∈ e.source :=
      (hγ z hz).continuousAt.eventually (e.open_source.mem_nhds ha)
    have hlocal : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ 2 g x ∧ g x ∈ interior (K a) ∧
        ∀ᶠ y in 𝓝 x, γ y ∈ e.source :=
      (hdg.eventually (by simp)).and
        ((hdg.continuousAt.eventually (isOpen_interior.mem_nhds hz')).and hs'.eventually_nhds)
    obtain ⟨ρ,hρ,hsmall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hlocal
    let U := closedBall z ρ
    let u := fun i : Z => localPotential V i.val a.val
    have he (i : Z) (x) (hx : x ∈ U) : w i =ᶠ[𝓝 x] u i ∘ g := by
      have hx' := hsmall hx
      filter_upwards [hx'.2.2] with y hy
      exact (congrArg i.val (e.left_inv hy)).symm
    refine ⟨U,closedBall_mem_nhds z hρ,
      TraceForward.bounded_equicontinuous_precomp (isCompact_closedBall _ _) (hK.2.1 a).interior
        (fun _ hx ↦ (hsmall hx).1) (fun _ hx ↦ (hsmall hx).2.1) he
        (L:=C) (B:=C) hC.le ?_ ?_⟩
    · intro i x hx
      obtain ⟨F,b,hsi,hF,hmod⟩ := i.property
      obtain ⟨v,c,_,hu,_,_,_,hjet,_⟩ := hsol F hF hmod
      obtain ⟨rfl,rfl⟩ := hu i.val b hsi
      exact ⟨e.open_target.contDiffOn_iff.mp (potential_smoothOn hsi.1 a.val subset_rfl)
        (hK.2.2.1 a (interior_subset hx)),(hjet a x hx).2⟩
    · intro ε hε
      obtain ⟨δ,hδ,hv⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
        (((hm a).eventually (gt_mem_nhds hε)).and (Ioo_mem_nhdsGT hd'))
      refine ⟨δ,hδ,?_⟩
      intro i x hx y hy hxy
      obtain ⟨F,b,hsi,hF,hmod⟩ := i.property
      obtain ⟨v,c,_,hu,_,_,_,_,hm'⟩ := hsol F hF hmod
      obtain ⟨rfl,rfl⟩ := hu i.val b hsi
      by_cases heq : x = y
      · subst y
        exact (dist_eq_norm (Jet.d2 (u i) x) (Jet.d2 (u i) x)).symm.trans_lt
          ((dist_self _).trans_lt hε)
      rw [dist_eq_norm] at hxy
      have hn' := norm_sub_pos_iff.mpr heq
      have hh := hv (show ‖x-y‖ ∈ Ioc 0 δ from ⟨hn',hxy⟩)
      exact (hm' a x hx y hy hn' hh.2.2).trans_lt hh.1
  obtain ⟨m',hmono,h0,hm',hf⟩ := Manuscript.modulus_on_compact hs f hl
  refine ⟨m',hmono,h0,hm',?_⟩
  intro u F b hs' hF hmod x hx y hy
  have h := hf ⟨u,F,b,hs',hF,hmod⟩ x hx y hy
  rw [dist_eq_norm] at h
  exact h


end MAKH.PaperOne
