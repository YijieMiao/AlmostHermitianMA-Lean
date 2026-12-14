module

import MAKH

open Bundle Module Filter Set Topology MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

open MAKH MAKH.CTW

open Intrinsic Strong Chart AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
  [IsManifold 𝓘(ℝ,E) ∞ M] {J : EndField E M} {ωg : TwoField E M}
  {hw : IsPositiveForm J ωg}
  [CompactSpace M] [ConnectedSpace M]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]


example (hw : IsPositiveForm J ωg)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι L : X →L[ℝ] Y) (m : X →L[ℝ] ℝ) (e : Y)
    (he : ∀ p, ev e p = 1) {A : X → Y}
    (hdA : HasStrictFDerivAt A (L - m.smulRight e) 0)
    (hA : ∀ᶠ z in 𝓝 (0:X), ∀ p,
      realWedge (potentialForm (ev (ι z)) (inFrame J) (atCenter ωg) p)
        (potentialForm_skew _ _ _ p (center_skew hw p)) ^ n =
      Real.exp (ev (A z) p + m z) • realWedge (atCenter ωg p) (center_skew hw p) ^ n) :
    ∀ z, Canonical n hw (ev (ι z)) (ev (L z)) :=
  canonical_of_residual hw ev ι L m e he hdA hA

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι L : X →L[ℝ] Y) (m : X →L[ℝ] ℝ) (e : Y)
    (hev : Function.Injective ev) (hi : Function.Injective ι) (hk : IsCompactOperator ι)
    (hu : ∀ x, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 (ev (ι x)))
    (hc : ∀ x, Canonical n hw (ev (ι x)) (ev (L x)))
    (hm : ∀ x c, (∀ p, ev (ι x) p = c) → m x = c) (he : ∀ p, ev e p = 1)
    {s : ℝ} (hs : 0 < s) (hsur : Function.Surjective (L - s • ι : X →L[ℝ] Y))
    {φ : X → Y} {a : X} (hφ : HasStrictFDerivAt φ (L - m.smulRight e) a) :
    Filter.map φ (𝓝 a) = 𝓝 (φ a) :=
  open_of_shift hd hJ ev ι L m e hev hi hk hu hc hm he hs hsur hφ

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hω : IsPositiveForm J ωg) :
    ∃ μ : Measure M, IsProbabilityMeasure μ ∧
      ∀ u f : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 u →
        Continuous f → Canonical n hω u f → ∫ p, f p ∂μ = 0 :=
  exists_invariant hd hJ hω

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hω : IsPositiveForm J ωg) (ν : Measure M) [IsProbabilityMeasure ν]
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ μ : Measure M, IsProbabilityMeasure μ ∧
      ∀ u f : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 u →
        Continuous f → Canonical n hω u f →
        (∫ p, s * u p - f p ∂μ) = s * ∫ p, u p ∂ν :=
  solve_adjoint hd hJ hω ν hs

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι L : X →L[ℝ] Y) (m : X →L[ℝ] ℝ) (e : Y)
    (hev : Function.Injective ev) (hi : Function.Injective ι) (hk : IsCompactOperator ι)
    (hu : ∀ x, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 (ev (ι x)))
    (hc : ∀ x, Canonical n hw (ev (ι x)) (ev (L x)))
    (hm : ∀ x c, (∀ p, ev (ι x) p = c) → m x = c) (he : ∀ p, ev e p = 1)
    {s : ℝ} (hs : 0 < s) (hsur : Function.Surjective (L - s • ι : X →L[ℝ] Y)) :
    ∃ (μ : Measure M) (R : Y ≃L[ℝ] X), IsProbabilityMeasure μ ∧
      (∀ u f : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 u →
        Continuous f → Canonical n hw u f → ∫ p, f p ∂μ = 0) ∧
      ∀ y : Y, m (R y) = -(∫ p, ev y p ∂μ) ∧
        L (R y) = y - (∫ p, ev y p ∂μ) • e ∧
        ((∃ x, L x = y) ↔ (∫ p, ev y p ∂μ) = 0) ∧
        ((∫ p, ev y p ∂μ) = 0 → ∃! x, L x = y ∧ m x = 0) :=
  solve_of_shift hd hJ ev ι L m e hev hi hk hu hc hm he hs hsur

open TauCeti.Manifold SobolevH1

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

local notation "I₀" => 𝓘(ℝ,E)
local notation "μ₀" => TauCeti.riemannianVolume I₀ M

example (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ (p : M) (V W : TangentSpace I₀ p),
      atCenter ωg p V (inFrame J p (chartAt E p p) W) = ⟪V,W⟫_ℝ) :
    ∃ b : SobolevH1 I₀ M →L[ℝ] Lp ℝ 2 μ₀,
      (∀ (u : C^∞⟮I₀, M; ℝ⟯) (f : C(M,ℝ)), Canonical n hw u f →
        WeakShift b 0 (ContinuousMap.toLp 2 μ₀ ℝ ((-2 : ℝ) • f)) (ofSmooth u)) ∧
      ∀ s : ℝ, 1 + ‖b‖^2 ≤ 2*s → ∀ f : Lp ℝ 2 μ₀,
        ∃! u, WeakShift b (2*s) ((-2 : ℝ) • f) u :=
  canonical_H1 hd hJ hw hg

example (ev : Y →L[ℝ] C(M,ℝ)) (ι L : X →L[ℝ] Y)
    (hev : Function.Injective ev)
    (U : X → SobolevH1 I₀ M) (b : SobolevH1 I₀ M →L[ℝ] Lp ℝ 2 μ₀)
    (hval : ∀ x, toLp (U x) = ContinuousMap.toLp 2 μ₀ ℝ (ev (ι x)))
    {c s : ℝ} (hc : 0 < c) (hs : 1 + ‖b‖^2 ≤ c*s)
    (hgreen : ∀ x, WeakShift b 0 (ContinuousMap.toLp 2 μ₀ ℝ ((-c) • ev (L x))) (U x))
    (hreg : ∀ u y, WeakShift b (c*s) (ContinuousMap.toLp 2 μ₀ ℝ (ev y)) u →
      ∃ x, U x = u) :
    Function.Surjective (L - s • ι : X →L[ℝ] Y) :=
  surjective_of_regularity ev ι L hev U b hval hc hs hgreen hreg

example (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ (p : M) (V W : TangentSpace I₀ p),
      atCenter ωg p V (inFrame J p (chartAt E p p) W) = ⟪V,W⟫_ℝ) :
    ∃ b : SobolevH1 I₀ M →L[ℝ] Lp ℝ 2 μ₀,
      ∀ s : ℝ, 1 + ‖b‖^2 ≤ 2*s → ∀ y : C(M,ℝ),
        ∃ u : SobolevH1 I₀ M,
          WeakShift b (2*s) (ContinuousMap.toLp 2 μ₀ ℝ ((-2 : ℝ) • y)) u ∧
          ∀ v : C^∞⟮I₀, M; ℝ⟯,
            ofSmooth v = u ↔ Canonical n hw v (fun p => y p + s * v p) :=
  smooth_representatives hd hJ hw hg
open scoped Distributions

open TauCeti TauCeti.PDE TopologicalSpace

example {d : Type*} [Fintype d] [DecidableEq d]
    {Ω : Opens (EuclideanSpace ℝ d)}
    {a : EuclideanSpace ℝ d → Matrix d d ℝ} {lo Λ : ℝ}
    {β : EuclideanSpace ℝ d → EuclideanSpace ℝ d} {c f : EuclideanSpace ℝ d → ℝ}
    (hel : UniformlyEllipticOn (Ω : Set _) a lo Λ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω)
    (hb : ContDiffOn ℝ ∞ β Ω) (hc : ContDiffOn ℝ ∞ c Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (β x) (c x)) ⊤
      (volume.restrict (Ω : Set _)))
    (hlp : MemLp f 2 (volume.restrict (Ω : Set _)))
    {u : W1p volume Ω 2}
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a β c u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in (Ω : Set _), f x * φ x) :
    ∃ g : EuclideanSpace ℝ d → ℝ, ContDiffOn ℝ ∞ g Ω ∧
      (W1p.value u : EuclideanSpace ℝ d → ℝ) =ᵐ[volume.restrict (Ω : Set _)] g :=
  smooth_of_test_equation hel ha hb hc hf hcoeff hlp hu

example (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ (p : M) (V W : TangentSpace I₀ p),
      atCenter ωg p V (inFrame J p (chartAt E p p) W) = ⟪V,W⟫_ℝ) :
    ∃ S : ℝ, 0 < S ∧ ∀ s : ℝ, S ≤ s → ∀ y : C(M,ℝ), ChartEnergy n hw s y →
      ∃ v : C^∞⟮I₀,M; ℝ⟯, Canonical n hw v (fun p => y p + s * v p) :=
  solve_of_chartEnergy hd hJ hw hg

section
example {M X Y : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hcont : Equicontinuous (fun x : Metric.closedBall (0:X) 1 => ⇑(ev (ι x))))
    (hint : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ x : X, ‖ι x‖ ≤ ε * ‖x‖ + C * ‖ev (ι x)‖) :
    IsCompactOperator ι :=
  compact_of_interpolation ev ι hcont hint
end

example (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ (p : M) (V W : TangentSpace I₀ p),
      atCenter ωg p V (inFrame J p (chartAt E p p) W) = ⟪V,W⟫_ℝ)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι L : X →L[ℝ] Y) (hev : Function.Injective ev)
    (hi : Function.Injective ι)
    (hu : ∀ x, ContMDiff I₀ 𝓘(ℝ) 2 (ev (ι x)))
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hdense : Dense {y : Y | ContMDiff I₀ 𝓘(ℝ) ∞ (ev y)})
    (hch : ∀ s : ℝ, 0 < s → ∀ y : Y,
      ContMDiff I₀ 𝓘(ℝ) ∞ (ev y) → ChartEnergy n hw s (ev y))
    (hest : ∀ s : ℝ, 0 < s → ∃ k : ℝ, 0 < k ∧ ∀ x,
      ‖x‖ ≤ k * (‖L x - s • ι x‖ + ‖ev (ι x)‖))
    (hcont : Equicontinuous (fun x : Metric.closedBall (0:X) 1 => ⇑(ev (ι x))))
    (hint : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ x : X, ‖ι x‖ ≤ ε * ‖x‖ + C * ‖ev (ι x)‖)
    (m : X →L[ℝ] ℝ) (e : Y)
    (hm : ∀ x c, (∀ p, ev (ι x) p = c) → m x = c)
    (he : ∀ p, ev e p = 1) {A : X → Y}
    (hdA : HasStrictFDerivAt A (L - m.smulRight e) 0)
    (hA : ∀ᶠ z in 𝓝 (0:X), ∀ p,
      realWedge (potentialForm (ev (ι z)) (inFrame J) (atCenter ωg) p)
        (potentialForm_skew _ _ _ p (center_skew hw p)) ^ n =
      Real.exp (ev (A z) p + m z) • realWedge (atCenter ωg p) (center_skew hw p) ^ n) :
    Filter.map A (𝓝 0) = 𝓝 (A 0) ∧
    ∃ μ : Measure M, IsProbabilityMeasure μ ∧
      ∀ y : Y, ((∃ x, L x = y) ↔ (∫ p, ev y p ∂μ) = 0) ∧
        ((∫ p, ev y p ∂μ) = 0 → ∃! x, L x = y ∧ m x = 0) :=
  open_of_estimates hd hJ hw hg ev ι L hev hi hu hinc hdense hch hest hcont hint m e
    hm he hdA hA
