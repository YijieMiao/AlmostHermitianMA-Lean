module

import MAKH

section
open Bundle Filter Topology Set Module
open scoped Manifold ContDiff
open MAKH MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {φ ψ F : M → ℝ} {b : ℝ}

variable [IsManifold 𝓘(ℝ,E) ∞ M]
variable [FiniteDimensional ℝ E] [CompactSpace M] [ConnectedSpace M] {n : ℕ}

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 φ)
    (he : ∀ p, realWedge (potentialForm φ (inFrame J) (atCenter ωg) p)
      (potentialForm_skew φ _ _ p (center_skew hw p)) ^ n =
      Real.exp (F p + b) • realWedge (atCenter χ p) (center_skew hχ p) ^ n) :
    ∃ c : ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 (fun p ↦ φ p - c) ∧
      solution n hw hχ (fun p ↦ φ p - c) F b :=
  normalize_equation_two hd hJ hw hχ hu he

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (t r : ℝ)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ)
    (hs : solution n hw hw φ (fun p ↦ t * F p) b)
    (hv : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 ψ) {c : ℝ}
    (he : let Ω := liftForms (potentialForm φ (inFrame J) (atCenter ωg))
          let hΩ := solution_background hJ hw hw hu hs
          ∀ p, realWedge (potentialForm ψ (inFrame J) (atCenter Ω) p)
            (potentialForm_skew ψ _ _ p (center_skew hΩ p)) ^ n =
          Real.exp ((r-t) * F p + c) • realWedge (atCenter Ω p) (center_skew hΩ p) ^ n) :
    ∃ u : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 u ∧
      solution n hw hw u (fun p ↦ r * F p) (b+c) :=
  relative_step_two hd hJ hw t r hu hs hv he

end

section
open Bundle Filter Topology Set Module
open scoped Manifold ContDiff

open MAKH MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedRing Y] [NormedAlgebra ℝ Y] [CompleteSpace Y]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [ConnectedSpace M] [T2Space M]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M} {F : M → ℝ}

local notation "I₀" => 𝓘(ℝ,E)

example
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hev : Function.Injective ev) (he : ∀ p, ev 1 p = 1)
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hi : Function.Injective ι)
    (hu : ∀ z, ContMDiff I₀ 𝓘(ℝ) 2 (ev (ι z)))
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hpart : ∀ p : M, ∃ U ∈ 𝓝 p,
      let u := fun x ↦ localPotential E (ev (ι x)) p
      (∀ a, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U,
        ev (T x) q = fderiv ℝ (u x) (chartAt E p q) a) ∧
      (∀ a b, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U,
        ev (T x) q = fderiv ℝ (fderiv ℝ (u x)) (chartAt E p q) a b))
    (hest : ∀ (Ω : TwoField E M) (hΩ : IsPositiveForm J Ω),
      ∃ K : ℝ, 0 < K ∧ ∀ x y, ContMDiff I₀ 𝓘(ℝ) ∞ (ev (ι x)) →
      Canonical n hΩ (ev (ι x)) (ev y) →
        ‖x‖ ≤ K * (‖y‖ + ‖ev (ι x)‖))
    (ha : ∀ f : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ f →
      (∀ (t : Icc (0:ℝ) 1) (φ : M → ℝ) (b : ℝ), ContMDiff I₀ 𝓘(ℝ) 2 φ →
        solution n hw hw φ (fun p ↦ (t:ℝ)*f p) b → ContMDiff I₀ 𝓘(ℝ) ∞ φ) ∧
      PathModulus 2 n hw f)
    (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F) :
    ∃! w : (M → ℝ) × ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ w.1 ∧ solution n hw hχ w.1 F w.2 :=
  existence_of_modulus_two hd hJ hw hχ ev ι hev he hmul hi hu hinc hpart hest ha hF

end

section
open Bundle Filter Topology Set Module
open scoped Manifold ContDiff

open MAKH MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong MAKH.TwoPoint

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedRing Y] [NormedAlgebra ℝ Y] [CompleteSpace Y]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M} {F : M → ℝ}

local notation "I₀" => 𝓘(ℝ,E)

example (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hev : Function.Injective ev) (he : ∀ p, ev 1 p = 1)
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hi : Function.Injective ι)
    (hu : ∀ z, ContMDiff I₀ 𝓘(ℝ) 2 (ev (ι z)))
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hpart : ∀ p : M, ∃ U ∈ 𝓝 p,
      let u := fun x ↦ localPotential E (ev (ι x)) p
      (∀ a, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U,
        ev (T x) q = fderiv ℝ (u x) (chartAt E p q) a) ∧
      (∀ a b, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U,
        ev (T x) q = fderiv ℝ (fderiv ℝ (u x)) (chartAt E p q) a b))
    (hest : ∀ (Ω : TwoField E M) (hΩ : IsPositiveForm J Ω),
      ∃ K : ℝ, 0 < K ∧ ∀ x y, ContMDiff I₀ 𝓘(ℝ) ∞ (ev (ι x)) →
      Canonical n hΩ (ev (ι x)) (ev y) →
        ‖x‖ ≤ K * (‖y‖ + ‖ev (ι x)‖))
    (hboot : ∀ f : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ f →
      ∀ (t : Icc (0:ℝ) 1) (φ : M → ℝ) (b : ℝ), ContMDiff I₀ 𝓘(ℝ) 2 φ →
        solution n hw hw φ (fun p ↦ (t:ℝ)*f p) b → ContMDiff I₀ 𝓘(ℝ) ∞ φ)
    (htrace : ∀ (A R : ℝ) (Ω : ℝ → ℝ), 0 ≤ A → 0 < R → MonotoneOn Ω (Icc 0 R) →
      (∀ t ∈ Icc 0 R, 0 ≤ Ω t) → DiniAt Ω R (1/2) →
      ∃ T : ℝ, ∀ (u G : M → ℝ) (b : ℝ) (τ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ G →
        (∀ x, |G x| ≤ A) → IsDataModulus G Ω R →
        ContMDiff I₀ 𝓘(ℝ) ∞ u → solution n hw hχ u G b →
        TraceDensity n hw hχ u τ → (⨆ x, τ x) ≤ T)
    : ∀ G : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ G →
      ∃ u b, ContMDiff I₀ 𝓘(ℝ) ∞ u ∧ solution n hw hχ u G b :=
  smooth_of_uniform_trace_two hd hn hJ hw hχ hg ev ι hev he hmul hi hu hinc hpart hest hboot htrace

end

section
open Bundle Filter Topology Set Module
open scoped Manifold ContDiff

open MAKH MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong MAKH.TwoPoint

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedRing Y] [NormedAlgebra ℝ Y] [CompleteSpace Y]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M} {F : M → ℝ}

local notation "I₀" => 𝓘(ℝ,E)

open MAKH.Mollify

variable {ι₀ : Type*} [Fintype ι₀] {p : ι₀ → M} {K : ι₀ → Set E}
  {A R : ℝ} {Ω : ℝ → ℝ}

set_option maxHeartbeats 1400000

example (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hev : Function.Injective ev) (he : ∀ p, ev 1 p = 1)
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hi : Function.Injective ι)
    (hu : ∀ z, ContMDiff I₀ 𝓘(ℝ) 2 (ev (ι z)))
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hpart : ∀ p : M, ∃ U ∈ 𝓝 p,
      let u := fun x ↦ localPotential E (ev (ι x)) p
      (∀ a, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U,
        ev (T x) q = fderiv ℝ (u x) (chartAt E p q) a) ∧
      (∀ a b, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U,
        ev (T x) q = fderiv ℝ (fderiv ℝ (u x)) (chartAt E p q) a b))
    (hest : ∀ (Ω : TwoField E M) (hΩ : IsPositiveForm J Ω),
      ∃ K : ℝ, 0 < K ∧ ∀ x y, ContMDiff I₀ 𝓘(ℝ) ∞ (ev (ι x)) →
      Canonical n hΩ (ev (ι x)) (ev y) →
        ‖x‖ ≤ K * (‖y‖ + ‖ev (ι x)‖))
    (hboot : ∀ f : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ f →
      ∀ (t : Icc (0:ℝ) 1) (φ : M → ℝ) (b : ℝ), ContMDiff I₀ 𝓘(ℝ) 2 φ →
        solution n hw hw φ (fun p ↦ (t:ℝ)*f p) b → ContMDiff I₀ 𝓘(ℝ) ∞ φ)
    (htrace : ∀ (A R : ℝ) (Ω : ℝ → ℝ), 0 ≤ A → 0 < R → MonotoneOn Ω (Icc 0 R) →
      (∀ t ∈ Icc 0 R, 0 ≤ Ω t) → DiniAt Ω R (1/2) →
      ∃ T : ℝ, ∀ (u G : M → ℝ) (b : ℝ) (τ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ G →
        (∀ x, |G x| ≤ A) → IsDataModulus G Ω R →
        ContMDiff I₀ 𝓘(ℝ) ∞ u → solution n hw hχ u G b →
        TraceDensity n hw hχ u τ → (⨆ x, τ x) ≤ T)
    (hK : CoordinateCover p K)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi' : DiniAt Ω R (1/2)) :
    ∃ (C r : ℝ) (m : ι₀ → ℝ → ℝ), 0 < C ∧ 0 < r ∧
      (∀ a, Tendsto (m a) (𝓝[>] 0) (𝓝 0)) ∧
      ∀ F : M → ℝ, (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      ∃ u b, solution n hw hχ u F b ∧
        (∀ v c, solution n hw hχ v F c → v = u ∧ c = b) ∧
        (∀ v c, viscosity n hw hχ v F c → v = u ∧ c = b) ∧
        |b| + chartC2 p K u ≤ C ∧ ReferenceBounds J ωg χ C u ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential E u (p a)) x) ∧
        ∀ a, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), 0 < ‖x-y‖ → ‖x-y‖ < r →
          ‖fderiv ℝ (fderiv ℝ (localPotential E u (p a))) x -
            fderiv ℝ (fderiv ℝ (localPotential E u (p a))) y‖ ≤ m a ‖x-y‖ :=
  root_dini_of_uniform_trace_two hd hn hJ hw hχ hg ev ι hev he hmul hi hu hinc hpart hest hboot htrace hK hA hR hΩ hnn hi'

end

section
open MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint Bundle Set Filter Topology Metric
open scoped NNReal Manifold ContDiff
open MAKH MAKH.CTW

variable {m n : ℕ}
local notation "d" => Fin (m+1)
local notation "V" => EuclideanSpace ℝ (Fin (m+1))
local notation "I₀" => 𝓘(ℝ,V)

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) M]
  [CompactSpace M] [ConnectedSpace M] [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) ∞ (EuclideanSpace ℝ (Fin (m+1))) (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
  [IsRiemannianManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) M]
  {J : EndField (EuclideanSpace ℝ (Fin (m+1))) M}
  {ωg χ : TwoField (EuclideanSpace ℝ (Fin (m+1))) M}

set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 210000

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedRing Y] [NormedAlgebra ℝ Y] [CompleteSpace Y]

example (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hev : Function.Injective ev) (he : ∀ p, ev 1 p = 1)
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hi : Function.Injective ι)
    (hu : ∀ z, ContMDiff I₀ 𝓘(ℝ) 2 (ev (ι z)))
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hpart : ∀ p : M, ∃ U ∈ 𝓝 p,
      let u := fun x ↦ localPotential V (ev (ι x)) p
      (∀ a, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U,
        ev (T x) q = fderiv ℝ (u x) (chartAt V p q) a) ∧
      (∀ a b, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U,
        ev (T x) q = fderiv ℝ (fderiv ℝ (u x)) (chartAt V p q) a b))
    (hest : ∀ (Ω : TwoField V M) (hΩ : IsPositiveForm J Ω),
      ∃ K : ℝ, 0 < K ∧ ∀ x y, ContMDiff I₀ 𝓘(ℝ) ∞ (ev (ι x)) →
      Canonical n hΩ (ev (ι x)) (ev y) →
        ‖x‖ ≤ K * (‖y‖ + ‖ev (ι x)‖))
    (hboot : ∀ f : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ f →
      ∀ (t : Icc (0:ℝ) 1) (φ : M → ℝ) (b : ℝ), ContMDiff I₀ 𝓘(ℝ) 2 φ →
        solution n hw hw φ (fun p ↦ (t:ℝ)*f p) b → ContMDiff I₀ 𝓘(ℝ) ∞ φ)
    (htrace : ∀ (A R : ℝ) (Ω : ℝ → ℝ), 0 ≤ A → 0 < R → MonotoneOn Ω (Icc 0 R) →
      (∀ t ∈ Icc 0 R, 0 ≤ Ω t) → DiniAt Ω R (1/2) →
      ∃ T : ℝ, ∀ (u G : M → ℝ) (b : ℝ) (τ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ G →
        (∀ x, |G x| ≤ A) → IsDataModulus G Ω R →
        ContMDiff I₀ 𝓘(ℝ) ∞ u → solution n hw hχ u G b →
        TraceDensity n hw hχ u τ → (⨆ x, τ x) ≤ T)
    :
    ∃ (s : Finset M) (r : M → ℝ), (∀ x, 0 < r x) ∧
    let p := fun x : s ↦ x.val
    let K := fun x : s ↦ closedBall (chartAt V x.val x.val) (r x.val / 2)
    let e := EuclideanSpace.basisFun d ℝ
    CoordinateCover p K ∧
    ∀ A H α : ℝ, 0 ≤ A → 0 ≤ H → 0 < α → α < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ F : M → ℝ, (∀ x, |F x| ≤ A) →
      (∀ x y, |F x - F y| ≤ H * dist x y ^ α) →
      ∃ u b, solution n hw hχ u F b ∧
        (∀ v c, solution n hw hχ v F c → v = u ∧ c = b) ∧
        (∀ v c, viscosity n hw hχ v F c → v = u ∧ c = b) ∧
        |b| + chartHolder p K e α u ≤ C ∧ ReferenceBounds J ωg χ C u ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential V u (p a)) x) ∧
        ∀ a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
          partialHolderQuotient α (localPotential V u (p a)) (e j) (e k) x y ≤ C :=
  holder_of_uniform_trace_two hd hn hJ hw hχ hg ev ι hev he hmul hi hu hinc hpart hest hboot htrace

end
