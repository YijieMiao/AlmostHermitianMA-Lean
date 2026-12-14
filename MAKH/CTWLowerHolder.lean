module

public import MAKH.TraceWindowHolder
public import MAKH.CTWLowerSmooth

@[expose] public section
noncomputable section
open MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint Bundle Set Filter Topology Metric
open scoped NNReal Manifold ContDiff
namespace MAKH.CTW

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

/-- The same fixed-background estimate supplies the path and the
Hölder data. The finite atlas precedes the exponent, with no loss of α. -/
theorem holder_of_uniform_trace_two (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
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
          partialHolderQuotient α (localPotential V u (p a)) (e j) (e k) x y ≤ C := by
  have hex := smooth_of_uniform_trace_two hd hn hJ hw hχ hg ev ι hev he hmul hi hu hinc hpart hest
    hboot htrace
  obtain ⟨s,r,hr,hK,h⟩ := Frozen.holder_of_smooth_trace hd hn hJ hw hχ hg hex
  refine ⟨s,r,hr,hK,fun A H α hA hH hα hα' ↦ h A H α hA hH hα hα' ?_⟩
  intro B hB
  let Ω := fun t : ℝ ↦ B * t ^ α
  have hm : MonotoneOn Ω (Icc 0 1) :=
    fun _ hx _ _ hxy ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hxy hα.le) hB
  have hp (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ Ω x := mul_nonneg hB (Real.rpow_nonneg hx.1 _)
  have hdini : DiniAt Ω 1 (1/2) :=
    (power_dini hB zero_lt_one hα (show 0 < (1:ℝ)/2 by norm_num)).1
  obtain ⟨T,hT⟩ := htrace A 1 Ω hA zero_lt_one hm hp hdini
  exact ⟨T,fun u G b τ hG hA' hH' ↦ hT u G b τ hG hA' (Frozen.holder_inputs hB hα G hH').1⟩

end MAKH.CTW
