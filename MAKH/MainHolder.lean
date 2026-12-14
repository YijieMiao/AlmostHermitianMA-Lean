module

public import MAKH.TraceWindowHolder
public import MAKH.MainDini
public import MAKH.Holder

@[expose] public section
noncomputable section
open MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint Bundle Set Filter Topology Metric
open scoped NNReal Manifold ContDiff
namespace MAKH.PaperOne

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


/-- Theorem 1.1 with the prescribed exponent, simultaneous form
comparison, and identification of continuous viscosity solutions.
The atlas is fixed before the data bounds and the exponent. -/
theorem holder (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y) :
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
  have hex := CTW.smooth_exists hd hn hJ hw hχ hg
  obtain ⟨s,r,hr,hK,h⟩ := Frozen.holder_of_smooth_trace hd hn hJ hw hχ hg hex
  refine ⟨s,r,hr,hK,fun A H α hA hH hα hα' ↦ h A H α hA hH hα hα' ?_⟩
  intro B hB
  let Ω := fun t : ℝ ↦ B * t ^ α
  have hm : MonotoneOn Ω (Icc 0 1) :=
    fun _ hx _ _ hxy ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hxy hα.le) hB
  have hp (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ Ω x := mul_nonneg hB (Real.rpow_nonneg hx.1 _)
  have hdini : DiniAt Ω 1 (1/2) :=
    (power_dini hB zero_lt_one hα (show 0 < (1:ℝ)/2 by norm_num)).1
  obtain ⟨T,hT⟩ := Profile.uniform_trace hd hn hJ hw hχ hg A 1 Ω hA zero_lt_one hm hp hdini
  exact ⟨T,fun u G b τ hG hA' hH' ↦ hT u G b τ hG hA' (Frozen.holder_inputs hB hα G hH').1⟩

end MAKH.PaperOne
