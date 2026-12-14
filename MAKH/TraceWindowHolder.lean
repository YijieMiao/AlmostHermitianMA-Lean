module

public import MAKH.TraceWindowHolderData

@[expose] public section
noncomputable section
open MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint Bundle Set Filter Topology Metric
open scoped NNReal Manifold ContDiff
namespace MAKH.Frozen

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

/-- MA Theorem 1.1 on the standard positive-dimensional Euclidean model,
conditional on smooth solvability and a trace bound for smooth solutions.
The finite atlas is fixed even before the Hölder exponent is specified. -/
theorem holder_of_smooth_trace (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hex : ∀ G : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ G →
      ∃ u b, ContMDiff I₀ 𝓘(ℝ) ∞ u ∧ solution n hw hχ u G b) :
    ∃ (s : Finset M) (r : M → ℝ), (∀ x, 0 < r x) ∧
    let p := fun x : s ↦ x.val
    let K := fun x : s ↦ closedBall (chartAt V x.val x.val) (r x.val / 2)
    let e := EuclideanSpace.basisFun d ℝ
    CoordinateCover p K ∧
    ∀ A H α : ℝ, 0 ≤ A → 0 ≤ H → 0 < α → α < 1 →
    (∀ B : ℝ, 0 ≤ B → ∃ T : ℝ, ∀ (u G : M → ℝ) (b : ℝ) (τ : M → ℝ),
      ContMDiff I₀ 𝓘(ℝ) ∞ G → (∀ x, |G x| ≤ A) →
      (∀ x y, |G x - G y| ≤ B * dist x y ^ α) →
      ContMDiff I₀ 𝓘(ℝ) ∞ u → solution n hw hχ u G b →
      TraceDensity n hw hχ u τ → (⨆ x, τ x) ≤ T) →
    ∃ C : ℝ, 0 < C ∧ ∀ F : M → ℝ, (∀ x, |F x| ≤ A) →
      (∀ x y, |F x - F y| ≤ H * dist x y ^ α) →
      ∃ u b, solution n hw hχ u F b ∧
        (∀ v c, solution n hw hχ v F c → v = u ∧ c = b) ∧
        (∀ v c, viscosity n hw hχ v F c → v = u ∧ c = b) ∧
        |b| + chartHolder p K e α u ≤ C ∧ ReferenceBounds J ωg χ C u ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential V u (p a)) x) ∧
        ∀ a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
          partialHolderQuotient α (localPotential V u (p a)) (e j) (e k) x y ≤ C := by
  classical
  have : IsContinuousRiemannianBundle V (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=V)
      («V»:=fun x : M ↦ TangentSpace I₀ x)
  obtain ⟨s,r,hr,hsub,hK,hs⟩ := Sharp.exact_intrinsic_atlas hd hJ hw hχ
  refine ⟨s,r,hr,?_⟩
  intro p K e
  refine ⟨hK,?_⟩
  intro A H α hA hH hα hα' ht
  refine holder_completion hd hJ hw hχ hK e hA hH hα hα' hex ?_
  intro B hB
  obtain ⟨T,htr⟩ := ht B hB
  let U := fun x : s ↦ closedBall (chartAt V x.val x.val) (r x.val)
  have hU : CoordinateCover p U := by
    refine ⟨fun _ => isCompact_closedBall _ _,fun _ => convex_closedBall _ _,
      fun a => hsub a.val,?_⟩
    intro x
    obtain ⟨a,ha,hx⟩ := hK.2.2.2 x
    exact ⟨a,ha,interior_mono (closedBall_subset_closedBall
      (half_le_self (hr a.val).le)) hx⟩
  have hi : DiniAt (fun t => B * t ^ α) 1 1 := (power_dini hB one_pos hα one_pos).1
  obtain ⟨κ,L,r₀,μ,hκ,_,hL,hr₀,hμ,_,hl,he⟩ :=
    estimates_of_trace hd hn hJ hw hχ hg hU 1 A T _ hi
  let β : ℝ≥0 := ⟨α,hα.le⟩
  let D : ℝ≥0 := ⟨L,hL.le⟩
  have hb : 0 < β := hα
  have hb' : β < 1 := hα'
  obtain ⟨t,ht,ht'⟩ := hs β hb hb' A ⟨B,hB⟩ D D
  obtain ⟨ρ,hρ,hρr,hmod⟩ := radius_of_modulus hr₀ ht hμ hl
  obtain ⟨C,hC,hbound⟩ := ht' ρ hρ
  refine ⟨κ,C,hκ,hC.le,?_⟩
  intro u G b hG hA' hB' hu hsol
  obtain ⟨τ,hτ⟩ := (trace_exists hd hJ hw hχ u).exists
  obtain ⟨hΩ,hβ⟩ := holder_inputs hB hα G hB'
  obtain ⟨hwnd,hjet,hm⟩ := he u G b τ hsol hu hA' hΩ hτ
    (htr u G b τ hG hA' hB' hu hsol hτ)
  obtain ⟨_,hj,hq⟩ := hbound u G b hsol (hu.of_le (by simp)) hA' hβ
    (fun a x hx => (hjet a x hx).2.1) (fun a x hx => (hjet a x hx).2.2)
    (fun a x hx y hy hxy => by
      rw [dist_eq_norm] at hxy
      exact (hm a x hx y hy (hxy.trans_lt hρr)).trans_lt (hmod _ hxy))
  exact ⟨hwnd,fun a x hx => hj a x (interior_subset hx),
    fun a j k x hx y hy => hq a j k x (interior_subset hx) y (interior_subset hy)⟩

end MAKH.Frozen
