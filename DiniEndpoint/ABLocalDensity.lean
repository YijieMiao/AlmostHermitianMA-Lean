module

public import DiniEndpoint.ABLocalBound
public import MAKH.CTWPathBackground
public import MAKH.AlmostRatio

/-! From positivity in a single shrinking chart to normalized global
solutions with smooth logarithmic densities. -/

@[expose] public section

noncomputable section
open Bundle Module Filter Topology Set Metric
open scoped Manifold ContDiff

namespace MAKH.ABSharp
open MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.Strong MAKH.CTW

set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 140000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {o : M} {R : ℝ} {Q : ℕ → E → ℝ} {u F : M → ℝ} {b : ℝ}
local notation "I₀" => 𝓘(ℝ,E)

def chartForm (J : EndField E M) (ωg : TwoField E M) (o : M) (u : M → ℝ) (z : E) :=
  localForm (inFrame J o) (inFrameForm ωg o) (localPotential E u o) z

def BallPositive (J : EndField E M) (ωg : TwoField E M) (u : M → ℝ)
    (o : M) (R : ℝ) (Q : ℕ → E → ℝ) : Prop :=
  ∀ (i : ℕ) z, z ∈ closedBall (chartAt E o o) (radius R i) → ∀ (X : E), X ≠ 0 →
    0 < chartForm J ωg o (normalized u o R Q (i+1)) z X (inFrame J o z X)

theorem lift_local_positive (hJ : IsComplexField J) (hu : ContMDiff I₀ 𝓘(ℝ) 2 u)
    {z : E} (hz : z ∈ (chartAt E o).target)
    (ha : ∀ X, X ≠ 0 → 0 < chartForm J ωg o u z X (inFrame J o z X)) :
    let p := (chartAt E o).symm z
    ∀ X, X ≠ 0 → 0 < potentialForm u (inFrame J) (atCenter ωg) p X (inFrame J p (chartAt E p p) X) := by
  have hz' : z ∈ (extChartAt I₀ o).target := by simpa [mfld_simps] using hz
  let p := (extChartAt I₀ o).symm z
  have hp := mem_chart_source E p
  let T := fderiv ℝ (changeChart E o p) z
  have hi : Function.Injective T.toLinearMap := change_injective o p hz' hp
  have hs : Function.Surjective T := LinearMap.injective_iff_surjective.mp hi
  intro _ X hX
  obtain ⟨Y,rfl⟩ := hs X
  have h := ha Y (by intro hy; exact hX (hy ▸ map_zero T))
  unfold chartForm at h
  rw [change_potential o p hz' hp hu hJ,change_intertwines o p hz' hp] at h
  exact h

omit [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] in
theorem normalized_outside (hR : 0 < R) (hf : Fits E o R) (u : M → ℝ) (i : ℕ)
    (Q : ℕ → E → ℝ) (p : M)
    (hp : p ∉ (chartAt E o).symm '' closedBall (chartAt E o o) (radius R i)) :
    normalized u o R Q (i+1) =ᶠ[𝓝 p] fun q => normalized u o R Q i q +
      (normalized u o R Q (i+1) p - normalized u o R Q i p) := by
  have hsub := (closedBall_subset_closedBall (x:=chartAt E o o) (radius_mem hR i).2).trans hf
  have hc := ((isCompact_closedBall _ _).image_of_continuousOn
    ((chartAt E o).continuousOn_symm.mono hsub)).isClosed
  filter_upwards [hc.isOpen_compl.mem_nhds hp] with q hq
  have he := increment u o R Q i p q
  rw [correction_support hR Q i p hp,correction_support hR Q i q hq] at he
  simp only [centered,Pi.sub_apply] at he
  linarith only [he]

theorem normalized_positive (hJ : IsComplexField J) (hR : 0 < R) (hf : Fits E o R)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hs : solution n hw hχ u F b)
    (hq : ∀ i, ContDiff ℝ ∞ (Q i)) (ha : BallPositive J ωg u o R Q) (i : ℕ) (p : M) :
    ∀ X, X ≠ 0 → 0 < potentialForm (normalized u o R Q i) (inFrame J) (atCenter ωg)
      p X (inFrame J p (chartAt E p p) X) := by
  induction i with
  | zero =>
    have he : normalized u o R Q 0 = u := by
      funext q
      simp [normalized,show raw u o R Q 0 = u by funext y; simp [raw],hs.2.1]
    rw [he]
    exact hs.2.2.1 p
  | succ i ih =>
    by_cases hp : p ∈ (chartAt E o).symm '' closedBall (chartAt E o o) (radius R i)
    · obtain ⟨z,hz,rfl⟩ := hp
      exact lift_local_positive hJ ((normalized_smooth hR hf hu hq _).of_le (by simp))
        (hf (closedBall_subset_closedBall (radius_mem hR i).2 hz)) (ha i z hz)
    · rw [potential_germ J ωg (normalized_outside hR hf u i Q p hp)]
      exact ih

theorem realize_density (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (b : ℝ)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hz : sSup (range u) = 0)
    (ha : ∀ p X, X ≠ 0 → 0 < potentialForm u (inFrame J) (atCenter ωg)
      p X (inFrame J p (chartAt E p p) X)) :
    ∃ F, solution n hw hχ u F b ∧ ContMDiff I₀ 𝓘(ℝ) ∞ F := by
  have hex (p : M) := volume_ratio _ (frame_square hJ p (mem_extChartAt_target p)) hd _ _
    (potentialForm_skew u _ _ p (center_skew hw p))
    (potentialForm_type u _ _ p (frame_square hJ p (mem_extChartAt_target p)) (center_type hw p))
    (ha p) (center_skew hχ p) (center_type hχ p) (center_positive hχ p)
  choose G hG using fun p => (hex p).exists
  have hs : solution n hw hχ u (fun p => G p - b) b := by
    refine ⟨hu.of_le (by simp),hz,ha,fun p => ?_⟩
    rw [sub_add_cancel]
    exact hG p
  have hm := solution_background hJ hw hχ hu hs
  refine ⟨_,hs,(background_ratio_smooth (G:=G) hd hJ hm hχ ?_).sub contMDiff_const⟩
  intro p
  convert hG p using 3
  exact liftForms_center _ p

variable [CompactSpace M]

theorem normalized_data (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hR : 0 < R) (hf : Fits E o R) (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u)
    (hs : solution n hw hχ u F b) (hq : ∀ i, ContDiff ℝ ∞ (Q i))
    (ha : BallPositive J ωg u o R Q) :
    ∃ A : ℕ → M → ℝ, A 0 = F ∧
      (∀ i, solution n hw hχ (normalized u o R Q i) (A i) b) ∧
      (∀ i, ContMDiff I₀ 𝓘(ℝ) ∞ (A i)) ∧ Localized (normalized u o R Q) A o ∧
      ∀ i p, p ∉ (chartAt E o).symm '' closedBall (chartAt E o o) (radius R i) →
        A (i+1) p = A i p := by
  choose A hA hC using fun i => realize_density hd hJ hw hχ b
    (normalized_smooth hR hf hu hq i) (normalized_max hR hf hu hq i).csSup_eq
    (normalized_positive hJ hR hf hu hs hq ha i)
  refine ⟨A,?_,hA,hC,normalized_localized hd hJ hR hA,?_⟩
  · funext p
    apply datum_germ hd hJ (hA 0) hs (a:=0)
    filter_upwards with q
    simp [normalized,show raw u o R Q 0 = u by funext y; simp [raw],hs.2.1]
  · exact fun i p hp => datum_germ hd hJ (hA (i+1)) (hA i) (normalized_outside hR hf u i Q p hp)

end MAKH.ABSharp
