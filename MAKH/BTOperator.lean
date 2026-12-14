module

public import MAKH.BTMonotone

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

/-- Bounded potentials admitting decreasing smooth regularization.
No equation, measure, or comparison principle is part of the domain. -/
abbrev BoundedPSH (J : E →L[ℝ] E) (z : E) (R : ℝ) : Type _ :=
  {u : E → ℝ // DecreasingPSH J z R u ∧ ∃ B : ℝ, ∀ x ∈ closedBall z R, |u x| ≤ B}

omit [MeasurableSpace E] [BorelSpace E] in
theorem SmoothPSH.bounded (h : SmoothPSH J u (closedBall z R)) :
    DecreasingPSH J z R u ∧ ∃ B : ℝ, ∀ x ∈ closedBall z R, |u x| ≤ B := by
  have hc : ContinuousOn u (closedBall z R) :=
    fun x hx => (h x hx).1.continuousAt.continuousWithinAt
  refine ⟨⟨fun _ => u,fun _ => h,fun _ _ _ _ _ => le_rfl,fun _ _ => tendsto_const_nhds⟩,?_⟩
  simpa only [Real.norm_eq_abs] using (isCompact_closedBall z R).exists_bound_of_continuousOn hc

/-- Classical normalization for every smooth potential, including
degenerate Hessians and arbitrary choices of frame. -/
theorem Represents.smooth {μ : Measure (ball z R)} (h : Represents J v z R u μ)
    (hJ : ∀ X, J (J X) = -X) (hu : SmoothPSH J u (closedBall z R)) :
    μ = weightedVolume z R (density J v u) := by
  have hc := (hu.continuousOn v).mono (ball_subset_closedBall (x := z) (ε := R))
  refine equal_on_tests h.1 (weightedVolume_regular hc) fun g hg hs => ?_
  rw [integral_weightedVolume hc (fun x hx => hu.nonneg hJ v x (ball_subset_closedBall hx)) hs]
  have ht : DecreasesTo J z R u (fun _ => u) :=
    ⟨fun _ => hu,fun _ _ _ _ _ => le_rfl,fun _ _ => tendsto_const_nhds⟩
  exact tendsto_nhds_unique (h.2 _ ht g hg hs) tendsto_const_nhds

/-- The characterizing properties of the normalized top-degree product
on the bounded domain. -/
def IsMonotoneExtension (J : E →L[ℝ] E) (v : Fin n → E) (z : E) (R : ℝ)
    (A : BoundedPSH J z R → Measure (ball z R)) : Prop :=
  (∀ u, (A u).Regular) ∧
  (∀ u : BoundedPSH J z R, SmoothPSH J u.val (closedBall z R) → A u = weightedVolume z R (density J v u.val)) ∧
  ∀ (u : BoundedPSH J z R) (a : ℕ → BoundedPSH J z R),
    (∀ x ∈ closedBall z R, Antitone (fun j => (a j).val x)) →
    (∀ x ∈ closedBall z R, Tendsto (fun j => (a j).val x) atTop (𝓝 (u.val x))) →
    ∀ g : E → ℝ, Continuous g → tsupport g ⊆ ball z R →
      Tendsto (fun j => ∫ x : ball z R, g x ∂A (a j)) atTop (𝓝 (∫ x : ball z R, g x ∂A u))

/-- The weak-limit construction is equivalent to smooth normalization
and monotone continuity on the whole bounded domain. -/
theorem monotone_extension_iff (hJ : ∀ X, J (J X) = -X)
    {A : BoundedPSH J z R → Measure (ball z R)} :
    IsMonotoneExtension J v z R A ↔ ∀ u : BoundedPSH J z R, Represents J v z R u.val (A u) := by
  constructor
  · rintro ⟨hr,hs,ht⟩ u
    refine ⟨hr u,fun w hw g hg hgs => ?_⟩
    let b : ℕ → BoundedPSH J z R := fun j => ⟨w j,(hw.1 j).bounded⟩
    apply (ht u b hw.2.1 hw.2.2 g hg hgs).congr'
    refine Eventually.of_forall fun j => ?_
    dsimp only
    rw [hs (b j) (hw.1 j)]
    exact integral_weightedVolume ((hw.1 j).continuousOn v |>.mono ball_subset_closedBall)
      (fun x hx => (hw.1 j).nonneg hJ v x (ball_subset_closedBall hx)) hgs
  · intro h
    refine ⟨fun u => (h u).1,fun u hu => (h u).smooth hJ hu,?_⟩
    intro u a ha ht g hg hs
    exact (h u).monotone_convergence u.property.1 (fun j => (a j).property.1)
      (fun j => h (a j)) ha ht hg hs

/-- Existence and uniqueness of the operator under the characterizing
properties, without postulating any monotone convergence theorem. -/
theorem exists_unique_extension (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (z : E) (hR : 0 < R) :
    ∃! A : BoundedPSH J z R → Measure (ball z R), IsMonotoneExtension J v z R A := by
  have he (u : BoundedPSH J z R) := exists_unique_measure hJ v hR u.property.1 u.property.2
  choose A hA using fun u => (he u).exists
  refine ⟨A,(monotone_extension_iff hJ).mpr hA,fun B hB => funext fun u => ?_⟩
  exact (he u).unique ((monotone_extension_iff hJ).mp hB u) (hA u)

end MAKH.BT
