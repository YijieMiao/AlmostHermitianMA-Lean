module

public import MAKH.FlatAtlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff
namespace MAKH.Flat

variable {n : ℕ}

/-- In the overlap of two charts the coordinate change is locally a
translation. This is why ordinary second derivatives represent the flat
covariant Hessian and have no coordinate change error. -/
theorem transition_translation (p q : Torus n) {x : Cover n}
    (h : p + project x ∈ ball q (1/4)) :
    let a := sectionVec (p + project x - q)
    (fun y : Cover n => sectionVec (p + project y - q)) =ᶠ[𝓝 x] fun y => a + (y - x) := by
  intro a
  have ha : ‖a‖ < 1/4 := by simpa [a,section_norm,mem_ball,dist_eq_norm] using h
  filter_upwards [ball_mem_nhds x (show (0:ℝ) < 1/4 by norm_num)] with y hy
  rw [mem_ball,dist_eq_norm] at hy
  have hl : ‖a + (y - x)‖ < 1/2 := (norm_add_le a _).trans_lt (by linarith)
  have he : p + project y - q = project (a + (y - x)) := by
    rw [project_add, project_sub]
    unfold a
    rw [project_section]
    abel
  rw [he, section_project hl]

scoped instance torusSpace : ChartedSpace (Cover n) (Torus n) := flatAtlas n

scoped instance torusManifold : IsManifold 𝓘(ℝ, Cover n) ∞ (Torus n) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨p,rfl⟩ := (show e ∈ range flatChart from he)
  obtain ⟨q,rfl⟩ := (show e' ∈ range flatChart from he')
  intro x hx
  have hh : p + project x ∈ ball q (1/4) := hx.1.2
  have hd : ContDiffAt ℝ ∞ (fun y => sectionVec (p + project x - q) + (y - x)) x :=
    contDiffAt_const.add (contDiffAt_id.sub contDiffAt_const)
  exact (hd.congr_of_eventuallyEq (transition_translation p q hh)).contDiffWithinAt

theorem section_zero : sectionVec (0 : Torus n) = 0 := by
  rw [← norm_eq_zero, section_norm, norm_zero]

/-- Equivalence of the intrinsic smoothness assertion with smoothness of
the periodic representative on the universal covering. -/
theorem smooth_cover (u : Torus n → ℝ) :
    ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ u ↔ ContDiff ℝ ∞ (u ∘ project) := by
  rw [← smooth_iff_lift]
  change (∀ p, ContMDiffAt 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ u p) ↔ _
  refine forall_congr' fun p => ?_
  rw [contMDiffAt_iff_source]
  have hu : range 𝓘(ℝ, Cover n) = univ := by simp
  rw [hu,contMDiffWithinAt_univ,contMDiffAt_iff_contDiffAt]
  change ContDiffAt ℝ ∞ (inChart u p) (sectionVec (p - p)) ↔ _
  rw [sub_self,section_zero]

/-- Length in the background g(X,Y) = ω_g(X,JY). -/
def flatLength (X : Cover n) := √(background X (complexJ n X))

def flatDist (p q : Torus n) := √(∑ i : Fin n, 2 *
  (dist (p i).1 (q i).1 ^ 2 + dist (p i).2 (q i).2 ^ 2))

theorem length_formula (X : Cover n) :
    flatLength X = √(∑ i, 2 * ((X i).1 ^ 2 + (X i).2 ^ 2)) := by
  unfold flatLength background torusPair
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [complexJ_apply]
  ring

theorem dist_factor_le (p q : Torus n) (i : Fin n) : dist (p i) (q i) ≤ flatDist p q := by
  let f := fun j : Fin n => 2 * (dist (p j).1 (q j).1 ^ 2 + dist (p j).2 (q j).2 ^ 2)
  have hi : f i ≤ ∑ j, f j :=
    Finset.single_le_sum (f := f) (fun j _ => by unfold f; positivity) (Finset.mem_univ i)
  rw [Prod.dist_eq]
  apply max_le
  · apply Real.le_sqrt_of_sq_le
    exact le_trans (by unfold f; nlinarith [sq_nonneg (dist (p i).2 (q i).2)]) hi
  · apply Real.le_sqrt_of_sq_le
    exact le_trans (by unfold f; nlinarith [sq_nonneg (dist (p i).1 (q i).1)]) hi

private theorem length_at_rep (p q : Torus n) :
    flatLength (sectionVec (p - q)) = flatDist p q := by
  rw [length_formula,flatDist]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let x := rep2 ((p - q) i)
  have hx : ‖x.1‖ ≤ 1/2 ∧ ‖x.2‖ ≤ 1/2 :=
    max_le_iff.mp (norm_rep2_le ((p-q) i))
  have he : wrap x = (p-q) i := wrap_rep2 _
  have hs (t : ℝ) (ht : ‖t‖ ≤ 1/2) : t ^ 2 = ‖(t : Circle)‖ ^ 2 := by
    rw [(AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (by simpa using ht),sq_abs]
  change 2 * (x.1 ^ 2 + x.2 ^ 2) = _
  rw [hs _ hx.1, hs _ hx.2,dist_eq_norm,dist_eq_norm]
  change 2 * (‖(wrap x).1‖ ^ 2 + ‖(wrap x).2‖ ^ 2) = _
  rw [he]
  rfl

/-- The distance equals the minimum length of a displacement between lifts.
This includes all pairs crossing a period of the fundamental domain. -/
theorem flatDist_isLeast (p q : Torus n) :
    IsLeast (flatLength '' {X : Cover n | project X = p - q}) (flatDist p q) := by
  refine ⟨⟨sectionVec (p-q), project_section _, length_at_rep p q⟩, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  rw [flatDist,length_formula]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  have he : wrap (X i) = p i - q i := congrFun (show project X = p - q from hX) i
  have hs (t : ℝ) : ‖(t : Circle)‖ ^ 2 ≤ t ^ 2 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (projected_abs t) 2
  rw [dist_eq_norm,dist_eq_norm]
  change 2 * (‖(p i-q i).1‖ ^ 2 + ‖(p i-q i).2‖ ^ 2) ≤ _
  rw [← he]
  exact mul_le_mul_of_nonneg_left (add_le_add (hs _) (hs _)) (by norm_num)

end MAKH.Flat
