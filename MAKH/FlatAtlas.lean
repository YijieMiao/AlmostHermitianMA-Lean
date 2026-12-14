module

public import MAKH.FlatCalculus
public import MAKH.CircleCoords
public import Mathlib.Geometry.Manifold.ChartedSpace

@[expose] public section

/-! A finite product of actual real quotients ℝ/ℤ. The ambient Lean
product norm supplies the topology. The distance of the specified flat
metric is computed separately as a minimum over the covering. -/

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff
namespace MAKH.Flat

abbrev Torus (n : ℕ) := Fin n → Two
variable {n : ℕ}

def project (v : Cover n) : Torus n := fun i => wrap (v i)
def sectionVec (p : Torus n) : Cover n := fun i => rep2 (p i)

@[simp] theorem project_zero : project (0 : Cover n) = 0 := by
  funext i
  simp [project,wrap]

theorem project_add (v w : Cover n) : project (v+w) = project v + project w :=
  funext fun _ => wrap_add _ _
theorem project_sub (v w : Cover n) : project (v-w) = project v - project w :=
  funext fun _ => wrap_sub _ _

@[simp] theorem project_section (p : Torus n) : project (sectionVec p) = p :=
  funext fun i => wrap_rep2 (p i)

theorem torus_compact_connected (n : ℕ) : CompactSpace (Torus n) ∧ ConnectedSpace (Torus n) :=
  ⟨inferInstance, inferInstance⟩

theorem section_norm (p : Torus n) : ‖sectionVec p‖ = ‖p‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [sectionVec, norm_rep2]
    exact norm_le_pi_norm p i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    exact (norm_rep2 _).symm.le.trans (norm_le_pi_norm (sectionVec p) i)

theorem projected_abs (x : ℝ) : ‖(x : Circle)‖ ≤ |x| := by
  rw [← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

theorem project_contracts (v : Cover n) : ‖project v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  apply le_trans _ (norm_le_pi_norm v i)
  simp only [project, wrap, Prod.norm_def, Real.norm_eq_abs]
  exact max_le_max (projected_abs _) (projected_abs _)

theorem project_local_norm (v : Cover n) (h : ‖v‖ ≤ 1/2) : ‖project v‖ = ‖v‖ := by
  refine le_antisymm (project_contracts v) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_)
  intro i
  apply le_trans _ (norm_le_pi_norm (project v) i)
  have hi := (norm_le_pi_norm v i).trans h
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hi
  simp only [project,wrap,Prod.norm_def,Real.norm_eq_abs]
  have h₁ := (AddCircle.norm_coe_eq_abs_iff 1 (x := (v i).1) one_ne_zero).mpr
    (by simpa using (max_le_iff.mp hi).1)
  have h₂ := (AddCircle.norm_coe_eq_abs_iff 1 (x := (v i).2) one_ne_zero).mpr
    (by simpa using (max_le_iff.mp hi).2)
  rw [h₁,h₂]

theorem project_lipschitz : LipschitzWith 1 (project (n := n)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← project_sub]
  simpa using project_contracts (x-y)

theorem section_project {x : Cover n} (hx : ‖x‖ < 1/2) :
    sectionVec (project x) = x := by
  funext i
  apply wrap_injective_of_dist_lt_one (wrap_rep2 (wrap (x i)))
  have h := (norm_le_pi_norm x i).trans_lt hx
  have hn := norm_rep2_le (wrap (x i))
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans_lt (by linarith only [h,hn])

theorem section_dist {p q r : Torus n} (hq : q ∈ ball p (1/4)) (hr : r ∈ ball p (1/4)) :
    dist (sectionVec (q-p)) (sectionVec (r-p)) = dist q r := by
  rw [mem_ball,dist_eq_norm] at hq hr
  have h : ‖sectionVec (q-p) - sectionVec (r-p)‖ ≤ 1/2 := by
    apply le_trans (norm_sub_le _ _)
    rw [section_norm, section_norm]
    linarith
  rw [dist_eq_norm, ← project_local_norm _ h, project_sub, project_section,
    project_section, sub_sub_sub_cancel_right, dist_eq_norm]

def flatChart (p : Torus n) : OpenPartialHomeomorph (Torus n) (Cover n) where
  toFun q := sectionVec (q-p)
  invFun v := p + project v
  source := ball p (1/4)
  target := ball 0 (1/4)
  map_source' := by
    intro q hq
    simpa [mem_ball,section_norm,dist_eq_norm] using hq
  map_target' := by
    intro v hv
    rw [mem_ball, dist_zero_right] at hv
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (project_contracts _).trans_lt hv
  left_inv' := by
    intro q _
    rw [project_section, add_sub_cancel]
  right_inv' := by
    intro v hv
    rw [add_sub_cancel_left, section_project]
    rw [mem_ball,dist_zero_right] at hv
    linarith
  open_source := isOpen_ball
  open_target := isOpen_ball
  continuousOn_toFun := by
    intro x hx
    apply Metric.continuousWithinAt_iff.mpr
    intro ε he
    exact ⟨ε, he, fun y hy hd => (section_dist hy hx).trans_lt hd⟩
  continuousOn_invFun := (continuous_const.add project_lipschitz.continuous).continuousOn

@[instance_reducible] def flatAtlas (n : ℕ) : ChartedSpace (Cover n) (Torus n) where
  atlas := range flatChart
  chartAt := flatChart
  mem_chart_source x := mem_ball_self (by norm_num)
  chart_mem_atlas x := mem_range_self x

/-- Local lifts on translates of the origin are the inverse chart
representatives. No choice of a globally continuous section is required. -/
def inChart (u : Torus n → ℝ) (p : Torus n) (v : Cover n) := u (p + project v)

theorem chart_inverse (u : Torus n → ℝ) (p : Torus n) :
    inChart u p = u ∘ (flatChart p).symm := rfl

theorem inChart_project (u : Torus n → ℝ) (x : Cover n) :
    inChart u (project x) = fun v => (u ∘ project) (x + v) := by
  funext v
  simp [inChart, project_add]

theorem smooth_iff_lift (u : Torus n → ℝ) :
    (∀ p, ContDiffAt ℝ ∞ (inChart u p) 0) ↔ ContDiff ℝ ∞ (u ∘ project) := by
  constructor
  · intro h
    rw [contDiff_iff_contDiffAt]
    intro x
    have he : u ∘ project = inChart u (project x) ∘ (fun v => v-x) := by
      funext v
      simp [inChart_project]
    rw [he]
    exact ContDiffAt.comp _ (by simpa using h (project x)) (contDiffAt_id.sub contDiffAt_const)
  · intro h p
    rw [← project_section p, inChart_project]
    exact (h.comp (contDiff_const.add contDiff_id)).contDiffAt

end MAKH.Flat
