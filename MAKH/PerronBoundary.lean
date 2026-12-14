module

public import MAKH.PerronCompare

@[expose] public section

noncomputable section

namespace MAKH.Perron

open MAKH.Frozen Metric Filter Set Topology Matrix
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Matrix d d ℝ → ℝ} {u v q : V → ℝ} {x : V} {l : ℝ}

variable [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {e : OrthonormalBasis d ℝ V} {g : V → ℝ}

omit [FiniteDimensional ℝ V] [DecidableEq d] [Nonempty d] in
theorem affine_subsolution (e : d → V) (hl : 0 < l)
    (hell : ∀ P N : Matrix d d ℝ, N.PosSemidef → l * N.trace ≤ G (P + N) - G P)
    (hz : G 0 = 0) (c : ℝ) (L : V →L[ℝ] ℝ) :
    IsSubsolution e G (fun y ↦ c + L y) := by
  intro z _ q hq hmax
  apply classical_upper e hl hell (contDiffAt_const.add L.contDiff.contDiffAt) _ hq hmax
  rw [hessian_affine,hz]

/-- Continuous boundary data on the sphere are bounded, regardless of
the chosen extension away from the sphere. -/
theorem boundary_bound (hg : ContinuousOn g (sphere 0 1)) :
    ∃ A : ℝ, 0 < A ∧ ∀ y, ‖y‖ = 1 → |g y| ≤ A := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0:V) 1).bddAbove_image hg.abs
  exact ⟨max 1 C, one_pos.trans_le (le_max_left _ _), fun y hy ↦
    (hC ⟨y, by simpa using hy, rfl⟩).trans (le_max_right _ _)⟩

variable (hl : 0 < l)
    (hell : ∀ P N : Matrix d d ℝ, N.PosSemidef → l * N.trace ≤ G (P + N) - G P)
    (hz : G 0 = 0) (hg : ContinuousOn g (sphere 0 1))

include hl hell hz hg

omit [DecidableEq d] [Nonempty d] in
theorem candidates_nonempty (e : OrthonormalBasis d ℝ V) (x : V) :
    {a : ℝ | ∃ f, Candidate e G g f ∧ f x = a}.Nonempty := by
  obtain ⟨A, _, hb⟩ := boundary_bound hg
  have hs := affine_subsolution e hl hell hz (-A) 0
  simp only [zero_apply,add_zero] at hs
  exact ⟨-A, fun _ ↦ -A, ⟨continuousOn_const, fun y hy ↦ (abs_le.mp (hb y hy)).1, hs⟩, rfl⟩

theorem le_envelope (hu : Candidate e G g u) (hx : x ∈ closedBall (0:V) 1) :
    u x ≤ envelope e G g x := by
  obtain ⟨A, _, hb⟩ := boundary_bound hg
  refine le_csSup (s := {a : ℝ | ∃ f, Candidate e G g f ∧ f x = a})
    ⟨A, ?_⟩ ⟨u,hu,rfl⟩
  rintro _ ⟨f,hf,rfl⟩
  exact maximum e hl hell hz hf.1 hf.2.2
    (fun y hy ↦ (hf.2.1 y hy).trans (abs_le.mp (hb y hy)).2) x hx

omit [DecidableEq d] [Nonempty d] in
theorem envelope_le {a : ℝ} (h : ∀ f, Candidate e G g f → f x ≤ a) :
    envelope e G g x ≤ a := by
  refine csSup_le (candidates_nonempty hl hell hz hg e x) ?_
  rintro _ ⟨f,hf,rfl⟩
  exact h f hf

omit [DecidableEq d] [Nonempty d] in
theorem candidate_near (e : OrthonormalBasis d ℝ V) (x : V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f, Candidate e G g f ∧ envelope e G g x - δ < f x := by
  obtain ⟨a,⟨f,hf,rfl⟩,ha⟩ := exists_lt_of_lt_csSup (candidates_nonempty hl hell hz hg e x)
    (show envelope e G g x - δ < envelope e G g x from sub_lt_self _ hδ)
  exact ⟨f,hf,ha⟩

omit hl hell hz hg

/-- A single slope works at every boundary point for a prescribed error.
The sphere identity turns a quadratic distance into an affine function. -/
theorem sphere_slopes (hg : ContinuousOn g (sphere 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ p, ‖p‖ = 1 → ∀ y, ‖y‖ = 1 →
      |g p - g y| ≤ ε + C * (1 - ⟪p,y⟫) := by
  obtain ⟨A,hA,hb⟩ := boundary_bound hg
  obtain ⟨r,hr,hm⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_sphere (0:V) 1).uniformContinuousOn_of_continuous hg) ε hε
  let C := 4*A/r^2
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro p hp y hy
  have he : ‖p-y‖^2 = 2 * (1-⟪p,y⟫) := by
    rw [norm_sub_sq_real, hp, hy]
    ring
  rcases lt_or_ge (dist p y) r with h | h
  · have hh := hm p (by simpa using hp) y (by simpa using hy) h
    rw [Real.dist_eq] at hh
    exact hh.le.trans (le_add_of_nonneg_right
      (mul_nonneg hC.le (by linarith only [he, sq_nonneg ‖p-y‖])))
  · rw [dist_eq_norm] at h
    have hCr : C*r^2 = 4*A := div_mul_cancel₀ _ (by positivity)
    have hCr' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h 2) hC.le
    rw [he, hCr] at hCr'
    exact (abs_sub _ _).trans (by linarith only [hCr',hb p hp,hb y hy,hε])

include hl hell hz hg

/-- Two affine barriers, valid simultaneously at every interior point.
The lower one is a candidate and the upper one bounds every candidate. -/
theorem boundary_control (e : OrthonormalBasis d ℝ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ p, ‖p‖ = 1 → ∀ x ∈ closedBall (0:V) 1,
      |envelope e G g x - g p| ≤ ε + C * ‖x-p‖ := by
  obtain ⟨C,hC,h⟩ := sphere_slopes hg hε
  refine ⟨C,hC,?_⟩
  intro p hp x hx
  let L : V →L[ℝ] ℝ := C • (innerSL ℝ p)
  let lo := fun y ↦ g p - ε - C + L y
  let hi := fun y ↦ g p + ε + C + (-L) y
  have he (y) : L y = C * ⟪p,y⟫ := rfl
  have hlo : Candidate e G g lo := by
    refine ⟨(continuous_const.add L.continuous).continuousOn, ?_,
      affine_subsolution e hl hell hz _ L⟩
    intro y hy
    unfold lo
    rw [he]
    linarith only [(le_abs_self _).trans (h p hp y hy)]
  have hhi (y) (hy : ‖y‖ = 1) : g y ≤ hi y := by
    unfold hi
    rw [neg_apply, he]
    linarith only [(neg_le_abs _).trans (h p hp y hy)]
  have hm : envelope e G g x ≤ hi x := by
    apply envelope_le hl hell hz hg
    intro f hf
    refine compare_classical (v := hi) e hl hell hf.1 hf.2.2
      (continuous_const.add (-L).continuous).continuousOn
      (fun _ _ ↦ contDiffAt_const.add (-L).contDiff.contDiffAt) ?_
      (fun y hy ↦ (hf.2.1 y hy).trans (hhi y hy)) x hx
    intro z _
    unfold hi
    rw [hessian_affine, hz]
  have hl' := le_envelope hl hell hz hg hlo hx
  have hs : 1-⟪p,x⟫ ≤ ‖x-p‖ := by
    have h' := (le_abs_self _).trans (abs_real_inner_le_norm p (p-x))
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hp, one_pow, one_mul, norm_sub_rev] at h'
    exact h'
  unfold hi at hm
  unfold lo at hl'
  rw [neg_apply, he] at hm
  rw [he] at hl'
  exact abs_le.mpr (by constructor <;>
    linarith only [hm,hl',mul_le_mul_of_nonneg_left hs hC.le])

theorem envelope_boundary (e : OrthonormalBasis d ℝ V) (p : V) (hp : ‖p‖ = 1) :
    g p = envelope e G g p := by
  symm
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨C,_,hb⟩ := boundary_control hl hell hz hg e hε
  simpa using hb p hp p (by simpa using hp.le)

end MAKH.Perron
