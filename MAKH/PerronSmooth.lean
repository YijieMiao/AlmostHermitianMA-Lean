module

public import MAKH.PerronBlend

@[expose] public section

noncomputable section

namespace MAKH.Perron

open MAKH.Frozen Metric Filter Set Topology Matrix
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Matrix d d ℝ → ℝ} {u v q : V → ℝ} {x : V} {l : ℝ}

variable [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {e : OrthonormalBasis d ℝ V} {g : V → ℝ}

namespace Smooth

/-- The smaller class of lower candidates that are C² in the open ball. -/
def Candidate (e : d → V) (G : Matrix d d ℝ → ℝ) (g u : V → ℝ) : Prop :=
  Perron.Candidate e G g u ∧ ∀ x ∈ ball (0:V) 1, ContDiffAt ℝ 2 u x

def envelope (e : d → V) (G : Matrix d d ℝ → ℝ) (g : V → ℝ) (x : V) : ℝ :=
  sSup {a : ℝ | ∃ u, Candidate e G g u ∧ u x = a}

omit [FiniteDimensional ℝ V] [Nonempty d] [DecidableEq d] in
theorem Candidate.inequality (hu : Candidate e G g u) (hx : x ∈ ball (0:V) 1) :
    0 ≤ G (hessian e u x) := by
  exact hu.1.2.2 x hx u (hu.2 x hx) (by rw [sub_self]; exact Eventually.of_forall fun _ ↦ le_rfl)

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
  exact ⟨-A, fun _ ↦ -A, ⟨⟨continuousOn_const, fun y hy ↦ (abs_le.mp (hb y hy)).1, hs⟩, fun _ _ ↦ contDiffAt_const⟩, rfl⟩

theorem le_envelope (hu : Candidate e G g u) (hx : x ∈ closedBall (0:V) 1) :
    u x ≤ envelope e G g x := by
  obtain ⟨A, _, hb⟩ := boundary_bound hg
  refine le_csSup (s := {a : ℝ | ∃ f, Candidate e G g f ∧ f x = a})
    ⟨A, ?_⟩ ⟨u,hu,rfl⟩
  rintro _ ⟨f,hf,rfl⟩
  exact maximum e hl hell hz hf.1.1 hf.1.2.2
    (fun y hy ↦ (hf.1.2.1 y hy).trans (abs_le.mp (hb y hy)).2) x hx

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
    refine ⟨⟨(continuous_const.add L.continuous).continuousOn, ?_,
      affine_subsolution e hl hell hz _ L⟩, fun _ _ ↦ contDiffAt_const.add L.contDiff.contDiffAt⟩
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
    refine compare_classical (v := hi) e hl hell hf.1.1 hf.1.2.2
      (continuous_const.add (-L).continuous).continuousOn
      (fun _ _ ↦ contDiffAt_const.add (-L).contDiff.contDiffAt) ?_
      (fun y hy ↦ (hf.1.2.1 y hy).trans (hhi y hy)) x hx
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

variable (hconc : ConcaveOn ℝ univ G)

include hconc

/-- For every error ε a single homothety ratio t works for every
translation of the contracted ball that stays inside the unit ball. -/
theorem envelope_contract (e : OrthonormalBasis d ℝ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ a : V, ‖a‖ ≤ 1-t →
      ∀ x ∈ closedBall (0:V) 1, envelope e G g (a + t • x) ≤ envelope e G g x + ε := by
  obtain ⟨C,hC,hb⟩ := boundary_control hl hell hz hg e (half_pos hε)
  obtain ⟨σ,hσ,hs⟩ := exists_between (show 0 < min 1 (ε/(4*C)) by positivity)
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs
  let t := 1-σ
  have ht : 0 < t := sub_pos.mpr hs₁
  have ht' : t < 1 := sub_lt_self _ hσ
  have hCσ : σ*(4*C) < ε := (lt_div_iff₀ (by positivity : 0 < 4*C)).mp hs₂
  refine ⟨t,ht,ht',?_⟩
  intro a ha x hx
  let T (z : V) := a + t • z
  have hT (z) : ‖T z‖ ≤ (1-t) + t * ‖z‖ := by
    apply (norm_add_le a (t • z)).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact add_le_add ha le_rfl
  have hclosed : MapsTo T (closedBall 0 1) (closedBall 0 1) := by
    intro z hz'
    have h : ‖z‖ ≤ 1 := by simpa using hz'
    rw [mem_closedBall,dist_zero_right]
    linarith only [hT z,mul_le_mul_of_nonneg_left h ht.le]
  have hopen : MapsTo T (ball 0 1) (ball 0 1) := by
    intro z hz'
    have h : ‖z‖ < 1 := by simpa using hz'
    rw [mem_ball,dist_zero_right]
    linarith only [hT z,mul_lt_mul_of_pos_left h ht]
  have hbdy (p) (hp : ‖p‖ = 1) : envelope e G g (T p) ≤ g p + ε := by
    have hh := hb p hp (T p) (hclosed (by simpa using hp.le))
    have hdiff : ‖T p-p‖ ≤ (1-t)+(1-t) := by
      have he : T p-p = a - (1-t) • p := by rw [sub_smul,one_smul]; unfold T; abel
      rw [he]
      apply (norm_sub_le _ _).trans
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht'), hp, mul_one]
      exact add_le_add ha le_rfl
    have hs' := mul_le_mul_of_nonneg_left hdiff hC.le
    rw [show 1-t = σ by unfold t; ring] at hs'
    linarith only [(le_abs_self _).trans hh, hs', hCσ]
  apply envelope_le hl hell hz hg
  intro f hf
  have hcT : Continuous T := by unfold T; fun_prop
  have hf' : Candidate e G g (fun y ↦ f (T y) - ε) := by
    refine ⟨⟨(hf.1.1.comp hcT.continuousOn hclosed).sub continuousOn_const, ?_,
      hf.1.2.2.contract hconc hz ht ht'.le hopen ε⟩, fun z h ↦ ?_⟩
    · intro p hp
      have hfp := le_envelope hl hell hz hg hf (hclosed (show p ∈ closedBall (0:V) 1 by
        simpa using hp.le))
      exact sub_le_iff_le_add.mpr (hfp.trans (hbdy p hp))
    · have hT' : ContDiff ℝ 2 T := by unfold T; fun_prop
      exact ((hf.2 _ (hopen h)).comp z hT'.contDiffAt).sub contDiffAt_const
  exact sub_le_iff_le_add.mp (le_envelope hl hell hz hg hf' hx)

/-- The Perron envelope is continuous up to the sphere. In the interior
apply the comparison with a contraction in both directions. At a boundary
point use the two affine barriers directly. -/
theorem envelope_continuous (e : OrthonormalBasis d ℝ V) :
    ContinuousOn (envelope e G g) (closedBall 0 1) := by
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hx' : ‖x‖ ≤ 1 := by simpa using hx
  rcases hx'.lt_or_eq with hi | hi
  · obtain ⟨t,_,ht,h⟩ := envelope_contract hl hell hz hg hconc e (half_pos hε)
    have hxt : ‖x - t • x‖ < 1-t := by
      rw [show x - t • x = (1-t) • x by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht)]
      exact mul_lt_of_lt_one_right (sub_pos.mpr ht) hi
    have h₁ : ∀ᶠ y in 𝓝 x, ‖y - t • x‖ < 1-t :=
      (show ContinuousAt (fun y ↦ ‖y - t • x‖) x by fun_prop).eventually_lt
        continuousAt_const hxt
    have h₂ : ∀ᶠ y in 𝓝 x, ‖x - t • y‖ < 1-t :=
      (show ContinuousAt (fun y ↦ ‖x - t • y‖) x by fun_prop).eventually_lt
        continuousAt_const hxt
    filter_upwards [self_mem_nhdsWithin, h₁.filter_mono nhdsWithin_le_nhds,
      h₂.filter_mono nhdsWithin_le_nhds] with y hy hy₁ hy₂
    have hxy := h _ hy₁.le x hx
    have hyx := h _ hy₂.le y hy
    rw [sub_add_cancel] at hxy hyx
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [hxy,hyx,hε]
  · obtain ⟨C,_,h⟩ := boundary_control hl hell hz hg e (half_pos hε)
    have he : ∀ᶠ y in 𝓝 x, ε/2 + C * ‖y-x‖ < ε := by
      have hc : ContinuousAt (fun y ↦ ε/2 + C * ‖y-x‖) x := by fun_prop
      exact hc.eventually_lt continuousAt_const (by simpa using half_lt_self hε)
    filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with y hy hy'
    rw [Real.dist_eq, ← envelope_boundary hl hell hz hg e x hi]
    exact (h x hi y hy).trans_lt hy'

end Smooth

end MAKH.Perron
