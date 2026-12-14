module

public import MAKH.PerronContinuity

@[expose] public section

noncomputable section

namespace MAKH.Perron

open MAKH.Frozen Metric Filter Set Topology Matrix
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Matrix d d ℝ → ℝ} {u v q : V → ℝ} {x : V} {l : ℝ}

variable [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {e : OrthonormalBasis d ℝ V} {g : V → ℝ}

omit [FiniteDimensional ℝ V] [Nonempty d] in
/-- A test violating the upper inequality can be made strict on the
boundary of a smaller ball, while keeping the violation throughout it. -/
theorem strict_upper_test (e : OrthonormalBasis d ℝ V) (hG : Continuous G)
    (hx : x ∈ ball (0:V) 1) (hq : ContDiffAt ℝ 2 q x)
    (hm : IsLocalMax (u-q) x) (hneg : G (hessian e q x) < 0) :
    ∃ (r δ : ℝ) (P : V → ℝ), 0 < r ∧ 0 < δ ∧ closedBall x r ⊆ ball (0:V) 1 ∧
      (∀ y ∈ closedBall x r, ContDiffAt ℝ 2 P y ∧ G (hessian e P y) < 0) ∧
      ∀ y, dist y x = r → u y - P y ≤ u x - P x - δ := by
  let H := fun a : ℝ ↦ hessian e q x + (2*a) • (1 : Matrix d d ℝ)
  have hc : Continuous H := by unfold H; fun_prop
  have h₀ : (G ∘ H) 0 < 0 := by simpa [H] using hneg
  have hn : ∀ᶠ a in 𝓝 (0:ℝ), (G ∘ H) a < 0 :=
    (hG.comp hc).continuousAt.eventually_lt continuousAt_const h₀
  obtain ⟨η,hη,hη'⟩ := Metric.eventually_nhds_iff.mp hn
  let a := η/2
  have ha : 0 < a := half_pos hη
  have hstat : G (H a) < 0 := hη' (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ha]; exact half_lt_self hη)
  let P := q + quad x a
  have hp : ContDiffAt ℝ 2 P x := hq.add (quad_smooth _ _).contDiffAt
  have hval : G (hessian e P x) < 0 := by
    unfold P
    rw [hessian_add e hq (quad_smooth _ _).contDiffAt, quad_hessian]
    exact hstat
  have hloc : ∀ᶠ y in 𝓝 x, y ∈ ball (0:V) 1 ∧ ContDiffAt ℝ 2 P y ∧
      G (hessian e P y) < 0 ∧ u y - q y ≤ u x - q x := by
    have hne := (hG.continuousAt.comp (continuousAt_hessian e hp)).eventually_lt
      continuousAt_const hval
    filter_upwards [isOpen_ball.mem_nhds hx, hp.eventually (by simp), hne, hm] with z h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hloc
  refine ⟨r,a*r^2,P,hr,by positivity,fun y hy ↦ (hs hy).1,
    fun y hy ↦ ⟨(hs hy).2.1,(hs hy).2.2.1⟩,?_⟩
  intro y hy
  have hv := (hs (mem_closedBall.mpr hy.le)).2.2.2
  rw [dist_eq_norm] at hy
  simp only [P, Pi.add_apply, quad, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero, hy]
  linarith only [hv]

omit [Nonempty d] in
/-- Stability of the upper inequality under pointwise suprema of continuous
subsolutions. The envelope itself need not be smooth or even continuous. -/
theorem subsolution_sup (e : OrthonormalBasis d ℝ V) (hG : Continuous G)
    (h : ∀ x ∈ ball (0:V) 1, ∀ δ > (0:ℝ), ∃ v : V → ℝ,
      ContinuousOn v (ball 0 1) ∧ IsSubsolution e G v ∧
      (∀ y ∈ ball (0:V) 1, v y ≤ u y) ∧ u x - δ < v x) : IsSubsolution e G u := by
  intro x hx q hq hm
  by_contra! hneg
  obtain ⟨r,δ,P,hr,hδ,hin,hP,hsep⟩ := strict_upper_test e hG hx hq hm hneg
  obtain ⟨v,hv,hsub,hle,hv'⟩ := h x hx δ hδ
  have hcont : ContinuousOn P (closedBall x r) :=
    fun y hy ↦ (hP y hy).1.continuousAt.continuousWithinAt
  obtain ⟨z,hz,hz'⟩ := (isCompact_closedBall x r).exists_isMaxOn
    (nonempty_closedBall.mpr hr.le) ((hv.mono hin).sub hcont)
  rcases (mem_closedBall.mp hz).lt_or_eq with hi|hi
  · have hl : IsLocalMax (v-P) z :=
      hz'.isLocalMax (closedBall_mem_nhds_of_mem (mem_ball.mpr hi))
    exact (hP z hz).2.not_ge (hsub z (hin hz) P (hP z hz).1 hl)
  · have hmax : v x - P x ≤ v z - P z := hz' (mem_closedBall_self hr.le)
    linarith only [hmax, hsep z hi, hle z (hin hz), hv']

omit [Nonempty d] in
/-- The dual stability result for pointwise infima. -/
theorem supersolution_inf (e : OrthonormalBasis d ℝ V) (hG : Continuous G)
    (h : ∀ x ∈ ball (0:V) 1, ∀ δ > (0:ℝ), ∃ v : V → ℝ,
      ContinuousOn v (ball 0 1) ∧ IsSupersolution e G v ∧
      (∀ y ∈ ball (0:V) 1, u y ≤ v y) ∧ v x < u x + δ) : IsSupersolution e G u := by
  have hs : IsSubsolution e (fun P ↦ -G (-P)) (-u) := by
    apply subsolution_sup e (hG.comp continuous_neg).neg
    intro x hx δ hδ
    obtain ⟨v,hv,hsub,hle,hv'⟩ := h x hx δ hδ
    refine ⟨-v,hv.neg,hsub.neg,fun y hy ↦ neg_le_neg (hle y hy),?_⟩
    change -u x - δ < -v x
    linarith only [hv']
  intro x hx q hq hm
  have hmax : IsLocalMax (-u - -q) x := by
    filter_upwards [hm] with y hy
    change u x - q x ≤ u y - q y at hy
    change -u y - -q y ≤ -u x - -q x
    linarith only [hy]
  have hle := hs x hx (-q) hq.neg hmax
  change 0 ≤ -G (-hessian e (-q) x) at hle
  rwa [hessian_neg, neg_neg, neg_nonneg] at hle

theorem envelope_subsolution (e : OrthonormalBasis d ℝ V) (hG : Continuous G)
    (hl : 0 < l) (hell : ∀ P N : Matrix d d ℝ, N.PosSemidef → l*N.trace ≤ G (P+N)-G P)
    (hz : G 0 = 0) (hg : ContinuousOn g (sphere 0 1)) :
    IsSubsolution e G (envelope e G g) := by
  apply subsolution_sup e hG
  intro x _ δ hδ
  obtain ⟨f,hf,hh⟩ := candidate_near hl hell hz hg e x hδ
  exact ⟨f, hf.1.mono ball_subset_closedBall, hf.2.2,
    fun y hy ↦ le_envelope hl hell hz hg hf (ball_subset_closedBall hy), hh⟩

end MAKH.Perron
