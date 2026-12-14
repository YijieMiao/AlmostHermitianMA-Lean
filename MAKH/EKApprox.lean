module

public import MAKH.PerronSmoothEK

@[expose] public section

open Matrix Set Metric Filter Topology
namespace MAKH.Frozen

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype d]

/-- A local approximation property for the solutions used by the smooth
Perron construction. The approximating equations need not be the original
equation, need not converge to it, and need not have prescribed boundary
data. Their ellipticity constants are fixed before choosing ε or the solution. -/
def ClassicalInteriorApprox (e : d → V) (l L l' L' : ℝ) : Prop :=
  ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
  ∀ u : V → ℝ, ContinuousOn u (ball 0 1) →
    Perron.IsSubsolution e G u → Perron.IsSupersolution e G u → SmoothApprox e G u →
    (∀ y ∈ ball (0:V) 1, |u y| ≤ 1) →
    ∀ ε : ℝ, 0 < ε → ∃ (F : Matrix d d ℝ → ℝ) (v : V → ℝ),
      UnitOperator l' L' F ∧
      (∀ y ∈ ball (0:V) (1/2), ContDiffAt ℝ 2 v y ∧ F (hessian e v y) = 0) ∧
      (∀ y ∈ closedBall (0:V) (1/2), |u y - v y| ≤ ε)

/-- A solution on the half ball with amplitude at most two gives the exact
unit amplitude input to EK, with rescaled operator F(8 M)/8. -/
theorem half_rescale (e : d → V) {l L : ℝ} {F : Matrix d d ℝ → ℝ}
    (hF : UnitOperator l L F) {v : V → ℝ}
    (hv : ∀ y ∈ ball (0:V) (1/2), ContDiffAt ℝ 2 v y ∧ F (hessian e v y) = 0)
    (hb : ∀ y ∈ closedBall (0:V) (1/2), |v y| ≤ 2) :
    let w := (1/2:ℝ) • (fun y : V => v ((1/2:ℝ) • y))
    let G := fun M : Matrix d d ℝ => F ((8:ℝ) • M) / 8
    UnitOperator l L G ∧ (∀ y ∈ closedBall (0:V) 1, |w y| ≤ 1) ∧
    (∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 w y ∧ G (hessian e w y) = 0) := by
  intro w G
  have hscale (y : V) : ‖(1/2:ℝ) • y‖ = 1/2 * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  refine ⟨?_,?_,?_⟩
  · simpa only [zero_add,hF.1,sub_zero,G] using
      Perron.rescale_operator hF 0 (by norm_num : (0:ℝ) < 8)
  · intro y hy
    have hmem : (1/2:ℝ) • y ∈ closedBall (0:V) (1/2) := by
      rw [mem_closedBall_zero_iff,hscale]
      linarith only [mem_closedBall_zero_iff.mp hy]
    unfold w
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith only [hb _ hmem]
  · intro y hy
    have hmem : (1/2:ℝ) • y ∈ ball (0:V) (1/2) := by
      rw [mem_ball_zero_iff,hscale]
      linarith only [mem_ball_zero_iff.mp hy]
    have hh : hessian e (fun z => v ((1/2:ℝ) • z)) y =
        (1/2:ℝ)^2 • hessian e v ((1/2:ℝ) • y) := by
      simpa only [sub_zero] using Perron.hessian_zoom e v y 0 (1/2)
    constructor
    · exact contDiffAt_const.smul ((hv _ hmem).1.comp y
        (contDiffAt_const.smul contDiffAt_id))
    · unfold G w
      rw [Perron.hessian_smul, hh, smul_smul, smul_smul,
        show (8:ℝ)*(1/2)*(1/2)^2 = 1 by norm_num,one_smul,(hv _ hmem).2,zero_div]

private theorem choose_flatness_radius {D ν : ℝ} (hν : 0 < ν) :
    ∃ τ : ℝ, 0 < τ ∧ 4*τ ≤ 1/2 ∧
    2 * (D*(4*τ)^ν * (4*τ)^2) ≤ τ^(ν/2) * τ^2 / 8 := by
  have hb := half_pos hν
  obtain ⟨s,hs,hs',hk⟩ := choose_ratio (128 * D * (4:ℝ)^ν) hb
  let τ := s/2
  have ht : 0 < τ := half_pos hs
  have hc : 4*τ ≤ 1/2 := by unfold τ; linarith only [hs']
  refine ⟨τ,ht,hc,?_⟩
  have hsmall : (128 * D * (4:ℝ)^ν)*τ^(ν/2) ≤ 1/2 := by
    by_cases h : 0 ≤ 128 * D * (4:ℝ)^ν
    · exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht.le (half_lt_self hs).le hb.le) h).trans hk
    · exact (mul_nonpos_of_nonpos_of_nonneg (not_le.mp h).le (by positivity)).trans
        (by norm_num)
  have he : τ^ν = τ^(ν/2) * τ^(ν/2) := by
    rw [← Real.rpow_add ht,add_halves]
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) ht.le,he]
  linarith only [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ τ^(ν/2)*τ^2 by positivity)]

private theorem lift_polynomial (c : ℝ) (M : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ)
    (y : V) :
    Jet.poly 0 (2*c) ((4:ℝ) • M) ((8:ℝ) • A) y =
    2 * Jet.poly 0 c M A ((2:ℝ) • y) := by
  simp only [Jet.poly,sub_zero,map_smul,_root_.smul_apply,smul_eq_mul]
  ring

/-- Local uniform approximation by classical solutions on just one interior
ball suffices for the single-scale regularity improvement. Neither derivative
bounds on the approximants nor convergence of their equations are assumed. -/
theorem flatness_of_classical_approx (e : OrthonormalBasis d ℝ V)
    {l L l' L' D ν : ℝ} (hD : 0 ≤ D) (hν : 0 < ν) (hek : EKOnUnit e l' L' D ν)
    (ha : ClassicalInteriorApprox e l L l' L') :
    ∃ τ β : ℝ, 0 < τ ∧ τ < 1/4 ∧ 0 < β ∧ Perron.Smooth.Flatness e l L τ β := by
  obtain ⟨τ,hτ,hτ',hsmall⟩ := choose_flatness_radius (D := D) hν
  refine ⟨τ,ν/2,hτ,by linarith only [hτ'],half_pos hν,?_⟩
  intro G hG u hc hs ht hua hb
  let ε := min 1 (τ^(ν/2)*τ^2/8)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨F,v,hF,hv,he⟩ := ha G hG u hc hs ht hua hb ε hε
  have hvb (y) (hy : y ∈ closedBall (0:V) (1/2)) : |v y| ≤ 2 := by
    obtain ⟨ha',hb'⟩ := abs_le.mp (he y hy)
    obtain ⟨hc',hd'⟩ := abs_le.mp (hb y (closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1) hy))
    have hn : ε ≤ 1 := min_le_left _ _
    exact abs_le.mpr ⟨by linarith only [hb',hc',hn],by linarith only [ha',hd',hn]⟩
  let w := (1/2:ℝ) • (fun y : V => v ((1/2:ℝ) • y))
  let H := fun M : Matrix d d ℝ => F ((8:ℝ) • M) / 8
  obtain ⟨hH,hw,hw'⟩ := half_rescale e hF hv hvb
  have hh := (hek H hH w hw hw').2
  have hdr (z) (hz : z ∈ ball (0:V) (4*τ)) : ContDiffAt ℝ 2 w z :=
    (hw' z (ball_subset_ball (by linarith only [hτ'] : 4*τ ≤ 1) hz)).1
  have hosc (z) (hz : z ∈ ball (0:V) (4*τ)) :
      ‖Jet.d2 w z - Jet.d2 w 0‖ ≤ D*(4*τ)^ν :=
    (hh z (ball_subset_ball hτ' hz)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (mem_ball_zero_iff.mp hz).le hν.le) hD)
  let c := w 0
  let M := fderiv ℝ w 0
  let A := Jet.d2 w 0
  have hsym (x y : V) : A x y = A y x :=
    (hdr 0 (mem_ball_self (by positivity))).isSymmSndFDerivAt (by simp) x y
  refine ⟨2*c,(4:ℝ) • M,(8:ℝ) • A,?_,?_⟩
  · intro x y
    simp only [_root_.smul_apply,smul_eq_mul,hsym x y]
  intro y hy
  have hy' : (2:ℝ) • y ∈ ball (0:V) (4*τ) := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hτ,mem_closedBall_zero_iff.mp hy]
  have hTaylor : |w ((2:ℝ) • y) - Jet.poly 0 c M A ((2:ℝ) • y)| ≤
      D*(4*τ)^ν * (4*τ)^2 :=
    Jet.taylor_error (by positivity) (by positivity) hdr hosc _ hy'
  have hwy : w ((2:ℝ) • y) = (1/2:ℝ) * v y := by
    unfold w
    rw [Pi.smul_apply,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul,smul_eq_mul]
  rw [hwy] at hTaylor
  rw [lift_polynomial]
  have hyv := he y (closedBall_subset_closedBall (by linarith only [hτ'] : τ ≤ 1/2) hy)
  have hε' : ε ≤ τ^(ν/2)*τ^2/8 := min_le_right _ _
  obtain ⟨h₁,h₂⟩ := abs_le.mp hyv
  obtain ⟨h₃,h₄⟩ := abs_le.mp hTaylor
  exact abs_le.mpr ⟨by linarith only [h₁,h₃,hε',hsmall],
    by linarith only [h₂,h₄,hε',hsmall]⟩

end MAKH.Frozen
