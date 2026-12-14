module

public import MAKH.FrozenCompare
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

noncomputable section

namespace MAKH.Perron

open MAKH.Frozen Metric Filter Set Topology Matrix
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Matrix d d ℝ → ℝ} {u v q : V → ℝ} {x : V} {l : ℝ}

/-- Upper tests for the autonomous equation G(D²u)=0 on the open unit ball.
The sign is that of a monotone increasing elliptic operator. -/
def IsSubsolution (e : d → V) (G : Matrix d d ℝ → ℝ) (u : V → ℝ) : Prop :=
  ∀ x ∈ ball (0 : V) 1, ∀ q : V → ℝ, ContDiffAt ℝ 2 q x →
    IsLocalMax (u-q) x → 0 ≤ G (hessian e q x)

/-- Lower tests for the same equation. -/
def IsSupersolution (e : d → V) (G : Matrix d d ℝ → ℝ) (u : V → ℝ) : Prop :=
  ∀ x ∈ ball (0 : V) 1, ∀ q : V → ℝ, ContDiffAt ℝ 2 q x →
    IsLocalMin (u-q) x → G (hessian e q x) ≤ 0

/-- Candidate functions in the lower Perron class. -/
def Candidate (e : d → V) (G : Matrix d d ℝ → ℝ) (g u : V → ℝ) : Prop :=
  ContinuousOn u (closedBall 0 1) ∧ (∀ y, ‖y‖ = 1 → u y ≤ g y) ∧ IsSubsolution e G u

/-- The pointwise envelope of all continuous candidates. -/
def envelope (e : d → V) (G : Matrix d d ℝ → ℝ) (g : V → ℝ) (x : V) : ℝ :=
  sSup {a : ℝ | ∃ u, Candidate e G g u ∧ u x = a}

theorem hessian_translate (e : d → V) (q : V → ℝ) (x : V) (c : ℝ) :
    hessian e (fun y ↦ q y + c) x = hessian e q x := by
  have he : fderiv ℝ (fun y ↦ q y + c) = fderiv ℝ q :=
    funext fun _ ↦ fderiv_add_const _
  rw [hessian, he]
  rfl

theorem hessian_add (e : d → V) (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    hessian e (u+v) x = hessian e u x + hessian e v x := by
  have he : fderiv ℝ (u+v) =ᶠ[𝓝 x] fderiv ℝ u + fderiv ℝ v := by
    filter_upwards [hu.eventually (by simp),hv.eventually (by simp)] with y h k
    exact fderiv_add (h.differentiableAt (by simp)) (k.differentiableAt (by simp))
  rw [hessian, he.fderiv_eq, fderiv_add (hu.fderiv_right (m := 1) le_rfl).differentiableAt_one
    (hv.fderiv_right (m := 1) le_rfl).differentiableAt_one]
  rfl

theorem continuousAt_hessian (e : d → V) (hu : ContDiffAt ℝ 2 u x) :
    ContinuousAt (hessian e u) x := by
  have h : Continuous (fun A : V →L[ℝ] V →L[ℝ] ℝ ↦ Matrix.of fun i j ↦ A (e i) (e j)) :=
    continuous_matrix fun _ _ ↦
      (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  exact h.continuousAt.comp
    ((hu.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) (by simp)).continuousAt

theorem hessian_zoom (e : d → V) (q : V → ℝ) (x a : V) (t : ℝ) :
    hessian e (fun y ↦ q (t • (y-a))) x = t^2 • hessian e q (t • (x-a)) := by
  have hd : fderiv ℝ (fun y ↦ q (t • (y-a))) =
      fun y ↦ fderiv ℝ (fun w ↦ q (t • w)) (y-a) :=
    funext fun _ ↦ fderiv_comp_sub (f := fun w ↦ q (t • w)) a
  have he : fderiv ℝ (fun w ↦ q (t • w)) = t • (fun w ↦ fderiv ℝ q (t • w)) :=
    funext fun _ ↦ fderiv_comp_smul t
  have hlin (f : V → V →L[ℝ] ℝ) :
      fderiv ℝ (t • f) = t • fderiv ℝ f := fderiv_const_smul_field (𝕜 := ℝ) (f := f) t
  unfold hessian
  rw [hd, fderiv_comp_sub (f := fderiv ℝ (fun w ↦ q (t • w))), he,
    hlin, Pi.smul_apply, fderiv_comp_smul, smul_smul, ← sq]
  rfl

/-- Composing a subsolution with an affine contraction preserves its sign.
This uses concavity only on the segment from the origin to each tested Hessian. -/
theorem IsSubsolution.contract {e : d → V} (hu : IsSubsolution e G u)
    (hG : ConcaveOn ℝ univ G) (hz : G 0 = 0)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {a : V}
    (hball : ∀ x ∈ ball (0 : V) 1, a + t • x ∈ ball (0 : V) 1) (c : ℝ) :
    IsSubsolution e G (fun y ↦ u (a + t • y) - c) := by
  intro z hz' q hq hmax
  let w := a + t • z
  let S : V → V := fun y ↦ t⁻¹ • (y-a)
  have hS : S w = z := by simp [S, w, inv_smul_smul₀ ht.ne']
  have hSm : ContDiff ℝ 2 S := by unfold S; fun_prop
  have hq' : ContDiffAt ℝ 2 q (S w) := hS.symm ▸ hq
  have hloc : IsLocalMax (u - (fun y ↦ q (S y))) w := by
    have hlim : Tendsto S (𝓝 w) (𝓝 z) := hS ▸ hSm.continuous.continuousAt.tendsto
    filter_upwards [hlim.eventually hmax] with y hy
    change u (a+t • S y) - c - q (S y) ≤ u (a+t • z) - c - q z at hy
    have hInv : a + t • S y = y := by
      rw [show S y = t⁻¹ • (y-a) from rfl, smul_inv_smul₀ ht.ne', add_sub_cancel]
    rw [hInv] at hy
    change u y - q (S y) ≤ u w - q (S w)
    rw [hS]
    unfold w
    linarith only [hy]
  have htest := hu w (hball z hz') _ (hq'.comp w hSm.contDiffAt) hloc
  change 0 ≤ G (hessian e (fun y ↦ q (t⁻¹ • (y-a))) w) at htest
  rw [hessian_zoom, show t⁻¹ • (w-a) = z from hS] at htest
  have h₂ : 0 ≤ 1-t^2 := by nlinarith
  have h := hG.2 (mem_univ (t⁻¹ ^2 • hessian e q z)) (mem_univ 0)
    (sq_nonneg t) h₂ (by ring)
  rw [hz, smul_zero, add_zero, smul_smul, ← mul_pow, mul_inv_cancel₀ ht.ne',
    one_pow, one_smul, smul_zero, add_zero, smul_eq_mul] at h
  exact (mul_nonneg (sq_nonneg _) htest).trans h

/-- A touching test above a classical subsolution inherits the inequality. -/
theorem classical_upper [Fintype d] (e : d → V) (hl : 0 < l)
    (hell : ∀ P N : Matrix d d ℝ, N.PosSemidef → l * N.trace ≤ G (P+N) - G P)
    (hu : ContDiffAt ℝ 2 u x) (hP : 0 ≤ G (hessian e u x))
    (hq : ContDiffAt ℝ 2 q x) (hm : IsLocalMax (u-q) x) : 0 ≤ G (hessian e q x) := by
  have hmin : IsLocalMin (q-u) x := by
    filter_upwards [hm] with y hy
    change u y - q y ≤ u x - q x at hy
    change q x - u x ≤ q y - u y
    linarith only [hy]
  have hp := minimum_hessian e (f := q-u) (hq.sub hu) hmin
  rw [hessian_sub e hq hu] at hp
  have h := hell (hessian e u x) _ hp
  rw [add_sub_cancel] at h
  exact hP.trans (sub_nonneg.mp ((mul_nonneg hl.le hp.trace_nonneg).trans h))

/-- The scalar quadratic used both to make a contact strict and to
compare against a smooth barrier. -/
def quad (p : V) (a : ℝ) (y : V) := a * ‖y-p‖^2

theorem quad_smooth (p : V) (a : ℝ) : ContDiff ℝ 2 (quad p a) :=
  contDiff_const.mul (ContDiff.norm_sq ℝ (contDiff_id.sub contDiff_const))

theorem quad_hessian [Fintype d] [DecidableEq d] (e : OrthonormalBasis d ℝ V)
    (p : V) (a : ℝ) (x : V) : hessian e (quad p a) x = (2*a) • 1 := by
  let A : V →L[ℝ] V →L[ℝ] ℝ := (2*a) • innerSL ℝ
  have hA (u z) : A u z = A z u := by
    change (2*a) * ⟪u,z⟫ = (2*a) * ⟪z,u⟫
    rw [real_inner_comm]
  have he : quad p a = Jet.poly p 0 0 A := by
    funext y
    simp only [quad, Jet.poly, zero_apply, zero_add]
    change _ = 2*a*⟪y-p,y-p⟫ / 2
    rw [real_inner_self_eq_norm_sq]
    ring
  rw [he, hessian, Jet.poly_hessian _ _ _ _ hA]
  ext i j
  change (2*a) * ⟪e i,e j⟫ = (2*a) * ((1 : Matrix d d ℝ) i j)
  rw [orthonormal_iff_ite.mp e.orthonormal, Matrix.one_apply]

end MAKH.Perron
