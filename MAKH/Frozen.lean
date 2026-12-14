module

public import MAKH.FrozenEstimate
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

open Matrix Set Metric Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace MAKH.Frozen

variable {d ι : Type*} [Fintype d] [Fintype ι] [DecidableEq ι] [DecidableEq d]
variable {κ η : ℝ}

/-- The frozen shifted operator of MA L1831–1850, including the positive
amplitude rescaling. Setting a = 1 gives the unscaled shifted operator. -/
theorem normalized_operator (hκ : 0 < κ) (h₁ : κ ≤ 1) (E : Matrix ι ι ℂ)
    {W : Matrix d ι ℂ} (hw : (gram W).map Complex.ofReal ∈ window d η)
    (P : Matrix d d ℝ) {a : ℝ} (ha : 0 < a) :
    let F := op κ E W
    let G := fun N => (F (P + a • N) - F P) / a
    G 0 = 0 ∧ Continuous G ∧ ConcaveOn ℝ univ G ∧
    ∀ Q N : Matrix d d ℝ, N.PosSemidef →
      κ * (η / 2) * N.trace ≤ G (Q + N) - G Q ∧
      G (Q + N) - G Q ≤ κ⁻¹ * (η⁻¹ / 2) * N.trace := by
  intro F G
  have hf : Continuous F := op_continuous hκ h₁ E W
  have hcont : Continuous (fun N : Matrix d d ℝ => P + a • N) :=
    ((continuous_id (X := Matrix d d ℝ)).const_smul a).const_add P
  have hcg : Continuous G := ((hf.comp hcont).sub (continuous_const (y := F P))).div_const a
  refine ⟨by simp [G], hcg, ⟨convex_univ,?_⟩,?_⟩
  · intro X _ Y _ r t hr ht hrt
    have h := (op_concave hκ h₁ E W).2 (mem_univ (P + a • X)) (mem_univ (P + a • Y))
      hr ht hrt
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hrt, one_smul,
      smul_comm r a, smul_comm t a, ← smul_add, smul_eq_mul, smul_eq_mul] at h
    change r * ((F (P + a • X) - F P) / a) + t * ((F (P + a • Y) - F P) / a) ≤
      (F (P + a • (r • X + t • Y)) - F P) / a
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ ha.le
    unfold F
    linarith only [h, congrArg (fun z => z * op κ E W P) hrt]
  · intro Q N hn
    have h := op_elliptic hκ h₁ E hw (P + a • Q) (hn.smul ha.le)
    rw [trace_smul, smul_eq_mul] at h
    dsimp only [G, F]
    rw [smul_add, ← add_assoc, ← sub_div, sub_sub_sub_cancel_right]
    exact ⟨(le_div_iff₀ ha).2 (by linarith only [h.1]),
      (div_le_iff₀ ha).2 (by linarith only [h.2])⟩

/-- MA L1852–1859. The barrier signs follow with the exact real dimension. -/
theorem barrier_signs (F : Matrix d d ℝ → ℝ) {l μ C : ℝ}
    (hF : ∀ P N, N.PosSemidef → l * N.trace ≤ F (P+N) - F P)
    (hμ : 0 ≤ μ) (hC : 0 ≤ C) (hc : 1 ≤ 2 * Fintype.card d * l * C)
    (Q : Matrix d d ℝ) (hq : |F Q| ≤ μ) :
    F (Q - (2 * C * μ) • 1) ≤ 0 ∧ 0 ≤ F (Q + (2 * C * μ) • 1) := by
  have hn : ((2*C*μ) • (1 : Matrix d d ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by positivity : 0 ≤ 2*C*μ)
  have h₀ := hF (Q - (2*C*μ) • 1) _ hn
  have h₁ := hF Q _ hn
  rw [sub_add_cancel, trace_smul, trace_one, smul_eq_mul] at h₀
  rw [trace_smul, trace_one, smul_eq_mul] at h₁
  constructor <;> linarith only [h₀,h₁,mul_le_mul_of_nonneg_right hc hμ,abs_le.mp hq]

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The two spatial chain-rule factors exactly cancel the denominator s². -/
theorem scaled_hessian {s : ℝ} (hs : 0 < s) (u : V → ℝ) (x : V) :
    fderiv ℝ (fderiv ℝ (fun y => u (s • y) / s^2)) x =
      fderiv ℝ (fderiv ℝ u) (s • x) := by
  have h : (fun y => u (s • y) / s^2) = (s^2)⁻¹ • (fun y => u (s • y)) := by
    ext y
    simp [div_eq_inv_mul]
  have h' : fderiv ℝ (fun y => u (s • y)) = s • (fun y => fderiv ℝ u (s • y)) :=
    funext (fun _ => fderiv_comp_smul s)
  have hlin (a : ℝ) (f : V → V →L[ℝ] ℝ) :
      fderiv ℝ (a • f) = a • fderiv ℝ f := fderiv_const_smul_field (𝕜 := ℝ) (f := f) a
  rw [h, fderiv_const_smul_field, h', hlin, hlin, Pi.smul_apply, Pi.smul_apply,
    fderiv_comp_smul, smul_smul s s, ← sq, inv_smul_smul₀ (pow_ne_zero _ hs.ne')]

/-- Recover the Hessian difference of the original functions, using local
C² regularity at the scaled point only. -/
theorem remainder_hessian {s : ℝ} (hs : 0 < s) (u p : V → ℝ) (x : V)
    (hu : ContDiffAt ℝ 2 u (s • x)) (hp : ContDiffAt ℝ 2 p (s • x)) :
    fderiv ℝ (fderiv ℝ (fun y => (u (s • y) - p (s • y)) / s^2)) x =
      fderiv ℝ (fderiv ℝ u) (s • x) - fderiv ℝ (fderiv ℝ p) (s • x) := by
  have he : fderiv ℝ (u-p) =ᶠ[𝓝 (s • x)] fderiv ℝ u - fderiv ℝ p := by
    filter_upwards [hu.eventually (by simp),hp.eventually (by simp)] with y hy hz
    exact fderiv_sub (hy.differentiableAt (by simp)) (hz.differentiableAt (by simp))
  exact (scaled_hessian hs (u-p) x).trans (he.fderiv_eq.trans (fderiv_sub
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hp.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)))


private theorem norm_scale {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a : ℝ} (ha : 0 < a) {y : Y} {b : ℝ} (h : ‖y‖ ≤ b) : ‖a • y‖ ≤ a * b := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left h ha.le

private theorem norm_scale_sub {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a : ℝ} (ha : 0 < a) {y z : Y} {b : ℝ} (h : ‖y - z‖ ≤ b) :
    ‖a • y - a • z‖ ≤ a * b := by
  rw [← smul_sub]
  exact norm_scale ha h

/-- MA L1844–1851. If the unit-amplitude C² and Hölder bounds hold for v/a,
the three norms and the Hölder seminorm gain exactly a. The exponent is unchanged.
The same argument with a = 2 recovers the potential from the TWWY normalization. -/
theorem recover_holder {S : Set V} (v : V → ℝ) {a : ℝ} (ha : 0 < a) (ν C : ℝ) :
    let u := a⁻¹ • v
    (∀ x ∈ S, ContDiffAt ℝ 2 u x) →
    (∀ x ∈ S, ‖u x‖ ≤ C ∧ ‖fderiv ℝ u x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C) →
    (∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
      C * dist x y ^ ν) →
    (∀ x ∈ S, ContDiffAt ℝ 2 v x) ∧
    (∀ x ∈ S, ‖v x‖ ≤ a * C ∧ ‖fderiv ℝ v x‖ ≤ a * C ∧
      ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ a * C) ∧
    (∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ ≤
      a * C * dist x y ^ ν) := by
  intro u hreg hnorm hmod
  have hv : v = a • u := (smul_inv_smul₀ ha.ne' v).symm
  have hd : fderiv ℝ v = a • fderiv ℝ u :=
    (congrArg (fderiv ℝ) hv).trans (fderiv_const_smul_field (𝕜 := ℝ) (f := u) a)
  have hdd : fderiv ℝ (fderiv ℝ v) = a • fderiv ℝ (fderiv ℝ u) :=
    (congrArg (fderiv ℝ) hd).trans (fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ u) a)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rw [hv]
    exact (hreg x hx).const_smul a
  · intro x hx
    obtain ⟨h₀,h₁,h₂⟩ := hnorm x hx
    rw [hdd, hd, hv, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
    exact ⟨norm_scale ha h₀, norm_scale ha h₁, norm_scale (Y := V →L[ℝ] V →L[ℝ] ℝ) (y := fderiv ℝ (fderiv ℝ u) x) ha h₂⟩
  · intro x hx y hy
    rw [hdd, Pi.smul_apply, Pi.smul_apply, mul_assoc]
    exact norm_scale_sub (Y := V →L[ℝ] V →L[ℝ] ℝ) (y := fderiv ℝ (fderiv ℝ u) x)
      (z := fderiv ℝ (fderiv ℝ u) y) ha (hmod x hx y hy)

/-- Coordinate matrix of the actual second derivative in the directions e. -/
noncomputable def hessian (e : d → V) (v : V → ℝ) (x : V) : Matrix d d ℝ :=
  Matrix.of (fun i j => fderiv ℝ (fderiv ℝ v) x (e i) (e j))

omit [Fintype d] [DecidableEq d] in
/-- A classical equality for the unit-amplitude rescaling, without invoking
viscosity Dirichlet theory. -/
theorem normalized_hessian_equation (e : d → V) (F : Matrix d d ℝ → ℝ)
    (P : Matrix d d ℝ) (v : V → ℝ) (x : V) {a : ℝ} (ha : 0 < a) :
    let G := fun N => (F (P + a • N) - F P) / a
    G (hessian e (a⁻¹ • v) x) = 0 ↔ F (P + hessian e v x) = F P := by
  intro G
  have hh : hessian e (a⁻¹ • v) x = a⁻¹ • hessian e v x := by
    unfold hessian
    rw [fderiv_const_smul_field (𝕜 := ℝ) (f := v) a⁻¹,
      fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ v) a⁻¹]
    rfl
  unfold G
  rw [hh, smul_inv_smul₀ ha.ne', div_eq_zero_iff, or_iff_left ha.ne', sub_eq_zero]

omit [Fintype d] [DecidableEq d] in
/-- MA L1831–1833 in coordinates. The residual is unchanged under the spatial
rescaling around a quadratic comparison with the prescribed frozen value. -/
theorem scaled_residual (e : d → V) (F : Matrix d d ℝ → ℝ) {s : ℝ} (hs : 0 < s)
    (u p : V → ℝ) (x : V) (hu : ContDiffAt ℝ 2 u (s • x)) (hp : ContDiffAt ℝ 2 p (s • x))
    (P : Matrix d d ℝ) (hP : hessian e p (s • x) = P) :
    let w := fun y => (u (s • y) - p (s • y)) / s^2
    F (P + hessian e w x) - F P = F (hessian e u (s • x)) - F P := by
  intro w
  have hw : hessian e w x = hessian e u (s • x) - hessian e p (s • x) := by
    unfold hessian w
    rw [remainder_hessian hs u p x hu hp]
    rfl
  rw [hw,hP,add_sub_cancel]

end

end MAKH.Frozen
