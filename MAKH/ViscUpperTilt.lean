module

public import MAKH.BTMatrix
public import MAKH.ViscInteriorRadial

@[expose] public section

noncomputable section
open Metric Filter Topology Set
open scoped ContDiff Matrix.Norms.L2Operator
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E} {q : E → ℝ}
    {x : E} {t : ℝ}
set_option maxHeartbeats 900000

/-- An upward quadratic tilt and a vertical translation. -/
def tilted (q : E → ℝ) (z : E) (t c : ℝ) : E → ℝ :=
  fun y ↦ (q - Perron.quad z (-t)) y + c

omit [InnerProductSpace ℝ E] in
theorem tilted_apply (q : E → ℝ) (z : E) (t c : ℝ) (y : E) :
    tilted q z t c y = q y + t * dist y z ^ 2 + c := by
  simp only [tilted,Perron.quad,Pi.sub_apply,dist_eq_norm,neg_mul,sub_neg_eq_add]

theorem smooth_tilted (z : E) (t c : ℝ) (hq : ContDiffAt ℝ ∞ q x) :
    ContDiffAt ℝ ∞ (tilted q z t c) x := by
  have h : ContDiffAt ℝ ∞ (Perron.quad z (-t)) x :=
    contDiffAt_const.mul (ContDiffAt.norm_sq ℝ (contDiffAt_id.sub contDiffAt_const))
  exact (hq.sub h).add contDiffAt_const

theorem psh_tilted (z : E) (c : ℝ) {K : Set E} (ht : 0 ≤ t)
    (hq : SmoothPSH J q K) : SmoothPSH J (tilted q z t c) K := by
  intro y hy
  obtain ⟨hs,hb⟩ := hq y hy
  refine ⟨smooth_tilted z t c hs,?_⟩
  have he : Jet.d2 (tilted q z t c) y = Jet.d2 (q - Perron.quad z (-t)) y := by
    have h : fderiv ℝ (tilted q z t c) = fderiv ℝ (q - Perron.quad z (-t)) :=
      funext fun _ ↦ fderiv_add_const c
    rw [Jet.d2,h]
    rfl
  intro X
  have hd (Y : E) := ViscInterior.d2_sub (hs.of_le (by simp))
    (Perron.quad_smooth z (-t)).contDiffAt Y
  rw [he,hd,hd,ViscInterior.d2_quad,ViscInterior.d2_quad]
  linarith only [hb X,mul_nonneg ht (sq_nonneg ‖X‖),mul_nonneg ht (sq_nonneg ‖J X‖)]

/-- The constant translation drops out. The matrix perturbation is
exactly linear in the size of the quadratic tilt. -/
theorem matrix_tilted (J : E →L[ℝ] E) (v : Fin n → E) (z : E) (t c : ℝ)
    (hq : ContDiffAt ℝ 2 q x) :
    matrix J v (tilted q z t c) x =
      matrix J v q x - (-t) • matrix J v (Perron.quad z 1) x := by
  have he : Chart.dc (fun _ ↦ J) (tilted q z t c) =
      Chart.dc (fun _ ↦ J) (q - Perron.quad z (-t)) := by
    funext y
    have h : fderiv ℝ (tilted q z t c) y = fderiv ℝ (q - Perron.quad z (-t)) y := fderiv_add_const c
    rw [Chart.dc,Chart.dc,h]
  have hm : matrix J v (tilted q z t c) x =
      matrix J v (fun y ↦ q y - Perron.quad z (-t) y) x := by
    simp only [matrix,Chart.complexHessian,Chart.type11,Chart.ddc,he]
    rfl
  have hq' : Perron.quad z (-t) = (-t) • Perron.quad z 1 := by
    funext y
    simp [Perron.quad]
  rw [hm,matrix_sub J v hq (Perron.quad_smooth z (-t)).contDiffAt,hq',matrix_smul]

theorem density_tilted_limit (J : E →L[ℝ] E) (v : Fin n → E) (z : E)
    (hq : ContDiffAt ℝ 2 q x) :
    Tendsto (fun t : ℝ ↦ density J v (tilted q z t 0) x)
      (𝓝[>] (0:ℝ)) (𝓝 (density J v q x)) := by
  have hc : Continuous (fun t : ℝ ↦
      (matrix J v q x - (-t) • matrix J v (Perron.quad z 1) x).det.re) :=
    Complex.continuous_re.comp
      (continuous_const.sub (continuous_id.neg.smul continuous_const)).matrix_det
  simp only [density,matrix_tilted J v z _ _ hq]
  simpa only [neg_zero,zero_smul,sub_zero] using
    (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))

end MAKH.BT

