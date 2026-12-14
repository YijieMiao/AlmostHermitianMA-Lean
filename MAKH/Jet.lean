module

public import MAKH.Iteration
public import MAKH.Projection

@[expose] public section

/-! Quadratic polynomials at arbitrary centers, with their genuine
Fréchet derivatives. No identification of a polynomial with a Hessian
is assumed. -/

noncomputable section
open Filter Metric Set Topology
open scoped ContDiff
namespace MAKH.Jet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def poly (p : E) (c : ℝ) (L : E →L[ℝ] ℝ) (A : E →L[ℝ] E →L[ℝ] ℝ) (z : E) :=
  c + L (z-p) + A (z-p) (z-p) / 2

theorem poly_deriv (p : E) (c : ℝ) (L : E →L[ℝ] ℝ) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (h : ∀ v w, A v w = A w v) (z : E) :
    HasFDerivAt (poly p c L A) (L + A (z-p)) z := by
  have hg := (hasFDerivAt_id (𝕜 := ℝ) z).sub_const p
  have hL := (L.hasFDerivAt.comp z hg).const_add c
  have hA := (A.hasFDerivAt.comp z hg).clm_apply hg
  have hq := hL.add (hA.const_smul ((2:ℝ)⁻¹))
  convert hq using 1
  · funext y; simp [poly,div_eq_mul_inv,mul_comm]
  · ext v
    simp [h v z,h v p]
    ring

theorem poly_hessian (p : E) (c : ℝ) (L : E →L[ℝ] ℝ) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (h : ∀ v w, A v w = A w v) (z : E) :
    fderiv ℝ (fderiv ℝ (poly p c L A)) z = A := by
  have he : fderiv ℝ (poly p c L A) = fun y => L + A (y-p) :=
    funext fun y => (poly_deriv p c L A h y).fderiv
  rw [he]
  exact ((A.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const p)).const_add L).fderiv

theorem poly_centered (p : E) (c : ℝ) (L : E →L[ℝ] ℝ) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (z v : E) (r : ℝ) :
    poly p c L A (z + r • v) + poly p c L A (z - r • v) - 2 * poly p c L A z =
      r ^ 2 * A v v := by
  simp only [poly,map_sub,map_add,map_smul,_root_.sub_apply,_root_.add_apply,_root_.smul_apply,
    smul_eq_mul]
  ring

end MAKH.Jet
