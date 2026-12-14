module

public import MAKH.BTPiola
public import MAKH.BTDivergence

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric Topology Matrix
open scoped ContDiff ComplexConjugate
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  {J : E →L[ℝ] E} {u ρ w : E → ℝ} {x : E}

/-- Mixed rank-one part of the product rule. -/
def mixed (J : E →L[ℝ] E) (v : Fin n → E) (ρ u : E → ℝ) (x : E) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => dg J (v i) ρ x * bar J (v j) u x

def field (J : E →L[ℝ] E) (v : Fin n → E) (w ρ u : E → ℝ) :=
  flux (matrix J v w) (fun j y => (ρ y : ℂ)*bar J (v j) u y)

theorem matrix_germ (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hw : ContDiffAt ℝ ∞ w x) (i j : Fin n) :
    (fun y => matrix J v w y i j) =ᶠ[𝓝 x] dir J (v i) (bar J (v j) w) := by
  filter_upwards [(hw.of_le (show (2:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)] with y hy
  exact (dir_bar hJ (v i) (v j) hy).symm

theorem matrix_entry_C1 (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hw : ContDiffAt ℝ ∞ w x) (i j : Fin n) :
    ContDiffAt ℝ 1 (fun y => matrix J v w y i j) x :=
  ((dir_smooth _ _ (bar_smooth J (v j) hw)).of_le (by simp)).congr_of_eventuallyEq
    (matrix_germ hJ v hw i j)

theorem field_C1 (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hw : ContDiffAt ℝ ∞ w x) (hρ : ContDiffAt ℝ 1 ρ x) (hu : ContDiffAt ℝ ∞ u x) (i) :
    ContDiffAt ℝ 1 (field J v w ρ u i) x := by
  apply contDiffAt_det (u:=fun y => (matrix J v w y).updateRow i
    (fun j => (ρ y : ℂ)*bar J (v j) u y))
  intro k j
  by_cases h : k = i
  · subst k
    simp only [updateRow_self]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x hρ).mul
      ((bar_smooth J (v j) hu).of_le (by simp))
  simp only [updateRow_ne h]
  exact matrix_entry_C1 hJ v hw k j

theorem field_div (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hw : ContDiffAt ℝ ∞ w x) (hρ : ContDiffAt ℝ 1 ρ x) (hu : ContDiffAt ℝ ∞ u x) :
    (∑ i, dir J (v i) (field J v w ρ u i) x).re =
      ρ x * (lin (matrix J v w x) (matrix J v u x)).re +
      (lin (matrix J v w x) (mixed J v ρ u x)).re := by
  let P := fun j y => (ρ y : ℂ)*bar J (v j) u y
  have ht : DifferentiableAt ℝ (fun y => (ρ y : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hρ.differentiableAt_one
  have hd (j) := (bar_smooth J (v j) hu).differentiableAt (by simp)
  have hs (i k j) : dir J (v i) (fun y => matrix J v w y k j) x =
      dir J (v k) (fun y => matrix J v w y i j) x := by
    unfold dir
    rw [(matrix_germ hJ v hw k j).fderiv_eq,(matrix_germ hJ v hw i j).fderiv_eq]
    exact dir_comm J (v i) (v k) ((bar_smooth J _ hw).of_le (by simp))
  have he : (Matrix.of fun i j => dir J (v i) (P j) x) =
      (ρ x : ℂ) • matrix J v u x + mixed J v ρ u x := by
    ext i j
    simp only [Matrix.of_apply,P,dir_mul J _ ht (hd j),dir_lift J _ hρ.differentiableAt_one,
      dir_bar hJ _ _ (hu.of_le (by simp)),Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact add_comm _ _
  have hp := piola J v P
    (fun i j => (matrix_entry_C1 hJ v hw i j).differentiableAt_one)
    (fun j => ht.mul (hd j)) hs
  rw [he,lin_add,lin_smul] at hp
  unfold field
  rw [hp,Complex.add_re,Complex.re_ofReal_mul]
end MAKH.BT
