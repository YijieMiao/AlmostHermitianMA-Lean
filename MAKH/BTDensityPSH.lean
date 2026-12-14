module

public import MAKH.BTMatrix
public import MAKH.StrongLocal


@[expose] public section
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {J : E →L[ℝ] E} {n : ℕ} {u : E → ℝ} {K : Set E}
open MAKH.Intrinsic MAKH.Strong Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

theorem SmoothPSH.continuousOn (h : SmoothPSH J u K) (v : Fin n → E) :
    ContinuousOn (density J v u) K := by
  have hm : ContinuousOn (matrix J v u) K :=
    matrix_continuousOn J v fun x hx => (h x hx).1.of_le (by simp)
  exact (Complex.continuous_re.comp continuous_id.matrix_det).comp_continuousOn hm

/-- Pairing in a family of vectors. Neither a basis nor linear independence
is required, so this also covers singular Hermitian matrices. -/
theorem formPair_positive (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hJ : ∀ X, J (J X) = -X) (ha : ∀ X Y, A X Y = -A Y X)
    (ht : ∀ X Y, A (J X) (J Y) = A X Y) (hp : ∀ X, 0 ≤ A X (J X))
    (v : Fin n → E) :
    (Matrix.of fun i k => formPair J A (v i) (v k)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.IsHermitian.ext
    intro i k
    apply Complex.ext
    · change A (v k) (J (v i)) = A (v i) (J (v k))
      rw [ha, form_J_left J hJ A ht, neg_neg]
    · exact (ha _ _).symm
  intro z
  let X := ∑ i, (z i).re • v i + ∑ i, (z i).im • J (v i)
  have hsum (L : E →L[ℝ] ℝ) :
      (∑ i, ((z i).re * L (v i) + (z i).im * L (J (v i)))) = L X := by
    simp only [X,map_sum,map_add,map_smul,smul_eq_mul,Finset.sum_add_distrib]
  have hre (f : Fin n → ℂ) : (∑ i, f i).re = ∑ i, (f i).re :=
    map_sum Complex.reCLM f Finset.univ
  have him (f : Fin n → ℂ) : (∑ i, f i).im = ∑ i, (f i).im :=
    map_sum Complex.imCLM f Finset.univ
  have hr (Y : E) : (∑ i, formPair J A Y (v i) * z i) = formPair J A Y X := by
    apply Complex.ext
    · rw [hre]
      refine Eq.trans ?_ (hsum ((A Y).comp J))
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [formPair,hJ]
      ring
    · rw [him]
      refine Eq.trans ?_ (hsum (A Y))
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [formPair]
      ring
  have hl : (∑ i, star (z i) * formPair J A (v i) X) = formPair J A X X := by
    apply Complex.ext
    · rw [hre]
      refine Eq.trans ?_ (hsum (A.flip (J X)))
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [formPair,ht]
    · rw [him]
      refine Eq.trans ?_ (hsum (A.flip X))
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [formPair,form_J_left J hJ A ht]
  simp only [dotProduct,mulVec,Pi.star_apply,Matrix.of_apply,hr,hl,Complex.nonneg_iff]
  exact ⟨hp X, show 0 = A X X by linarith only [ha X X]⟩

theorem levi_constant {x : E} (h : ContDiffAt ℝ 2 u x) (hJ : ∀ X, J (J X) = -X) (V : E) :
    2 * Chart.complexHessian (fun _ => J) u x V (J V) =
      Jet.d2 u x V V + Jet.d2 u x (J V) (J V) := by
  have hh := Chart.ddc_diag (Γ := (0 : E →L[ℝ] E →L[ℝ] E))
    (J := fun _ => J) (by simp) hJ h (differentiableAt_const J) V
  rw [Chart.complexHessian_diag (J:=fun _ => J) hJ]
  simpa [Chart.realHessian,Chart.drift,Chart.covJ,Jet.d2] using hh

theorem SmoothPSH.posSemidef (h : SmoothPSH J u K) (hJ : ∀ X, J (J X) = -X)
    (v : Fin n → E) (x : E) (hx : x ∈ K) :
    (matrix J v u x).PosSemidef := by
  let A := localForm (fun _ => J) 0 u x
  have ha (V W : E) : A V W = -A W V :=
    localForm_skew («ω» := 0) (by simp) V W
  have ht (V W : E) : A (J V) (J W) = A V W :=
    localForm_type (J := fun _ => J) («ω» := 0) hJ (by simp) V W
  have he (V W : E) : A V W = Chart.complexHessian (fun _ => J) u x V W := by
    simp [A,localForm_apply]
  have hp (V : E) : 0 ≤ A V (J V) := by
    rw [he]
    linarith only [levi_constant ((h x hx).1.of_le (by simp)) hJ V,(h x hx).2 V]
  simpa only [matrix,formPair,he] using formPair_positive A hJ ha ht hp v

theorem SmoothPSH.nonneg (h : SmoothPSH J u K) (hJ : ∀ X, J (J X) = -X)
    (v : Fin n → E) (x : E) (hx : x ∈ K) : 0 ≤ density J v u x :=
  (Complex.nonneg_iff.mp (h.posSemidef hJ v x hx).det_nonneg).1

end MAKH.BT
