module

public import MAKH.BTDensityPSH


@[expose] public section
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MAKH.Intrinsic MAKH.Strong Matrix
variable {J : E →L[ℝ] E} {n : ℕ} {v : Fin n → E}

/-- The underlying real vector of a complex linear combination. -/
def realize (J : E →L[ℝ] E) (v : Fin n → E) (z : Fin n → ℂ) : E :=
  (∑ i, (z i).re • v i) + ∑ i, (z i).im • J (v i)

/-- Surjectivity suffices here. In real dimension 2n this is exactly
the spanning condition for a complex basis of n vectors. -/
def SpansComplex (J : E →L[ℝ] E) (v : Fin n → E) : Prop :=
  Function.Surjective (realize J v)

/-- Sesquilinearity with real and imaginary parts in the convention
of the complex Hessian. -/
theorem formPair_realize (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hJ : ∀ X, J (J X) = -X)
    (ht : ∀ X Y, A (J X) (J Y) = A X Y)
    (v : Fin n → E) (z w : Fin n → ℂ) :
    formPair J A (realize J v z) (realize J v w) =
      ∑ i, star (z i) * ∑ k, formPair J A (v i) (v k) * w k := by
  have hsum (c : Fin n → ℂ) (L : E →L[ℝ] ℝ) :
      (∑ i, ((c i).re * L (v i) + (c i).im * L (J (v i)))) = L (realize J v c) := by
    simp only [realize,map_sum,map_add,map_smul,smul_eq_mul,Finset.sum_add_distrib]
  have hre (f : Fin n → ℂ) : (∑ i, f i).re = ∑ i, (f i).re :=
    map_sum Complex.reCLM f Finset.univ
  have him (f : Fin n → ℂ) : (∑ i, f i).im = ∑ i, (f i).im :=
    map_sum Complex.imCLM f Finset.univ
  have hr (Y : E) : (∑ i, formPair J A Y (v i) * w i) =
      formPair J A Y (realize J v w) := by
    apply Complex.ext
    · rw [hre]
      refine Eq.trans ?_ (hsum w ((A Y).comp J))
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [formPair,hJ]
      ring
    · rw [him]
      refine Eq.trans ?_ (hsum w (A Y))
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [formPair]
      ring
  simp_rw [hr]
  symm
  apply Complex.ext
  · rw [hre]
    refine Eq.trans ?_ (hsum z (A.flip (J (realize J v w))))
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [formPair,ht]
  · rw [him]
    refine Eq.trans ?_ (hsum z (A.flip (realize J v w)))
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [formPair,form_J_left J hJ A ht]

/-- No invertibility is imposed on the change of frame. -/
theorem matrix_change (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (P : Matrix (Fin n) (Fin n) ℂ) (u : E → ℝ) (x : E) :
    matrix J (fun i => realize J v (fun k => P k i)) u x =
      Pᴴ * (matrix J v u x * P) := by
  let A := localForm (fun _ => J) 0 u x
  have ht (V W : E) : A (J V) (J W) = A V W :=
    localForm_type (J := fun _ => J) («ω» := 0) hJ (by simp) V W
  have he (V W : E) : A V W = Chart.complexHessian (fun _ => J) u x V W := by
    simp [A,localForm_apply]
  ext i k
  simpa only [matrix,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,formPair,he]
    using formPair_realize A hJ ht v (fun m => P m i) (fun m => P m k)

/-- A spanning frame determines the density in every family by a factor
independent of the function and of the evaluation point. -/
theorem SpansComplex.density_factor (hv : SpansComplex J v)
    (hJ : ∀ X, J (J X) = -X) (w : Fin n → E) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ u : E → ℝ, ∀ x, density J w u x = c * density J v u x := by
  choose z hz using fun i => hv (w i)
  let P := Matrix.of fun i k => z k i
  have hw : w = fun i => realize J v (fun k => P k i) := funext fun i => (hz i).symm
  refine ⟨P.det.re^2 + P.det.im^2,by positivity,fun u x => ?_⟩
  rw [density,density,hw,matrix_change hJ v P,det_mul,det_mul,det_conjTranspose]
  simp only [Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

end MAKH.BT
