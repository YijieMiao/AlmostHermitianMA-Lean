module
public import Paper.BTMinors

/-! # Frames for the coefficients of the lower power

Polarization gives at most four constant frames for each matrix entry.
The coefficient functions of the smooth factor only involve its Hessian.
-/

@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory Matrix
open scoped ContDiff MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace MAKH.BT
set_option maxHeartbeats 1800000
variable {n : ℕ}

theorem lin_entries (A B : Matrix (Fin n) (Fin n) ℂ) :
    lin A B = ∑ i, ∑ j, B i j * lin A (single i j 1) := by
  let L : Matrix (Fin n) (Fin n) ℂ →+ ℂ :=
    ⟨⟨lin A, by simpa using lin_smul A 0 0⟩,lin_add A⟩
  change L B = _
  conv_lhs => rw [matrix_eq_sum_single B]
  simp_rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change lin A (single i j (B i j)) = _
  simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using lin_smul A (single i j 1) (B i j)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : E →L[ℝ] E} {z : E} {R : ℝ} {p a : E → ℝ} {x : E}

theorem restricted_density (hJ : ∀ X, J (J X) = -X) (v : Fin (n+1) → E) (i : Fin (n+1))
    (ha : SmoothPSH J a (closedBall z R)) (hx : x ∈ closedBall z R) :
    lin (matrix J v a x) (single i i 1) = (density J (v ∘ i.succAbove) a x : ℂ) := by
  rw [lin_principal]
  let M := matrix J (v ∘ i.succAbove) a x
  change M.det = (M.det.re : ℂ)
  have h : M.det.im = 0 :=
    (Complex.nonneg_iff.mp (ha.posSemidef hJ (v ∘ i.succAbove) x hx).det_nonneg).2.symm
  exact Complex.ext rfl (by rw [h,Complex.ofReal_im])

theorem cofactor_frames (hJ : ∀ X, J (J X) = -X) (v : Fin (n+1) → E)
    (i j : Fin (n+1)) :
    ∃ (w : Fin 4 → Fin n → E) (c : Fin 4 → ℂ),
    ∀ a : E → ℝ, SmoothPSH J a (closedBall z R) → ∀ x ∈ closedBall z R,
      lin (matrix J v a x) (single i j 1) = ∑ k, c k * (density J (w k) a x : ℂ) := by
  by_cases hij : i = j
  · subst j
    refine ⟨fun _ => v ∘ i.succAbove, ![1,0,0,0],fun a ha x hx => ?_⟩
    simp [Fin.sum_univ_four,restricted_density hJ v i ha hx]
  let U := transvection i j (-1 : ℂ)
  let V := transvection i j (-Complex.I)
  let s := fun P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ =>
    fun l => realize J v (fun k => P k l)
  refine ⟨![v ∘ i.succAbove,v ∘ j.succAbove,s U ∘ i.succAbove,s V ∘ i.succAbove],
    ![(Complex.I-1)/2,(Complex.I-1)/2,1/2,-Complex.I/2],fun a ha x hx => ?_⟩
  rw [lin_offDiag _ hij]
  rw [← matrix_change hJ v U,← matrix_change hJ v V,
    restricted_density hJ (s U) i ha hx,restricted_density hJ (s V) i ha hx,
    restricted_density hJ v i ha hx,restricted_density hJ v j ha hx]
  simp [Fin.sum_univ_four]
  ring

abbrev MinorIndex (n : ℕ) := Fin (n+1) × Fin (n+1) × Fin 4

theorem minor_expansion (hJ : ∀ X, J (J X) = -X) (v : Fin (n+1) → E)
    (hp : SmoothPSH J p (closedBall z R)) :
    ∃ (w : MinorIndex n → Fin n → E) (c : MinorIndex n → E → ℝ),
    (∀ i, ContinuousOn (c i) (closedBall z R)) ∧
    ∀ a : E → ℝ, SmoothPSH J a (closedBall z R) → ∀ x ∈ closedBall z R,
      mixedDensity J v a p x = ∑ i, c i x * density J (w i) a x := by
  choose w c h using cofactor_frames (z:=z) (R:=R) hJ v
  refine ⟨fun i => w i.1 i.2.1 i.2.2,
    fun i x => (matrix J v p x i.1 i.2.1 * c i.1 i.2.1 i.2.2).re,
    fun i => ?_,fun a ha x hx => ?_⟩
  · have hm : ContinuousOn (matrix J v p) (closedBall z R) :=
      matrix_continuousOn J v fun x hx => (hp x hx).1.of_le (by simp)
    have he : Continuous (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ => A i.1 i.2.1) :=
      continuous_id.matrix_elem _ _
    exact Complex.continuous_re.comp_continuousOn
      ((he.comp_continuousOn hm).mul continuousOn_const)
  · have hre {ι : Type} [Fintype ι] (f : ι → ℂ) : (∑ i, f i).re = ∑ i, (f i).re :=
      map_sum Complex.reCLM f Finset.univ
    rw [mixedDensity,lin_entries]
    simp only [hre,fun i j => h i j a ha x hx, Finset.mul_sum, ← mul_assoc,
      MinorIndex,Fintype.sum_prod_type]
    simp [Complex.mul_re]

end MAKH.BT
