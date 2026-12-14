module
public import MAKH.AccelFlatBasis
@[expose] public section
noncomputable section
open Set Matrix
open scoped Manifold ContDiff ComplexOrder MatrixOrder Matrix.Norms.L2Operator Real
namespace MAKH.Flat
variable {n : ℕ}
local notation "Iₙ" => Fin n ⊕ Fin n
local notation "Vₙ" => EuclideanSpace ℝ (Fin n ⊕ Fin n)
local notation "e₀" => EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ
set_option maxHeartbeats 1300000

private theorem complex_coordinates_surjective :
    Function.Surjective (torusVector (n:=n)) := by
  intro v
  refine ⟨fun i => ((v i).re,(v i).im),?_⟩
  funext i
  rw [torusVector_apply]

private theorem split_polarization {φ : Torus n → ℝ} {p : Torus n}
    {A : Matrix (Fin n) (Fin n) ℂ} (ha : A.IsHermitian)
    (hd : ∀ X, omega φ p X (complexJ n X) =
      2 * (star (torusVector X) ⬝ᵥ A *ᵥ torusVector X).re) (X Y : Cover n) :
    omega φ p X Y = 2 * (star (torusVector X) ⬝ᵥ A *ᵥ torusVector Y).im := by
  let B := omegaBilinear φ p
  have hB (U V : Cover n) : B U V = omega φ p U V := omegaBilinear_apply _ _ _ _
  have hJ (U V : Cover n) : B (complexJ n U) (complexJ n V) = B U V := by
    rw [hB,hB,omega_invariant]
  have hsymm (U V : Cover n) : B V (complexJ n U) = B U (complexJ n V) := by
    have h := hJ V (complexJ n U)
    rw [complexJ_sq,map_neg] at h
    exact h.symm.trans (omegaBilinear_skew _ _ _ _).symm
  have hr (U V : Cover n) :
      B U (complexJ n V) = 2 * (star (torusVector U) ⬝ᵥ A *ᵥ torusVector V).re := by
    have he (Z : Cover n) :
        B Z (complexJ n Z) = 2 * (star (torusVector Z) ⬝ᵥ A *ᵥ torusVector Z).re := (hB _ _).trans (hd Z)
    have h := he (U+V)
    have hadd : torusVector (U+V) = torusVector U + torusVector V :=
      funext fun i => map_add (complexFrame torusDx torusDy i) _ _
    rw [map_add,map_add,LinearMap.add_apply,map_add,map_add,hsymm U V,hadd,star_add,
      mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,← ha.star_dotProduct_mulVec_comm
        (torusVector U) (torusVector V)] at h
    simp only [Complex.add_re,Complex.star_def,Complex.conj_re] at h
    linarith only [h,he U,he V]
  have h := hr X (complexJ n Y)
  rw [complexJ_sq,map_neg,torusVector_J,mulVec_smul,dotProduct_smul,smul_eq_mul,
    Complex.I_mul_re,hB] at h
  linarith only [h]

private theorem split_trace {φ : Torus n → ℝ} {p : Torus n}
    {A : Matrix (Fin n) (Fin n) ℂ}
    (hd : ∀ X, omega φ p X (complexJ n X) =
      2 * (star (torusVector X) ⬝ᵥ A *ᵥ torusVector X).re) :
    A.trace.re = trace (omega φ p) := by
  rw [Matrix.trace,Complex.re_sum,trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hj : complexJ n (eX i) = eY i := by
    funext j
    by_cases h : j = i <;> simp [complexJ_apply,eX,eY,axisX,axisY,h]
  have he : torusVector (eX i) = Pi.single i 1 := by
    funext j
    rw [torusVector_apply]
    apply Complex.ext <;> by_cases h : j=i <;> simp [h,eX,axisX]
  have hs : star (Pi.single i 1 : Fin n → ℂ) = Pi.single i 1 := by
    funext j
    by_cases h : j=i <;> simp [h]
  have hi := hd (eX i)
  rw [hj,he,hs,Matrix.mulVec_single_one,single_dotProduct,one_mul,Matrix.col_apply] at hi
  rw [hi,Matrix.diag_apply]
  ring

/-- The three scalar/matrix conditions in the torus estimate all use one
and the same Hermitian matrix. The top-power identity uses the unscaled
complex coframe dx + i dy. -/
theorem split_matrix {φ : Torus n → ℝ} {p : Torus n}
    {A : Matrix (Fin n) (Fin n) ℂ} (ha : A.IsHermitian)
    (hd : ∀ X, omega φ p X (complexJ n X) =
      2 * (star (torusVector X) ⬝ᵥ A *ᵥ torusVector X).re)
    (hp : ∀ X, X ≠ 0 → 0 < omega φ p X (complexJ n X)) (c : ℝ) :
    A.PosDef ∧
      (exterior (omega φ p)^n = c • (exterior (background (n:=n)))^n ↔ A.det.re = c) ∧
      A.trace.re = trace (omega φ p) := by
  have hform : exterior (omega φ p) = hermitianForm A (complexFrame torusDx torusDy) := by
    apply wedgeEval_two_ext (exterior_mem _) (hermitianForm_mem _ _)
    intro X Y
    rw [exterior_omega_eval,hermitianForm_eval ha]
    exact split_polarization ha hd X Y
  refine ⟨?_,?_,split_trace hd⟩
  · refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨ha,?_⟩
    intro v hv
    obtain ⟨X,rfl⟩ := complex_coordinates_surjective v
    have hn : X ≠ 0 := by
      intro h
      apply hv
      rw [h]
      exact funext fun i => map_zero (complexFrame torusDx torusDy i)
    apply Complex.pos_iff.mpr
    have hi := split_polarization ha hd X X
    have hz := omegaBilinear_skew φ p X X
    rw [omegaBilinear_apply] at hz
    exact ⟨by linarith only [hd X,hp X hn],by linarith only [hi,hz]⟩
  · rw [hform]
    unfold background
    rw [exterior_pair]
    exact hermitianForm_torus_iff ha c

end MAKH.Flat
