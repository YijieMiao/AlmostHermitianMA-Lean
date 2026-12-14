module

public import MAKH.LogLine
public import MAKH.StrongLocal

@[expose] public section

/-! CTW §§2,6. Linearization of the ratio of top exterior powers.
An adapted real frame is used only in the proof and the trace formula. -/

noncomputable section

open Filter Topology Matrix
open scoped RealInnerProductSpace ComplexOrder

namespace MAKH.CTW

open Intrinsic Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

theorem line_skew {A H : Tensor E} (ha : ∀ X Y, A X Y = -A Y X)
    (hh : ∀ X Y, H X Y = -H Y X) (t : ℝ) (X Y : E) :
    (A+t • H) X Y = -(A+t • H) Y X := by
  simp only [_root_.add_apply, _root_.smul_apply,smul_eq_mul]
  rw [ha X Y, hh X Y]
  ring

/-- The logarithmic differential of the volume along the given direction.
At each point the equation is for actual powers in the exterior algebra. -/
def LogVariation [FiniteDimensional ℝ E] (n : ℕ) (A H : Tensor E)
    (ha : ∀ X Y, A X Y = -A Y X) (hh : ∀ X Y, H X Y = -H Y X) (r : ℝ) : Prop :=
  ∃ q : ℝ → ℝ, HasDerivAt q r 0 ∧ ∀ᶠ t : ℝ in 𝓝 0,
    realWedge (A+t • H) (line_skew ha hh t) ^ n = Real.exp (q t) • realWedge A ha ^ n

theorem frame_line (j : E →L[ℝ] E) (A H : Tensor E)
    (T : E ≃L[ℝ] E) (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) (t : ℝ) :
    frameMatrix j (A+t • H) T e = frameMatrix j A T e + t • frameMatrix j H T e := by
  ext i k
  apply Complex.ext <;> simp [frameMatrix, formMatrix, formPair, pullForm_apply]

private theorem frame_pos (j : E →L[ℝ] E) (hjj : ∀ X, j (j X) = -X)
    (A : Tensor E) (ha : ∀ X Y, A X Y = -A Y X) (hat : ∀ X Y, A (j X) (j Y) = A X Y)
    (T : E ≃L[ℝ] E) (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (he : ∀ i, e (.inr i) = frameJ T j (e (.inl i)))
    (hp : (frameMatrix j A T e).PosDef) : ∀ X, X ≠ 0 → 0 < A X (j X) := by
  have h := (formMatrix_posDef_iff _ (frameJ_sq j hjj T) _ (pull_skew A ha T)
    (pull_type j A hat T) e he).mp hp
  intro X hx
  have h' := h (T.symm X) (fun h0 => hx (T.symm.injective (h0.trans (map_zero _).symm)))
  simpa only [pullForm_apply,frameJ_apply,T.apply_symm_apply] using h'

variable [FiniteDimensional ℝ E]

/-- In every normalized adapted frame the logarithmic line derivative
exists, is unique, and equals the sum over the n complex directions. -/
theorem logVariation_iff_trace (j : E →L[ℝ] E) (hjj : ∀ X, j (j X) = -X)
    (A H : Tensor E) (ha : ∀ X Y, A X Y = -A Y X)
    (hat : ∀ X Y, A (j X) (j Y) = A X Y) (hp : ∀ X, X ≠ 0 → 0 < A X (j X))
    (hh : ∀ X Y, H X Y = -H Y X) (hht : ∀ X Y, H (j X) (j Y) = H X Y)
    (T : E ≃L[ℝ] E) (hT : ∀ X Y, A (T X) (j (T Y)) = ⟪X,Y⟫)
    (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (he : ∀ i, e (.inr i) = frameJ T j (e (.inl i))) (r : ℝ) :
    LogVariation n A H ha hh r ↔
      r = ∑ i : Fin n, H (T (e (.inl i))) (j (T (e (.inl i)))) := by
  have ho := frameJ_orthogonal j hjj A ha T hT
  have hunit : frameMatrix j A T e = 1 := by
    rw [frameMatrix, pull_metric j A hat T hT, fundamental_matrix _ ho e he]
  let B := frameMatrix j H T e
  have hB := frameMatrix_hermitian j hjj H hh hht T e
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ).PosDef := by
    rw [← hunit]
    exact frameMatrix_posDef j hjj A ha hat T e he hp
  let f := fun t : ℝ => Real.log (1 + t • B).det.re
  have hd : HasDerivAt f (∑ i : Fin n, H (T (e (.inl i))) (j (T (e (.inl i))))) 0 := by
    have h := log_line_deriv h1 hB
    rw [inv_one, one_mul] at h
    have heq : (frameMatrix j H T e).trace.re =
        ∑ i : Fin n, H (T (e (.inl i))) (j (T (e (.inl i)))) := by
      simp [Matrix.trace, Complex.re_sum, frameMatrix, formMatrix, formPair, pullForm_apply,
        frameJ_apply]
    rw [← heq]
    exact h
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ a : ℝ,
      realWedge (A+t • H) (line_skew ha hh t) ^ n = Real.exp a • realWedge A ha ^ n ↔
      a = f t := by
    filter_upwards [log_line_pos_near h1 hB] with t ht
    have ht' (X Y : E) : (A+t • H) (j X) (j Y) = (A+t • H) X Y := by
      simp only [_root_.add_apply, _root_.smul_apply, hat, hht]
    have hpos : (frameMatrix j (A+t • H) T e).PosDef := by rwa [frame_line, hunit]
    have hdet := Complex.pos_iff.mp ht.det_pos
    intro a
    rw [realWedge_equation j hjj _ _ ht' T e he (frame_pos j hjj _ (line_skew ha hh t) ht' T e he hpos)
      A ha hat hp, frame_line, hunit, det_one, mul_one]
    constructor
    · intro hs
      unfold f B
      rw [hs, Complex.ofReal_re, Real.log_exp]
    · intro hs
      subst a
      unfold f B
      apply Complex.ext
      · rw [Complex.ofReal_re, Real.exp_log hdet.1]
      · rw [Complex.ofReal_im]
        exact hdet.2.symm
  constructor
  · rintro ⟨q,hq,h⟩
    have heq : f =ᶠ[𝓝 0] q := (hnear.and h).mono fun _ ht => ((ht.1 _).mp ht.2).symm
    exact (hq.congr_of_eventuallyEq heq).unique hd
  · intro hr
    rw [hr]
    exact ⟨f, hd, hnear.mono fun _ ht => (ht _).mpr rfl⟩


/-- Well-posed pointwise value, with no prescribed choice of adapted frame. -/
theorem exists_unique_logVariation (hd : Module.finrank ℝ E = 2*n)
    (j : E →L[ℝ] E) (hjj : ∀ X, j (j X) = -X)
    (A H : Tensor E) (ha : ∀ X Y, A X Y = -A Y X)
    (hat : ∀ X Y, A (j X) (j Y) = A X Y) (hp : ∀ X, X ≠ 0 → 0 < A X (j X))
    (hh : ∀ X Y, H X Y = -H Y X) (hht : ∀ X Y, H (j X) (j Y) = H X Y) :
    ∃! r : ℝ, LogVariation n A H ha hh r := by
  obtain ⟨T,hT⟩ := exists_metric_frame j hjj A ha hat hp
  obtain ⟨e,he⟩ := exists_adapted _ (frameJ_sq j hjj T) (frameJ_orthogonal j hjj A ha T hT) hd
  let h := logVariation_iff_trace j hjj A H ha hat hp hh hht T hT e he
  exact ⟨_, (h _).mpr rfl, fun r hr => (h r).mp hr⟩

end MAKH.CTW
