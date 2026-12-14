module
public import MAKH.IntrinsicSpectrum
public import MAKH.IntrinsicDensity

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace MAKH.Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {J : E →L[ℝ] E} {A : E →L[ℝ] E →L[ℝ] ℝ}

set_option maxHeartbeats 1300000

omit [FiniteDimensional ℝ E] in
theorem paired_diagonal {T : E →ₗ[ℝ] E} {b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E}
    {l : Fin n → ℝ} (hv : ∀ j, T (b j) = Sum.elim l l j • b j) :
    LinearMap.toMatrix b.toBasis b.toBasis T = Matrix.diagonal (Sum.elim l l) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  have he : T (b.toBasis j) = Sum.elim l l j • b.toBasis j := hv j
  rw [he,map_smul,b.toBasis.repr_self]
  by_cases hij : i = j
  · subst i
    simp
  · simp [hij]

omit [FiniteDimensional ℝ E] in
theorem associated_skew (hJJ : ∀ x, J (J x) = -x)
    (hs : ∀ x y, A x y = A y x) (hA : ∀ x y, A (J x) (J y) = A x y) (x y : E) :
    A.comp J x y = -A.comp J y x := by
  change A (J x) y = -A (J y) x
  rw [form_J_left J hJJ A hA,hs x]

theorem realWedge_adapted {η : E →L[ℝ] E →L[ℝ] ℝ}
    (hJJ : ∀ x, J (J x) = -x) (hs : ∀ x y, η x y = -η y x)
    (hη : ∀ x y, η (J x) (J y) = η x y)
    {b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E}
    (hb : ∀ i, b (.inr i) = J (b (.inl i))) :
    realWedge η hs = asWedge J η b := by
  let e := ContinuousLinearEquiv.refl ℝ E
  exact realWedge_frame J hJJ η hs hη e b hb

theorem paired_matrix (hA : ∀ x y, A (J x) (J y) = A x y)
    {b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E} {l : Fin n → ℝ}
    (hb : ∀ i, b (.inr i) = J (b (.inl i)))
    (hv : ∀ j, raised A (b j) = Sum.elim l l j • b j) :
    formMatrix J (A.comp J) b = Matrix.diagonal (fun i => (l i : ℂ)) := by
  have he (i j) : A (b i) (b j) = if i = j then Sum.elim l l i else 0 := by
    rw [← raised_inner,hv,real_inner_smul_left,orthonormal_iff_ite.mp b.orthonormal]
    by_cases h : i = j <;> simp [h]
  ext i j
  apply Complex.ext
  · change A (J (b (.inl i))) (J (b (.inl j))) = _
    rw [hA,he,Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [h]
  · change A (J (b (.inl i))) (b (.inl j)) = _
    rw [← hb i,he,Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [h]

/-- The paired spectrum, algebraic and geometric multiplicities, traces,
determinants and the top power of the actual two-form, in the same frame. -/
theorem paired_spectrum (hd : Module.finrank ℝ E = 2*n)
    (hJJ : ∀ x, J (J x) = -x) (horth : ∀ x, ‖J x‖ = ‖x‖)
    (hs : ∀ x y, A x y = A y x) (hA : ∀ x y, A (J x) (J y) = A x y)
    (hp : ∀ x, x ≠ 0 → 0 < A x x) :
    (∀ μ : ℝ, Even (Module.finrank ℝ (Module.End.eigenspace (raised A) μ))) ∧
    ∃ (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) (l : Fin n → ℝ),
      (∀ i, b (.inr i) = J (b (.inl i))) ∧
      (∀ i, 0 < l i) ∧ (∀ i, l i = A (b (.inl i)) (b (.inl i))) ∧
      (∀ j, raised A (b j) = Sum.elim l l j • b j) ∧
      (raised A).charpoly = (∏ i, (Polynomial.X - Polynomial.C (l i)))^2 ∧
      LinearMap.trace ℝ E (raised A) = 2*(∑ i, l i) ∧
      complexTrace J (A.comp J) = ∑ i, l i ∧
      (raised A).det = (∏ i, l i)^2 ∧
      (formMatrix J (A.comp J) b).det = ((∏ i, l i : ℝ) : ℂ) ∧
      realWedge (A.comp J) (associated_skew hJJ hs hA) ^ n =
        (∏ i, l i) • realWedge (fundamental J) (fundamental_skew J hJJ horth) ^ n := by
  have hc := raised_commutes hJJ horth hA
  obtain ⟨b,l,hb,hv⟩ := paired_basis hd hJJ horth (raised_symmetric hs) hc
  have he (i : Fin n) : l i = A (b (.inl i)) (b (.inl i)) := by
    rw [← raised_inner,hv,real_inner_smul_left,real_inner_self_eq_norm_sq,b.norm_eq_one]
    simp
  have ht (x y) : A.comp J (J x) (J y) = A.comp J x y := hA (J x) y
  have hmat := paired_diagonal hv
  have hdet : (formMatrix J (A.comp J) b).det = ((∏ i, l i : ℝ) : ℂ) := by
    rw [paired_matrix hA hb hv,Matrix.det_diagonal,Complex.ofReal_prod]
  refine ⟨eigenspace_even hJJ hc,b,l,hb,?_,he,hv,?_,?_,?_,?_,hdet,?_⟩
  · intro i
    rw [he]
    exact hp _ (b.orthonormal.ne_zero _)
  · rw [← LinearMap.charpoly_toMatrix (raised A) b.toBasis,hmat,Matrix.charpoly_diagonal,
      Fintype.prod_sum_type,pow_two]
    rfl
  · rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis,hmat,Matrix.trace_diagonal,Fintype.sum_sum_type,two_mul]
    rfl
  · rw [complexTrace_adapted J _ ht b hb]
    exact Finset.sum_congr rfl fun i _ => (hA _ _).trans (he i).symm
  · rw [← LinearMap.det_toMatrix b.toBasis,hmat,Matrix.det_diagonal,Fintype.prod_sum_type,pow_two]
    rfl
  · rw [realWedge_adapted hJJ _ ht hb,
      realWedge_adapted hJJ _ (fundamental_J J horth) hb,asWedge_top J hJJ horth _ _ ht b hb,
      hdet,Complex.ofReal_re]
    exact associated_skew hJJ hs hA

end MAKH.Intrinsic
