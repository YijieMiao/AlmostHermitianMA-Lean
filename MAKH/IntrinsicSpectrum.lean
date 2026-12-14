module
public import MAKH.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace
namespace MAKH.Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {J : E →L[ℝ] E} {A : E →L[ℝ] E →L[ℝ] ℝ}

set_option maxHeartbeats 1100000

/-- Raising the second index of a real bilinear form with the given metric. -/
def raised (A : E →L[ℝ] E →L[ℝ] ℝ) : E →ₗ[ℝ] E where
  toFun x := (InnerProductSpace.toDual ℝ E).symm (A x)
  map_add' x y := by rw [map_add,map_add]
  map_smul' r x := by
    apply ext_inner_right ℝ
    intro y
    rw [RingHom.id_apply,real_inner_smul_left,InnerProductSpace.toDual_symm_apply,
      InnerProductSpace.toDual_symm_apply,map_smul]
    rfl

theorem raised_inner (A : E →L[ℝ] E →L[ℝ] ℝ) (x y : E) : ⟪raised A x,y⟫ = A x y :=
  InnerProductSpace.toDual_symm_apply

theorem raised_symmetric (hs : ∀ x y, A x y = A y x) : (raised A).IsSymmetric := by
  intro x y
  rw [raised_inner,real_inner_comm (raised A y),raised_inner,hs x y]

theorem raised_commutes (hJJ : ∀ x, J (J x) = -x) (horth : ∀ x, ‖J x‖ = ‖x‖)
    (hA : ∀ x y, A (J x) (J y) = A x y) (x : E) :
    raised A (J x) = J (raised A x) := by
  apply ext_inner_right ℝ
  intro y
  rw [raised_inner,inner_J_skew J hJJ horth,raised_inner]
  have h := hA x (J y)
  rw [hJJ,map_neg] at h
  linarith only [h]

omit [FiniteDimensional ℝ E] in
theorem eigenspace_invariant {T : E →ₗ[ℝ] E} (hT : ∀ x, T (J x) = J (T x))
    (μ : ℝ) (x : E) (hx : x ∈ Module.End.eigenspace T μ) : J x ∈ Module.End.eigenspace T μ := by
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  rw [hT,hx,map_smul]

omit [FiniteDimensional ℝ E] in
/-- Even real geometric multiplicity, also for non-eigenvalues. No positivity
or symmetry assumption is needed for this part of the argument. -/
theorem eigenspace_even (hJJ : ∀ x, J (J x) = -x)
    {T : E →ₗ[ℝ] E} (hT : ∀ x, T (J x) = J (T x)) (μ : ℝ) :
    Even (Module.finrank ℝ (Module.End.eigenspace T μ)) := by
  let j := J.restrict (eigenspace_invariant hT μ)
  apply even_dimension j
  intro x
  exact Subtype.ext (hJJ x)

/-- A simultaneous orthonormal normal form for a symmetric real operator
and an orthogonal complex structure commuting with it. -/
theorem paired_basis (hd : Module.finrank ℝ E = 2*n)
    (hJJ : ∀ x, J (J x) = -x) (horth : ∀ x, ‖J x‖ = ‖x‖)
    {T : E →ₗ[ℝ] E} (hs : T.IsSymmetric) (hT : ∀ x, T (J x) = J (T x)) :
    ∃ (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) (l : Fin n → ℝ),
      (∀ i, b (.inr i) = J (b (.inl i))) ∧
      ∀ j, T (b j) = Sum.elim l l j • b j := by
  let inst := complexInner J hJJ horth
  have ht : IsScalarTower ℝ ℂ E := scalarTower J hJJ
  have hfin : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  have hdim : Module.finrank ℂ E = n := by
    have he : Module.finrank ℝ E = 2 * Module.finrank ℂ E := complex_dimension J hJJ
    omega
  let S := complexLinear J hJJ T hT
  have hs' : S.IsSymmetric := by
    intro x y
    change hermitian J (T x) y = hermitian J x (T y)
    simp only [hermitian,← hT,hs x y,hs (J x) y]
  let e := hs'.eigenvectorBasis hdim
  let l := hs'.eigenvalues hdim
  have he : ∀ i j, hermitian J (e i) (e j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp e.orthonormal
  have hv (i : Fin n) : T (e i) = l i • e i :=
    (hs'.apply_eigenvectorBasis hdim i).trans (action_real J (l i) (e i))
  have hon := real_orthonormal_of_unitary J horth he
  have hcard : Fintype.card (Fin n ⊕ Fin n) = Module.finrank ℝ E := by
    simp [hd,two_mul]
  have hsp := hon.linearIndependent.span_eq_top_of_card_eq_finrank' hcard
  refine ⟨OrthonormalBasis.mk hon hsp.ge,l,?_,?_⟩
  · rw [OrthonormalBasis.coe_mk]
    exact fun _ => rfl
  · rw [OrthonormalBasis.coe_mk]
    rintro (i|i)
    · exact hv i
    · change T (J (e i)) = l i • J (e i)
      rw [hT,hv,map_smul]

end MAKH.Intrinsic
