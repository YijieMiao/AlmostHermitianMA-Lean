module

public import MAKH.TwoPointRotate

@[expose] public section

/-!
# Quantitative matching of adapted bases with one prescribed real member
-/

noncomputable section
open Module
open scoped RealInnerProductSpace
namespace MAKH.TwoPoint
open MAKH.Intrinsic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- Prescribe the real vector in any chosen slot of an adapted real basis. -/
theorem adapted_at [FiniteDimensional ℝ E] (hd : finrank ℝ E = 2*n)
    (J : E →L[ℝ] E) (hJJ : ∀ x, J (J x) = -x) (horth : ∀ x, ‖J x‖ = ‖x‖)
    (i : Fin n) (e : E) (he : ‖e‖ = 1) :
    ∃ b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E, b (.inl i) = e ∧
      ∀ j, b (.inr j) = J (b (.inl j)) := by
  have hh : ∃ a : Fin n → E, a i = e ∧ ∀ i j,
      hermitian J (a i) (a j) = if i = j then 1 else 0 := by
    let inst := complexInner J hJJ horth
    have ht : IsScalarTower ℝ ℂ E := scalarTower J hJJ
    have hfin : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
    have hdim : finrank ℂ E = Fintype.card (Fin n) := by
      have hx : finrank ℝ E = 2 * finrank ℂ E := complex_dimension J hJJ
      rw [Fintype.card_fin]
      omega
    have hon : Orthonormal ℂ (({i} : Set (Fin n)).domRestrict (fun _ ↦ e)) :=
      orthonormal_subsingleton_iff.mpr (fun _ ↦ he)
    obtain ⟨a,ha⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hdim hon
    exact ⟨a,ha i (by simp),orthonormal_iff_ite.mp a.orthonormal⟩
  obtain ⟨a,ha,h⟩ := hh
  have ho := real_orthonormal_of_unitary J horth h
  have hcard : Fintype.card (Fin n ⊕ Fin n) = finrank ℝ E := by simp [hd,two_mul]
  have hsp := ho.linearIndependent.span_eq_top_of_card_eq_finrank' hcard
  refine ⟨OrthonormalBasis.mk ho hsp.ge,?_,fun j ↦ ?_⟩
  · rw [OrthonormalBasis.coe_mk]; exact ha
  · rw [OrthonormalBasis.coe_mk]; rfl

variable {J : E →L[ℝ] E} {K : F →L[ℝ] F}
  {δ A : ℝ} {b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E}
  {U T : E ≃ₗᵢ[ℝ] F}

private theorem match_one (hKK : ∀ y, K (K y) = -y) (ho : ∀ y, ‖K y‖ = ‖y‖)
    (hb : ∀ j, b (.inr j) = J (b (.inl j)))
    (hδ : ∀ x, ‖x‖ ≤ 1 → ‖U.symm (K (U x)) - J x‖ ≤ δ)
    (hA : ∀ x, ‖x‖ ≤ 1 → ‖T x - U x‖ ≤ A)
    {s : Finset (Fin n)} (i : Fin n) (hi : i ∉ s)
    (hs : ∀ j ∈ s, T (b (.inr j)) = K (T (b (.inl j)))) :
    ∃ T' : E ≃ₗᵢ[ℝ] F, (∀ x, ‖x‖ ≤ 1 → ‖T' x - U x‖ ≤ 9*A + 4*δ) ∧
      (∀ j ∈ insert i s, T' (b (.inl j)) = T (b (.inl j))) ∧
      ∀ j ∈ insert i s, T' (b (.inr j)) = K (T' (b (.inl j))) := by
  let a := b (Sum.inl i)
  let c := b (Sum.inr i)
  have ha : ‖a‖ = 1 := b.orthonormal.1 _
  have hc : ‖c‖ = 1 := b.orthonormal.1 _
  have h₁ : ‖T c‖ = 1 := (T.norm_map c).trans hc
  have h₂ : ‖K (T a)‖ = 1 := (ho _).trans ((T.norm_map a).trans ha)
  have h₃ : ‖T c - K (T a)‖ ≤ 2*A+δ := by
    have h : ‖U c - K (U a)‖ ≤ δ := by
      rw [norm_sub_rev,← U.symm.norm_map, map_sub,U.symm_apply_apply,show c = J a from hb i]
      exact hδ _ ha.le
    have h' : ‖K (U a) - K (T a)‖ ≤ A := by
      rw [← map_sub,ho,norm_sub_rev]
      exact hA _ ha.le
    refine (norm_sub_le_norm_sub_add_norm_sub _ (U c) _).trans ?_
    linarith [hA c hc.le,norm_sub_le_norm_sub_add_norm_sub (U c) (K (U a)) (K (T a))]
  obtain ⟨R,hR,hfix,hclose⟩ := rotate_unit h₁ h₂
  have hfirst (j : Fin n) (hj : j ∈ insert i s) :
      R (T (b (.inl j))) = T (b (.inl j)) := by
    apply hfix
    · rw [T.inner_map_map]
      exact b.orthonormal.2 (by simp : (Sum.inr i : Fin n ⊕ Fin n) ≠ Sum.inl j)
    · rcases Finset.mem_insert.mp hj with rfl|h
      · exact inner_J_self K hKK ho _
      · rw [inner_J_skew K hKK ho,← hs j h,T.inner_map_map]
        exact neg_eq_zero.mpr (b.orthonormal.2 (by simp : (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inr j))
  refine ⟨T.trans R,?_,hfirst,?_⟩
  · intro x hx
    change ‖R (T x) - U x‖ ≤ _
    apply (norm_sub_le_norm_sub_add_norm_sub _ (T x) _).trans
    linarith [hclose (T x) ((T.norm_map x).le.trans hx),hA x hx]
  · intro j hj
    change R (T (b (.inr j))) = K (R (T (b (.inl j))))
    rw [hfirst j hj]
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact hR
    · have hij : i ≠ j := fun he ↦ hi (he.symm ▸ h)
      rw [← hs j h]
      apply hfix
      · rw [T.inner_map_map]
        exact b.orthonormal.2 (by simpa using hij : (Sum.inr i : Fin n ⊕ Fin n) ≠ Sum.inr j)
      · rw [hs j h,inner_J_J K ho,T.inner_map_map]
        exact b.orthonormal.2 (by simpa using hij : (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inl j)

/-- The new isometry fixes the image of the selected vector and is
complex-linear in the supplied basis. No smallness assumption on δ. -/
theorem match_basis (hKK : ∀ y, K (K y) = -y) (ho : ∀ y, ‖K y‖ = ‖y‖)
    (hb : ∀ j, b (.inr j) = J (b (.inl j))) (i : Fin n)
    (hd : 0 ≤ δ) (hδ : ∀ x, ‖x‖ ≤ 1 → ‖U.symm (K (U x)) - J x‖ ≤ δ) :
    ∃ T : E ≃ₗᵢ[ℝ] F, T (b (.inl i)) = U (b (.inl i)) ∧
      (∀ j, T (b (.inr j)) = K (T (b (.inl j)))) ∧
      ∀ x, ‖x‖ ≤ 1 → ‖T x - U x‖ ≤ 13^(n+1)*δ := by
  have h (s : Finset (Fin n)) : ∃ T : E ≃ₗᵢ[ℝ] F,
      T (b (.inl i)) = U (b (.inl i)) ∧
      (∀ j ∈ insert i s, T (b (.inr j)) = K (T (b (.inl j)))) ∧
      ∀ x, ‖x‖ ≤ 1 → ‖T x - U x‖ ≤ 13^(s.card+1)*δ := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨T,hT,hf,ht⟩ := match_one hKK ho hb hδ
        (T := U) (A := 0) (fun _ _ ↦ by simp) (s := ∅) i (by simp) (by simp)
      refine ⟨T,hf i (by simp),ht,fun x hx ↦ (hT x hx).trans ?_⟩
      simp only [Finset.card_empty,Nat.zero_add,pow_one]
      linarith
    | @insert j s hj ih =>
      obtain ⟨T,hT,ht,hbnd⟩ := ih
      have hstep : 9*(13^(s.card+1)*δ)+4*δ ≤ 13^((insert j s).card+1)*δ := by
        have hp : δ ≤ 13^(s.card+1)*δ :=
          le_mul_of_one_le_left hd (one_le_pow₀ (by norm_num))
        rw [Finset.card_insert_of_notMem hj,pow_succ (13:ℝ) (s.card+1)]
        linarith
      by_cases hij : j = i
      · subst j
        refine ⟨T,hT,by simpa using ht,fun x hx ↦ (hbnd x hx).trans ?_⟩
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
          (by rw [Finset.card_insert_of_notMem hj]; omega)) hd
      obtain ⟨T',hb',hf,hk⟩ := match_one hKK ho hb hδ hbnd j (by simp [hj,hij]) ht
      exact ⟨T',(hf i (by simp)).trans hT,by rw [Finset.insert_comm]; exact hk,
        fun x hx ↦ (hb' x hx).trans hstep⟩
  obtain ⟨T,hT,ht,hbnd⟩ := h Finset.univ
  exact ⟨T,hT,fun j ↦ ht j (by simp),by simpa using hbnd⟩

end MAKH.TwoPoint
