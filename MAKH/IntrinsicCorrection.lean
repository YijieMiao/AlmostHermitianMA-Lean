module

public import MAKH.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.ODE.ExistUnique

@[expose] public section

/-!
# Unitary transport in the Levi–Civita parallel frame

We work on the closed time interval [0,1]. The input J(t) is the almost
complex structure in the parallel frame. D(t) is its ordinary derivative
in that frame. The generator below has sign −½ D J: transport satisfies
U' = generator U. In the paper the coefficient C in U' = -C U is −generator.
-/

noncomputable section

namespace MAKH.Transport

open Set Metric Filter
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def generator (J D : E →L[ℝ] E) : E →L[ℝ] E := (-1/2 : ℝ) • D.comp J

theorem generator_apply (J D : E →L[ℝ] E) (X : E) :
    generator J D X = (-1/2 : ℝ) • D (J X) := rfl

theorem commutator {J D : E →L[ℝ] E} (hj : ∀ X, J (J X) = -X)
    (hd : ∀ X, D (J X) = -J (D X)) (X : E) :
    generator J D (J X) - J (generator J D X) = D X := by
  rw [generator_apply, generator_apply, hj, map_neg, map_smul, hd, map_neg, hj]
  module

theorem generator_skew {J D : E →L[ℝ] E} (hj : ∀ X Y, ⟪J X, Y⟫ = -⟪X, J Y⟫)
    (hs : ∀ X Y, ⟪D X, Y⟫ = -⟪X, D Y⟫) (hd : ∀ X, D (J X) = -J (D X))
    (X Y : E) : ⟪generator J D X, Y⟫ = -⟪X, generator J D Y⟫ := by
  rw [generator_apply, generator_apply, real_inner_smul_left, real_inner_smul_right, hs,
    hj, hd, inner_neg_right]
  ring

variable {J D U : ℝ → E →L[ℝ] E}
  (hJ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt J (D t) (Icc 0 1) t)
  (hj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X, J t (J t X) = -X)
  (ho : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X, ‖J t X‖ = ‖X‖)

include hJ hj in
theorem derivative_anticommutes (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (X : E) :
    D t (J t X) = -J t (D t X) := by
  have h := ((hJ t ht).clm_comp (hJ t ht)).clm_apply (hasDerivWithinAt_const t (Icc 0 1) X)
  have h0 := (hasDerivWithinAt_const t (Icc 0 1) (-X)).congr_of_mem
    (f₁ := fun s ↦ J s (J s X)) (fun s hs ↦ hj s hs X) ht
  have he := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc_zero_one t ht) h h0
  exact eq_neg_of_add_eq_zero_left (by simpa using he)

include hJ hj ho in
theorem derivative_skew (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (X Y : E) :
    ⟪D t X, Y⟫ = -⟪X, D t Y⟫ := by
  have hx := hasDerivWithinAt_const t (Icc (0 : ℝ) 1) X
  have hy := hasDerivWithinAt_const t (Icc (0 : ℝ) 1) Y
  have h₁ := ((hJ t ht).clm_apply hx).inner ℝ hy
  have h₂ := (hx.inner ℝ ((hJ t ht).clm_apply hy)).neg
  have h₂' := h₂.congr_of_mem (f₁ := fun s ↦ ⟪J s X, Y⟫)
    (fun s hs ↦ Intrinsic.inner_J_skew (J s) (hj s hs) (ho s hs) X Y) ht
  simpa using UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc_zero_one t ht) h₁ h₂'

include hJ hj ho in
theorem generator_path_skew (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (X Y : E) :
    ⟪generator (J t) (D t) X, Y⟫ = -⟪X, generator (J t) (D t) Y⟫ :=
  generator_skew (Intrinsic.inner_J_skew (J t) (hj t ht) (ho t ht))
    (derivative_skew hJ hj ho t ht) (derivative_anticommutes hJ hj t ht) X Y

/-- Uniform derivative bounds imply uniform increment bounds on the unit interval. -/
theorem increment {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : ℝ → F} {B : ℝ} (h : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (v t) (Icc 0 1) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖v t‖ ≤ B) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖u t - u 0‖ ≤ B := by
  have hz : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le h hb hz ht
  rw [sub_zero, Real.norm_of_nonneg ht.1] at hm
  exact hm.trans (mul_le_of_le_one_right ((norm_nonneg _).trans (hb 0 hz)) ht.2)

/-- Squared norms of solutions of a skew linear system are constant. -/
theorem transport_norm {A : ℝ → E →L[ℝ] E} {f : ℝ → E}
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X Y, ⟪A t X, Y⟫ = -⟪X, A t Y⟫)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (A t (f t)) (Icc 0 1) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖f t‖ = ‖f 0‖ := by
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun z ↦ ‖f z‖ ^ 2) 0 (Icc 0 1) s := by
    have hh := ha s hs (f s) (f s)
    rw [real_inner_comm (f s)] at hh
    exact (hf s hs).norm_sq.congr_deriv (by linarith only [hh])
  have he := increment (v := fun _ ↦ 0) (B := 0) hd (by simp) t ht
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (sub_eq_zero.mp (norm_le_zero_iff.mp he))

variable (hu : U 0 = ContinuousLinearMap.id ℝ E)
  (hU : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt U
    ((generator (J t) (D t)).comp (U t)) (Icc 0 1) t)

include hJ hj ho hu hU in
theorem unitary_properties (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (X : E) :
    ‖U t X‖ = ‖X‖ ∧ J t (U t X) = U t (J 0 X) := by
  have hd (Y : E) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun r ↦ U r Y) (generator (J s) (D s) (U s Y)) (Icc 0 1) s := by
    simpa using (hU s hs).clm_apply (hasDerivWithinAt_const s (Icc 0 1) Y)
  have hsk := generator_path_skew hJ hj ho
  refine ⟨by simpa [hu] using transport_norm hsk (hd X) t ht, ?_⟩
  let f := fun s ↦ J s (U s X) - U s (J 0 X)
  have hf (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt f (generator (J s) (D s) (f s)) (Icc 0 1) s := by
    refine (((hJ s hs).clm_apply (hd X s hs)).sub (hd (J 0 X) s hs)).congr_deriv ?_
    unfold f
    rw [map_sub, ← commutator (hj s hs) (derivative_anticommutes hJ hj s hs) (U s X)]
    abel
  have hz : ‖f t‖ = 0 := by simpa [f, hu] using transport_norm hsk hf t ht
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- Existence on the full unit interval in a unit ball about the identity.
The coefficient bound 1/2 ensures the Picard iteration remains in that ball. -/
theorem linear_ode [CompleteSpace E] (A : ℝ → E →L[ℝ] E)
    (hc : ContinuousOn A (Icc 0 1)) (hA : ∀ t ∈ Icc (0 : ℝ) 1, ‖A t‖ ≤ 1/2) :
    ∃ U : ℝ → E →L[ℝ] E, U 0 = ContinuousLinearMap.id ℝ E ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt U ((A t).comp (U t)) (Icc 0 1) t := by
  let F := fun t (B : E →L[ℝ] E) ↦ (A t).comp B
  let z : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hp : IsPicardLindelof F z (ContinuousLinearMap.id ℝ E) 1 0 1 1 := by
    constructor
    · intro t ht
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro X _ Y _
      simp only [F, dist_eq_norm, NNReal.coe_one, one_mul]
      have he : (A t).comp X - (A t).comp Y = (A t).comp (X - Y) := by
        ext v
        simp
      rw [he]
      exact ((A t).opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (by linarith only [hA t ht]))
    · intro X _
      exact hc.clm_comp continuousOn_const
    · intro t ht X hX
      have hd : ‖X - ContinuousLinearMap.id ℝ E‖ ≤ 1 := by
        simpa [dist_eq_norm] using mem_closedBall.mp hX
      have hn : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have hx : ‖X‖ ≤ 2 := by
        linarith only [norm_sub_norm_le X (ContinuousLinearMap.id ℝ E), hn, hd]
      exact ((A t).opNorm_comp_le X).trans ((mul_le_mul (hA t ht) hx
        (norm_nonneg _) (by norm_num)).trans (by norm_num))
    · norm_num [z]
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private theorem op_le_one {A : E →L[ℝ] E} (h : ∀ X, ‖A X‖ = ‖X‖) :
    ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun X ↦ by rw [h, one_mul]

theorem generator_norm {K B : E →L[ℝ] E} (hK : ∀ X, ‖K X‖ = ‖X‖) :
    ‖generator K B‖ ≤ ‖B‖ / 2 := by
  rw [generator, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos zero_lt_two]
  have hh := (B.opNorm_comp_le K).trans
    (mul_le_of_le_one_right (norm_nonneg _) (op_le_one hK))
  linarith only [hh]

variable {δ η : ℝ}
  (hδ : ∀ t ∈ Icc (0 : ℝ) 1, ‖D t‖ ≤ δ)
  (hη : ∀ t ∈ Icc (0 : ℝ) 1, ‖D t - D 0‖ ≤ η)

include hJ ho hδ hη in
theorem generator_error (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖generator (J t) (D t) - generator (J 0) (D 0)‖ ≤ (η + δ ^ 2) / 2 := by
  have hz : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hδ₀ := (norm_nonneg _).trans (hδ 0 hz)
  have hη₀ := (norm_nonneg _).trans (hη t ht)
  have he : (D t).comp (J t) - (D 0).comp (J 0) =
      (D t - D 0).comp (J t) + (D 0).comp (J t - J 0) := by
    ext X
    simp
  have h₁ := ((D t - D 0).opNorm_comp_le (J t)).trans (mul_le_mul (hη t ht)
    (op_le_one (ho t ht)) (norm_nonneg _) hη₀)
  have h₂ := ((D 0).opNorm_comp_le (J t - J 0)).trans (mul_le_mul (hδ 0 hz)
    (increment hJ hδ t ht) (norm_nonneg _) hδ₀)
  rw [generator, generator, ← smul_sub, he, norm_smul, Real.norm_eq_abs, abs_div,
    abs_neg, abs_one, abs_of_pos zero_lt_two]
  linarith only [(norm_add_le _ _).trans (add_le_add h₁ h₂)]

include hJ hj ho hu hU hδ in
theorem transport_first (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖U t - ContinuousLinearMap.id ℝ E‖ ≤ δ / 2 := by
  rw [← hu]
  apply increment hU _ t ht
  intro s hs
  have hnorm := op_le_one (A := U s) (fun X ↦ (unitary_properties hJ hj ho hu hU s hs X).1)
  refine ((generator _ _).opNorm_comp_le (U s)).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) hnorm).trans ?_
  exact (generator_norm (ho s hs)).trans (by linarith only [hδ s hs])

include hJ hj ho hu hU hδ hη in
theorem transport_second (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖U t - (ContinuousLinearMap.id ℝ E + t • generator (J 0) (D 0))‖ ≤
      η / 2 + 3 * δ ^ 2 / 4 := by
  let A := fun t ↦ generator (J t) (D t)
  let f := fun s : ℝ ↦ U s - s • A 0
  have hf (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt f ((A s).comp (U s) - A 0) (Icc 0 1) s := by
    simpa only [f, A, one_smul] using!
      (hU s hs).sub (((hasDerivAt_id' s).hasDerivWithinAt).smul_const (A 0))
  have hb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖(A s).comp (U s) - A 0‖ ≤ η / 2 + 3 * δ ^ 2 / 4 := by
    have he : (A s).comp (U s) - A 0 =
        (A s).comp (U s - ContinuousLinearMap.id ℝ E) + (A s - A 0) := by
      ext X
      simp
    have hA : ‖A s‖ ≤ δ / 2 := (generator_norm (ho s hs)).trans
      (by linarith only [hδ s hs])
    have h₁ := ((A s).opNorm_comp_le _).trans (mul_le_mul hA
      (transport_first hJ hj ho hu hU hδ s hs) (norm_nonneg _) ((norm_nonneg _).trans hA))
    have h₂ : ‖A s - A 0‖ ≤ (η + δ ^ 2)/2 := generator_error hJ ho hδ hη s hs
    rw [he]
    linarith only [(norm_add_le _ _).trans (add_le_add h₁ h₂)]
  have h := increment hf hb t ht
  simp only [f, A, hu, zero_smul, sub_zero] at h
  rw [add_comm, ← sub_sub]
  exact h

include hJ hj ho hδ hη in
/-- Construct the transport and prove its first two bounds. -/
theorem exists_unitary_transport [CompleteSpace E] (hc : ContinuousOn D (Icc 0 1))
    (hsmall : δ ≤ 1) :
    ∃ U : ℝ → E →L[ℝ] E, U 0 = ContinuousLinearMap.id ℝ E ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt U ((generator (J t) (D t)).comp (U t)) (Icc 0 1) t ∧
        (∀ X, ‖U t X‖ = ‖X‖ ∧ J t (U t X) = U t (J 0 X)) ∧
        ‖U t - ContinuousLinearMap.id ℝ E‖ ≤ δ / 2 ∧
        ‖U t - (ContinuousLinearMap.id ℝ E + t • generator (J 0) (D 0))‖ ≤
          η / 2 + 3 * δ ^ 2 / 4 := by
  have hJC : ContinuousOn J (Icc 0 1) := fun t ht ↦ (hJ t ht).continuousWithinAt
  have hAC : ContinuousOn (fun t ↦ generator (J t) (D t)) (Icc 0 1) :=
    (continuousOn_const (c := (-1/2 : ℝ))).smul (hc.clm_comp hJC)
  obtain ⟨W, hw, hW⟩ := linear_ode _ hAC (fun t ht ↦
    (generator_norm (ho t ht)).trans (by linarith only [hδ t ht, hsmall]))
  exact ⟨W, hw, fun t ht ↦ ⟨hW t ht, unitary_properties hJ hj ho hw hW t ht,
    transport_first hJ hj ho hw hW hδ t ht, transport_second hJ hj ho hw hW hδ hη t ht⟩⟩

end MAKH.Transport
