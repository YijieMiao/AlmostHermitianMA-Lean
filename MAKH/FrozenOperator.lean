module

public import MAKH.FrozenFrame

@[expose] public section

open Matrix Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace MAKH.Frozen

variable {d ι : Type*} [Fintype d] [Fintype ι] [DecidableEq ι]
variable {κ η : ℝ}

/-- MA L1769–1772. The formula extends to all real matrices, in particular
to the full real symmetric space. W consists of the columns e_j − i J e_j. -/
noncomputable def op (κ : ℝ) (E : Matrix ι ι ℂ) (W : Matrix d ι ℂ)
    (N : Matrix d d ℝ) : ℝ :=
  extend κ (E + project W N)

theorem op_exact (hκ : 0 < κ) (h₁ : κ ≤ 1) (E : Matrix ι ι ℂ) (W : Matrix d ι ℂ)
    {N : Matrix d d ℝ} (h : E + project W N ∈ window ι κ) :
    op κ E W N = Real.log (E + project W N).det.re :=
  extend_exact hκ h₁ h

theorem op_concave (hκ : 0 < κ) (h₁ : κ ≤ 1) (E : Matrix ι ι ℂ) (W : Matrix d ι ℂ) :
    ConcaveOn ℝ univ (op κ E W) := by
  refine ⟨convex_univ, ?_⟩
  intro A _ B _ a b ha hb hab
  have h := (extend_concave hκ h₁).2 (mem_univ (E + project W A))
    (mem_univ (E + project W B)) ha hb hab
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul] at h
  unfold op
  rw [map_add, map_smul, map_smul]
  exact h

theorem op_continuous (hκ : 0 < κ) (h₁ : κ ≤ 1) (E : Matrix ι ι ℂ) (W : Matrix d ι ℂ) :
    Continuous (op κ E W) := by
  have hL : LipschitzWith ⟨Fintype.card ι * κ⁻¹, mul_nonneg (Nat.cast_nonneg _)
      (inv_pos.mpr hκ).le⟩ (extend κ : Matrix ι ι ℂ → ℝ) := by
    apply LipschitzWith.of_dist_le_mul
    intro A B
    rw [Real.dist_eq, dist_eq_norm]
    exact extend_lipschitz hκ h₁ A B
  exact hL.continuous.comp ((project W).continuous.const_add E)

variable [DecidableEq d]

/-- MA L1795–1799. The dimension and κ are the sole constants in the
dependence estimate, prior to inserting the chart coefficient bounds. -/
theorem op_variation (hκ : 0 < κ) (h₁ : κ ≤ 1) (E D : Matrix ι ι ℂ)
    (W V : Matrix d ι ℂ) (N : Matrix d d ℝ) :
    |op κ E W N - op κ D V N| ≤ Fintype.card ι * κ⁻¹ *
      (‖E - D‖ + ‖project W - project V‖ * ‖N‖) := by
  refine (extend_lipschitz hκ h₁ (E + project W N) (D + project V N)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (inv_pos.mpr hκ).le)
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((project W - project V).le_opNorm N))


/-- Actual uniform ellipticity constants for real positive semidefinite increments. -/
theorem op_elliptic (hκ : 0 < κ) (h₁ : κ ≤ 1) (E : Matrix ι ι ℂ) {W : Matrix d ι ℂ}
    (hw : (gram W).map Complex.ofReal ∈ window d η) (P : Matrix d d ℝ)
    {N : Matrix d d ℝ} (hN : N.PosSemidef) :
    κ * (η/2) * N.trace ≤ op κ E W (P+N) - op κ E W P ∧
      op κ E W (P+N) - op κ E W P ≤ κ⁻¹ * (η⁻¹/2) * N.trace := by
  obtain ⟨hl,hu⟩ := extend_elliptic hκ h₁ (E + project W P) (project_nonneg W hN)
  obtain ⟨ha,hb⟩ := project_trace_bounds hw hN
  unfold op
  rw [map_add, ← add_assoc, mul_assoc, mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left ha hκ.le).trans hl,
    hu.trans (mul_le_mul_of_nonneg_left hb (inv_pos.mpr hκ).le)⟩

/-- MA L1732–1781. The constants precede the choice of E, centre and input matrix.
The solution is only required to be positive with determinant and trace bounds
for the agreement claim. The concavity and ellipticity estimates are global. -/
theorem uniform_extension {X : Type*} [TopologicalSpace X] {S : Set X}
    (hs : IsCompact S) (hne : S.Nonempty) (W : X → Matrix d ι ℂ) (hw : ContinuousOn W S)
    (hi : ∀ x ∈ S, Function.Injective (fun v => v ᵥ* frame (W x)))
    {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ∃ κ l L : ℝ, 0 < κ ∧ κ < 1 ∧ 0 < l ∧ 0 < L ∧
      ∀ x ∈ S, ∀ E : Matrix ι ι ℂ,
        let F := op κ E (W x)
        ConcaveOn ℝ univ F ∧ Continuous F ∧
        (∀ P N : Matrix d d ℝ, N.PosSemidef →
          l * N.trace ≤ F (P+N) - F P ∧ F (P+N) - F P ≤ L * N.trace) ∧
        (∀ N : Matrix d d ℝ, let A := E + project (W x) N
          A.PosDef → c ≤ A.det.re → A.trace.re ≤ T → F N = Real.log A.det.re) := by
  obtain ⟨κ,hκ,h₁,hK⟩ := uniform_ellipticity (ι := ι) hc hT
  obtain ⟨η,hη,_,hG⟩ := compact_frame_window hs hne W hw hi
  refine ⟨κ,κ * (η/2),κ⁻¹ * (η⁻¹/2),hκ,h₁,mul_pos hκ (half_pos hη),
    mul_pos (inv_pos.mpr hκ) (half_pos (inv_pos.mpr hη)),?_⟩
  intro x hx E F
  exact ⟨op_concave hκ h₁.le E (W x), op_continuous hκ h₁.le E (W x),
    fun P N hN => op_elliptic hκ h₁.le E (hG x hx) P hN,
    fun N hA hd ht => op_exact hκ h₁.le E _ (hK _ hA hd ht)⟩

/-- MA L1819–1824. Existence and the quantitative size of the initial scalar
Hessian. For d = ι ⊕ ι the denominator is exactly 2n times ellipticity. -/
theorem initial_scalar [Nonempty d] (hκ : 0 < κ) (h₁ : κ ≤ 1) (hη : 0 < η)
    (E : Matrix ι ι ℂ) {W : Matrix d ι ℂ} (hw : (gram W).map Complex.ofReal ∈ window d η)
    (f₀ : ℝ) :
    ∃ t : ℝ, op κ E W (t • 1) = f₀ ∧
      |t| ≤ |f₀ - op κ E W 0| / (Fintype.card d * (κ * (η/2))) := by
  let F := op κ E W
  let l := κ * (η/2)
  let b := (Fintype.card d : ℝ) * l
  have hb : 0 < b := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (mul_pos hκ (half_pos hη))
  let a := |f₀ - F 0| / b
  have ha : 0 ≤ a := div_nonneg (abs_nonneg _) hb.le
  let B := a • (1 : Matrix d d ℝ)
  have hB : B.PosSemidef := Matrix.PosSemidef.one.smul ha
  have ht : l * B.trace = |f₀ - F 0| := by
    rw [show B = a • (1 : Matrix d d ℝ) from rfl, trace_smul, trace_one, smul_eq_mul,
      mul_left_comm, mul_comm l, show _ = a * b from rfl]
    exact div_mul_cancel₀ _ hb.ne'
  have hL : F (-B) ≤ f₀ := by
    have h : l * B.trace ≤ F (-B+B) - F (-B) := (op_elliptic hκ h₁ E hw (-B) hB).1
    rw [neg_add_cancel,ht] at h
    linarith only [h, neg_le_abs (f₀ - F 0)]
  have hU : f₀ ≤ F B := by
    have h : l * B.trace ≤ F (0+B) - F 0 := (op_elliptic hκ h₁ E hw 0 hB).1
    rw [zero_add,ht] at h
    linarith only [h, le_abs_self (f₀ - F 0)]
  have hcont : Continuous (fun t : ℝ => F (t • (1 : Matrix d d ℝ))) :=
    (op_continuous hκ h₁ E W).comp (continuous_id.smul continuous_const)
  obtain ⟨t,hmem,he⟩ := intermediate_value_Icc (neg_le_self ha) hcont.continuousOn
    (show f₀ ∈ Icc (F ((-a) • (1 : Matrix d d ℝ))) (F B) by rw [neg_smul]; exact ⟨hL,hU⟩)
  exact ⟨t,he,abs_le.mpr hmem⟩

omit [DecidableEq d] in
/-- The intercept is bounded solely by the ellipticity window and E, so
the scalar choice does not depend on the unknown Hessian. -/
theorem op_zero_bound (hκ : 0 < κ) (h₁ : κ ≤ 1) (E : Matrix ι ι ℂ) (W : Matrix d ι ℂ) :
    |op κ E W 0| ≤ Fintype.card ι * κ⁻¹ * ‖E - 1‖ := by
  have he := extend_lipschitz hκ h₁ E 1
  rw [extend_exact hκ h₁ (window_one hκ h₁), det_one, Complex.one_re, Real.log_one,
    sub_zero] at he
  simpa only [op, map_zero, add_zero] using he

end MAKH.Frozen
