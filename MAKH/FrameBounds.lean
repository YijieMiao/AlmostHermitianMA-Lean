module
public import MAKH.FrameSmooth

@[expose] public section
open Set Metric Matrix Bundle MAKH.AH MAKH.Strong MAKH.Intrinsic
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Manifold ContDiff NNReal
noncomputable section
namespace MAKH.Frozen

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype d] [DecidableEq d] [FiniteDimensional ℝ V] {n : ℕ}

/-- Bounded with a Lipschitz bound on a compact chart. -/
def Controlled {Z : Type*} [NormedAddCommGroup Z] (f : V → Z) (U : Set V) (C : ℝ) : Prop :=
  (∀ x ∈ U, ‖f x‖ ≤ C) ∧ ∀ x ∈ U, ∀ y ∈ U, ‖f x - f y‖ ≤ C * dist x y

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
theorem Controlled.mono {Z : Type*} [NormedAddCommGroup Z] {f : V → Z} {U : Set V} {C D : ℝ}
    (h : Controlled f U C) (hc : C ≤ D) : Controlled f U D :=
  ⟨fun x hx => (h.1 x hx).trans hc,fun x hx y hy =>
    (h.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hc dist_nonneg)⟩

theorem controlled_of_smooth {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : V → Z} {x : V} {r : ℝ} (hf : ContDiffOn ℝ ∞ f (closedBall x r)) :
    ∃ C : ℝ, 0 < C ∧ Controlled f (closedBall x r) C := by
  obtain ⟨L,hL⟩ := hf.exists_lipschitzOnWith (by simp) (convex_closedBall x r)
    (isCompact_closedBall _ _)
  obtain ⟨B,hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B (L+1),lt_max_of_lt_right (by positivity),fun y hy => (hB y hy).trans
    (le_max_left _ _),?_⟩
  intro y hy z hz
  rw [← dist_eq_norm]
  exact (hL.dist_le_mul y hy z hz).trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)) dist_nonneg)

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
theorem controlled_projection {W : V → Matrix d (Fin n) ℂ} {U : Set V} {C : ℝ}
    (hc : 0 < C) (hW : Controlled W U C) :
    ∃ D : ℝ, 0 < D ∧ Controlled (fun z => project (W z)) U D := by
  let A := C * ‖complexify d‖
  have ha : 0 ≤ A := by unfold A; positivity
  have h (x y : Matrix d (Fin n) ℂ) (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C) :
      ‖project x - project y‖ ≤ A * ‖x-y‖ := by
    refine (project_lipschitz x y).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (complexify d))) (norm_nonneg _)
  have hzero : project (0 : Matrix d (Fin n) ℂ) = 0 := by
    apply ContinuousLinearMap.ext
    intro N
    change (1/2:ℝ) • ((0 : Matrix d (Fin n) ℂ)ᴴ * (N.map Complex.ofReal) * (0 : Matrix d (Fin n) ℂ)) = 0
    rw [Matrix.mul_zero,smul_zero]
  refine ⟨A*C+1,by positivity,?_⟩
  apply Controlled.mono (C:=A*C) _ (by linarith)
  constructor
  · intro z hz
    have hz' := h _ 0 (hW.1 z hz) (by simpa using hc.le)
    rw [hzero,sub_zero,sub_zero] at hz'
    exact hz'.trans (mul_le_mul_of_nonneg_left (hW.1 z hz) ha)
  intro x hx y hy
  rw [mul_assoc]
  exact (h _ _ (hW.1 x hx) (hW.1 y hy)).trans
    (mul_le_mul_of_nonneg_left (hW.2 x hx y hy) ha)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  {J : EndField V M} {ωg χ : TwoField V M}

omit [IsManifold 𝓘(ℝ,V) ∞ M] in
theorem chart_coefficients (e : OrthonormalBasis d ℝ V) (p : M) (v : Fin n → V)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    {r : ℝ} (htrue : ∀ z ∈ closedBall (chartAt V p p) r,
      z ∈ (extChartAt 𝓘(ℝ,V) p).target ∧
      0 < (entries (inFrame J p z) (inFrameForm χ p z) v).det.re) :
    let U := closedBall (chartAt V p p) r
    let j := inFrame J p
    ∃ C : ℝ, 0 < C ∧
      Controlled (fun z => entries (j z) (inFrameForm ωg p z) v) U C ∧
      Controlled (fun z => driftMatrix (j z) (fderiv ℝ j z) v) U C ∧
      Controlled (fun z => project (columns e (j z) v)) U C ∧
      Controlled (fun z => -Real.log (entries (j z) (inFrameForm χ p z) v).det.re) U C := by
  intro U j
  let Y := (extChartAt 𝓘(ℝ,V) p).target
  have ho : IsOpen Y := by simpa [Y,mfld_simps] using (chartAt V p).open_target
  have hsub : U ⊆ Y := fun z hz => (htrue z hz).1
  have hj (z) (hz : z ∈ U) := ho.contDiffOn_iff.mp (hJ.1 p) (hsub hz)
  have ha : ContDiffOn ℝ ∞ (fun z => entries (j z) (inFrameForm ωg p z) v) U :=
    fun z hz => (smooth_array (smooth_entry (hj z hz)
      (ho.contDiffOn_iff.mp (hw.1 p) (hsub hz)) v)).contDiffWithinAt
  have hb : ContDiffOn ℝ ∞ (fun z => columns e (j z) v) U :=
    fun z hz => (smooth_column e (hj z hz) v).contDiffWithinAt
  have hlog : ContDiffOn ℝ ∞
      (fun z => -Real.log (entries (j z) (inFrameForm χ p z) v).det.re) U :=
    fun z hz => (smooth_log_density (hj z hz) (ho.contDiffOn_iff.mp (hχ.1 p) (hsub hz)) v
      (htrue z hz).2.ne').neg.contDiffWithinAt
  obtain ⟨A,hA,h₁⟩ := controlled_of_smooth ha
  obtain ⟨B,hB,h₂⟩ := controlled_of_smooth ((smooth_drift ho (hJ.1 p) v).mono hsub)
  obtain ⟨W,hW,hw'⟩ := controlled_of_smooth hb
  obtain ⟨D,hD,h₃⟩ := controlled_projection hW hw'
  obtain ⟨G,hG,h₄⟩ := controlled_of_smooth hlog
  exact ⟨A+B+D+G,by positivity,h₁.mono (by linarith),h₂.mono (by linarith),
    h₃.mono (by linarith),h₄.mono (by linarith)⟩

end MAKH.Frozen
