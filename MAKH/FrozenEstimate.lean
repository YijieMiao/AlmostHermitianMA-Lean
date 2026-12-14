module

public import MAKH.FrozenOperator

@[expose] public section

open Matrix Set Metric
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace MAKH.Frozen

variable {d ι : Type*} [Fintype d] [Fintype ι] [DecidableEq ι] [DecidableEq d]
variable {κ η : ℝ}

/-- Complexification as a real continuous linear map with a dimension-only norm. -/
noncomputable def complexify (d : Type*) [Fintype d] :
    Matrix d d ℝ →L[ℝ] Matrix d d ℂ :=
  Complex.ofRealCLM.toLinearMap.mapMatrix.toContinuousLinearMap

private theorem sandwich_bound (W V : Matrix d ι ℂ) (M : Matrix d d ℂ) :
    ‖Wᴴ * M * V‖ ≤ ‖W‖ * ‖M‖ * ‖V‖ := by
  refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  simpa only [Matrix.l2_opNorm_conjTranspose] using Matrix.l2_opNorm_mul Wᴴ M

/-- MA L1752. Lipschitz control of the projection follows from that of the frame. -/
theorem project_lipschitz (W V : Matrix d ι ℂ) :
    ‖project W - project V‖ ≤ (‖W‖ + ‖V‖) / 2 * ‖complexify d‖ * ‖W - V‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro N
  let M := complexify d N
  have he : (project W - project V) N =
      (1/2:ℝ) • ((W-V)ᴴ * M * W + Vᴴ * M * (W-V)) := by
    change (1/2:ℝ) • (Wᴴ * M * W) - (1/2:ℝ) • (Vᴴ * M * V) = _
    rw [← smul_sub, conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub,
      sub_add_sub_cancel]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  calc
    _ ≤ 1/2 * (‖W-V‖ * ‖M‖ * ‖W‖ + ‖V‖ * ‖M‖ * ‖W-V‖) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add (sandwich_bound _ _ _) (sandwich_bound _ _ _))) (by norm_num)
    _ = (‖W‖ + ‖V‖) / 2 * ‖M‖ * ‖W-V‖ := by ring
    _ ≤ (‖W‖ + ‖V‖) / 2 * (‖complexify d‖ * ‖N‖) * ‖W-V‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((complexify d).le_opNorm N) (by positivity)) (norm_nonneg _)
    _ = _ := by ring

/-- MA L1749–1763. Quantitative bound for the affine first-order term.
Only the difference of the gradients needs the factor 1 + H. -/
theorem affine_coefficient {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (L L₀ : U →L[ℝ] Matrix ι ι ℂ) (g g₀ : U) {C K H r : ℝ}
    (hH : 0 ≤ H) (hr : 0 ≤ r) (hL : ‖L‖ ≤ C) (hL₀ : ‖L₀‖ ≤ C)
    (hg : ‖g‖ ≤ K) (hl : ‖L - L₀‖ ≤ C * r) (hd : ‖g - g₀‖ ≤ K * (1 + H) * r) :
    ‖(1 : Matrix ι ι ℂ) + L g‖ ≤ 1 + C * K ∧
    ‖(1 : Matrix ι ι ℂ) + L g - (1 + L₀ g₀)‖ ≤ 2 * C * K * (1 + H) * r := by
  have hC := (norm_nonneg _).trans hL
  have hK := (norm_nonneg _).trans hg
  have hI : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [CStarAlgebra.norm_le_iff_le_algebraMap _ zero_le_one Matrix.PosDef.one.posSemidef.nonneg,
      map_one]
  constructor
  · exact (norm_add_le _ _).trans (add_le_add hI
      ((L.le_opNorm g).trans (mul_le_mul hL hg (norm_nonneg _) hC)))
  · have he : L g - L₀ g₀ = (L - L₀) g + L₀ (g - g₀) := by
      change L g - L₀ g₀ = L g - L₀ g + L₀ (g - g₀)
      rw [map_sub, sub_add_sub_cancel]
    rw [add_sub_add_left_eq_sub, he]
    have h1 := ((L - L₀).le_opNorm g).trans (mul_le_mul hl hg
      (norm_nonneg _) (mul_nonneg hC hr))
    have h2 := (L₀.le_opNorm (g-g₀)).trans (mul_le_mul hL₀ hd (norm_nonneg _) hC)
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg hC hK) hH) hr]

/-- MA (4.1). Both constants are fixed before the data, centre, scale and
unknown Hessian norm. Half-line monotonicity of Ω suffices on [0,r₀].
The parameter p is the inverse chart, and G is the background log-volume ratio.
Here H bounds the covariant Hessian and N is the coordinate Hessian field. -/
theorem frozen_defect {X M : Type*} [PseudoMetricSpace X] [PseudoMetricSpace M]
    {c T C : ℝ} (hc : 0 < c) (hT : 0 < T) (hC : 0 < C) :
    ∃ κ K : ℝ, 0 < κ ∧ κ < 1 ∧ 0 < K ∧
    ∀ (x₀ : X) (s H r₀ D b : ℝ) (p : X → M) (F : M → ℝ) (G : X → ℝ) (Ω : ℝ → ℝ)
      (E : X → Matrix ι ι ℂ) (W : X → Matrix d ι ℂ) (N : X → Matrix d d ℝ),
    let A := fun x => E x + project (W x) (N x)
    0 < s → 0 ≤ H → D * s ≤ r₀ → MonotoneOn Ω (Icc 0 r₀) →
    (∀ u v, dist u v ≤ r₀ → |F u - F v| ≤ Ω (dist u v)) →
    (∀ x ∈ ball x₀ s, dist (p x) (p x₀) ≤ D * s) →
    (∀ x ∈ ball x₀ s, |G x - G x₀| ≤ C * dist x x₀) →
    (∀ x ∈ ball x₀ s, ‖E x - E x₀‖ ≤ C * (1 + H) * dist x x₀) →
    (∀ x ∈ ball x₀ s, ‖project (W x) - project (W x₀)‖ ≤ C * dist x x₀) →
    (∀ x ∈ ball x₀ s, ‖N x‖ ≤ C * (1 + H)) →
    (∀ x ∈ ball x₀ s, (A x).PosDef ∧ c ≤ (A x).det.re ∧ (A x).trace.re ≤ T) →
    (∀ x ∈ ball x₀ s, (A x).det.re = Real.exp (F (p x) + b - G x)) →
    (∀ x ∈ ball x₀ s, |op κ (E x₀) (W x₀) (N x) - Real.log (A x₀).det.re| ≤
      Ω (D*s) + K * (1 + H) * s) ∧
    sSup ((fun x => |op κ (E x₀) (W x₀) (N x) - Real.log (A x₀).det.re|) '' ball x₀ s)
      ≤ Ω (D*s) + K * (1 + H) * s := by
  obtain ⟨κ,hκ,h₁,hwindow⟩ := uniform_ellipticity (ι := ι) hc hT
  let L := (Fintype.card ι : ℝ) * κ⁻¹
  have hL : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) (inv_pos.mpr hκ).le
  refine ⟨κ, C + L * (C + C*C), hκ,h₁,add_pos_of_pos_of_nonneg hC
    (mul_nonneg hL (by positivity)),?_⟩
  intro x₀ s H r₀ D b p F G Ω E W N A hs hH hr hm hF hp hG hE hW hN hA he
  suffices hpoint : ∀ x ∈ ball x₀ s, |op κ (E x₀) (W x₀) (N x) - Real.log (A x₀).det.re| ≤
      Ω (D*s) + (C + L * (C + C*C)) * (1 + H) * s by
    refine ⟨hpoint,csSup_le ((nonempty_ball.mpr hs).image _) ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hpoint x hx
  intro x hx
  have hxs := (mem_ball.mp hx).le
  have hnn : 0 ≤ D * s := dist_nonneg.trans (hp x hx)
  have hf := (hF _ _ ((hp x hx).trans hr)).trans
    (hm ⟨dist_nonneg, (hp x hx).trans hr⟩ ⟨hnn, hr⟩ (hp x hx))
  have hlog : |Real.log (A x).det.re - Real.log (A x₀).det.re| ≤ Ω (D*s) + C * s := by
    rw [he x hx, he x₀ (mem_ball_self hs), Real.log_exp, Real.log_exp,
      show F (p x) + b - G x - (F (p x₀) + b - G x₀) =
        F (p x) - F (p x₀) - (G x - G x₀) by ring]
    exact (abs_sub _ _).trans (add_le_add hf
      ((hG x hx).trans (mul_le_mul_of_nonneg_left hxs hC.le)))
  obtain ⟨hpos,hd,ht⟩ := hA x hx
  have hex : op κ (E x) (W x) (N x) = Real.log (A x).det.re :=
    op_exact hκ h₁.le _ _ (hwindow _ hpos hd ht)
  have herr := op_variation hκ h₁.le (E x) (E x₀) (W x) (W x₀) (N x)
  rw [hex, abs_sub_comm] at herr
  have hsum : ‖E x - E x₀‖ + ‖project (W x) - project (W x₀)‖ * ‖N x‖ ≤
      (C + C*C) * (1 + H) * s := by
    refine (add_le_add (hE x hx) (mul_le_mul (hW x hx) (hN x hx)
      (norm_nonneg _) (mul_nonneg hC.le dist_nonneg))).trans ?_
    calc
      _ = (C + C*C) * (1 + H) * dist x x₀ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hxs (by positivity)
  have hres := herr.trans (mul_le_mul_of_nonneg_left hsum hL)
  refine (abs_sub_le _ (Real.log (A x).det.re) _).trans ((add_le_add hres hlog).trans ?_)
  linarith only [mul_nonneg (mul_nonneg hC.le hH) hs.le]


omit [DecidableEq d] in
/-- On the paper's domain the supporting expression is real. In particular,
taking the real parts in the operator does not change the complex trace. -/
theorem support_as_trace {T E : Matrix ι ι ℂ} (hT : T.IsHermitian) (hE : E.IsHermitian)
    (W : Matrix d ι ℂ) {N : Matrix d d ℝ} (hN : N.IsSymm) :
    (T.det.re : ℂ) = T.det ∧
      (support T (E + project W N) : ℂ) =
        (Real.log T.det.re : ℂ) + (T⁻¹ * (E + project W N - T)).trace := by
  constructor
  · rw [hT.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    rfl
  · have hh := (hE.add (project_hermitian W hN)).sub hT
    rw [support,Complex.ofReal_add]
    congr 1
    apply Complex.conj_eq_iff_re.mp
    change star ((T⁻¹ * (E + project W N - T)).trace) = _
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hT.inv.eq,hh.eq,
      Matrix.trace_mul_comm]

end MAKH.Frozen
