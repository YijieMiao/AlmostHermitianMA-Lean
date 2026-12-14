module

public import MAKH.LeviLimit

@[expose] public section

/-!
# Stability of the exterior Monge-Ampère equation under C² limits

We use one adapted frame at each point for the entire sequence. Positivity
is recovered from the *uniform* lower bound before determinant equivalence
is used at the limit. No orthogonality for the auxiliary chart norm is needed.
-/

noncomputable section
open Filter Topology Matrix Module

namespace MAKH.Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {A : ℕ → E →L[ℝ] E →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ}

private theorem complex_limit {f g : ℕ → ℝ} {a b : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun i ↦ (⟨f i, g i⟩ : ℂ)) atTop (𝓝 (⟨a, b⟩ : ℂ)) := by
  simp_rw [Complex.mk_eq_add_mul_I]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hf).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hg).mul_const Complex.I)

/-- Pointwise convergence of two-forms on all pairs implies convergence of
the complex determinant in every fixed frame. -/
theorem frameMatrix_det_limit
    (h : ∀ X Y, Tendsto (fun i ↦ A i X Y) atTop (𝓝 (B X Y)))
    (j : E →L[ℝ] E) (T : E ≃L[ℝ] E) (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) :
    Tendsto (fun i ↦ (frameMatrix j (A i) T e).det) atTop (𝓝 (frameMatrix j B T e).det) := by
  have hm : Tendsto (fun i ↦ frameMatrix j (A i) T e) atTop (𝓝 (frameMatrix j B T e)) := by
    refine tendsto_pi_nhds.mpr fun k ↦ tendsto_pi_nhds.mpr fun l ↦ ?_
    exact complex_limit (h (T (e (.inl k))) (T (frameJ T j (e (.inl l)))))
      (h (T (e (.inl k))) (T (e (.inl l))))
  have hc : Continuous (fun D : Matrix (Fin n) (Fin n) ℂ ↦ D.det) :=
    continuous_id.matrix_det
  exact (hc.tendsto _).comp hm

variable [FiniteDimensional ℝ E]

/-- Passing to the limit in an equality of actual exterior powers. -/
theorem realWedge_limit (hd : finrank ℝ E = 2 * n) (j : E →L[ℝ] E)
    (hjj : ∀ X, j (j X) = -X)
    (ha : ∀ i X Y, A i X Y = -A i Y X) (ht : ∀ i X Y, A i (j X) (j Y) = A i X Y)
    (hb : ∀ X Y, B X Y = -B Y X) (hB : ∀ X Y, B (j X) (j Y) = B X Y)
    (χ : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ X Y, χ X Y = -χ Y X)
    (htχ : ∀ X Y, χ (j X) (j Y) = χ X Y) (hpχ : ∀ X, X ≠ 0 → 0 < χ X (j X))
    (h : ∀ X Y, Tendsto (fun i ↦ A i X Y) atTop (𝓝 (B X Y)))
    (hp : ∀ i X, X ≠ 0 → 0 < A i X (j X)) (hpB : ∀ X, X ≠ 0 → 0 < B X (j X))
    {f : ℕ → ℝ} {c : ℝ} (hc : Tendsto f atTop (𝓝 c))
    (he : ∀ i, realWedge (A i) (ha i) ^ n = f i • realWedge χ hs ^ n) :
    realWedge B hb ^ n = c • realWedge χ hs ^ n := by
  obtain ⟨T, hT⟩ := exists_metric_frame j hjj χ hs htχ hpχ
  obtain ⟨e, he'⟩ := exists_adapted _ (frameJ_sq j hjj T)
    (frameJ_orthogonal j hjj χ hs T hT) hd
  apply (realWedge_equation j hjj B hb hB T e he' hpB χ hs htχ hpχ c).mpr
  have hz := (Complex.continuous_ofReal.continuousAt.tendsto.comp hc).mul_const
    (frameMatrix j χ T e).det
  refine tendsto_nhds_unique_of_eventuallyEq (frameMatrix_det_limit h j T e) hz
    (Eventually.of_forall fun i ↦ ?_)
  exact (realWedge_equation j hjj (A i) (ha i) (ht i) T e he' (hp i) χ hs htχ hpχ
    (f i)).mp (he i)


variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {φ : ℕ → M → ℝ} {ψ : M → ℝ} {x : M}
  {J : M → E → E →L[ℝ] E} {ω χ : M → E →L[ℝ] E →L[ℝ] ℝ}
  {F : ℕ → M → ℝ} {G : M → ℝ} {β : ℕ → ℝ} {b κ : ℝ}

/-- C² convergence at a fixed chart centre is enough to preserve both
uniform ellipticity and the nonlinear equation in MA §4.3. -/
theorem potentialForm_limit (hd : finrank ℝ E = 2 * n)
    (hφ : ∀ i, ContDiffAt ℝ 2 (localPotential E (φ i) x) (chartAt E x x))
    (hψ : ContDiffAt ℝ 2 (localPotential E ψ x) (chartAt E x x))
    (h₁ : Tendsto (fun i ↦ fderiv ℝ (localPotential E (φ i) x) (chartAt E x x)) atTop
      (𝓝 (fderiv ℝ (localPotential E ψ x) (chartAt E x x))))
    (h₂ : Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (localPotential E (φ i) x)) (chartAt E x x)) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (localPotential E ψ x)) (chartAt E x x))))
    (hJ : DifferentiableAt ℝ (J x) (chartAt E x x))
    (hjj : ∀ X, J x (chartAt E x x) (J x (chartAt E x x) X) = -X)
    (hs : ∀ X Y, ω x X Y = -ω x Y X)
    (ht : ∀ X Y, ω x (J x (chartAt E x x) X) (J x (chartAt E x x) Y) = ω x X Y)
    (hp : ∀ X, X ≠ 0 → 0 < ω x X (J x (chartAt E x x) X))
    (hχ : ∀ X Y, χ x X Y = -χ x Y X)
    (htχ : ∀ X Y, χ x (J x (chartAt E x x) X) (J x (chartAt E x x) Y) = χ x X Y)
    (hpχ : ∀ X, X ≠ 0 → 0 < χ x X (J x (chartAt E x x) X))
    (hκ : 0 < κ)
    (hell : ∀ i X, κ * ω x X (J x (chartAt E x x) X) ≤
        potentialForm (φ i) J ω x X (J x (chartAt E x x) X) ∧
      potentialForm (φ i) J ω x X (J x (chartAt E x x) X) ≤
        κ⁻¹ * ω x X (J x (chartAt E x x) X))
    (hF : Tendsto (fun i ↦ F i x) atTop (𝓝 (G x))) (hβ : Tendsto β atTop (𝓝 b))
    (he : ∀ i, realWedge (potentialForm (φ i) J ω x) (potentialForm_skew (φ i) J ω x hs) ^ n =
      Real.exp (F i x + β i) • realWedge (χ x) hχ ^ n) :
    (∀ X, κ * ω x X (J x (chartAt E x x) X) ≤
        potentialForm ψ J ω x X (J x (chartAt E x x) X) ∧
      potentialForm ψ J ω x X (J x (chartAt E x x) X) ≤
        κ⁻¹ * ω x X (J x (chartAt E x x) X)) ∧
    (∀ X, X ≠ 0 → 0 < potentialForm ψ J ω x X (J x (chartAt E x x) X)) ∧
      realWedge (potentialForm ψ J ω x) (potentialForm_skew ψ J ω x hs) ^ n =
        Real.exp (G x + b) • realWedge (χ x) hχ ^ n := by
  have hc (X Y : E) : Tendsto (fun i ↦ potentialForm (φ i) J ω x X Y) atTop
      (𝓝 (potentialForm ψ J ω x X Y)) := by
    simp_rw [potentialForm_apply]
    exact tendsto_const_nhds.add (Chart.complexHessian_limit hφ hψ hJ h₁ h₂ X Y)
  let j := J x (chartAt E x x)
  have hbound (X : E) :
      κ * ω x X (j X) ≤ potentialForm ψ J ω x X (j X) ∧
        potentialForm ψ J ω x X (j X) ≤ κ⁻¹ * ω x X (j X) :=
    ⟨ge_of_tendsto (hc X (j X)) (Eventually.of_forall fun i ↦ (hell i X).1),
      le_of_tendsto (hc X (j X)) (Eventually.of_forall fun i ↦ (hell i X).2)⟩
  have hpos (X : E) (hX : X ≠ 0) : 0 < potentialForm ψ J ω x X (j X) :=
    lt_of_lt_of_le (mul_pos hκ (hp X hX)) (hbound X).1
  refine ⟨hbound, hpos, ?_⟩
  have hi (i : ℕ) (X : E) (hX : X ≠ 0) : 0 < potentialForm (φ i) J ω x X (j X) :=
    lt_of_lt_of_le (mul_pos hκ (hp X hX)) (hell i X).1
  exact realWedge_limit (A := fun i ↦ potentialForm (φ i) J ω x) hd j hjj
    (fun i ↦ potentialForm_skew (φ i) J ω x hs) (fun i ↦ potentialForm_type (φ i) J ω x hjj ht)
    (potentialForm_skew ψ J ω x hs) (potentialForm_type ψ J ω x hjj ht)
    (χ x) hχ htχ hpχ hc hi hpos ((Real.continuous_exp.tendsto _).comp (hF.add hβ)) he

end MAKH.Intrinsic
