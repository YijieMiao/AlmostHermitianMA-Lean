module

public import MAKH.IntrinsicVariation
public import MAKH.MovingFrame

@[expose] public section

/-!
# The first and second derivatives of J in a parallel frame

P translates back to the initial point. Q translates forward. Both satisfy
the corresponding ordinary parallel equations. The calculation is local in
one coordinate chart, along the actual central geodesic of Moving.GeodesicFamily.
-/

noncomputable section

set_option maxHeartbeats 480000

namespace MAKH.Transport

open Set ContinuousLinearMap Chart

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {Γ : E → E →L[ℝ] E →L[ℝ] E} {J : E → E →L[ℝ] E}
  {P Q : ℝ → E →L[ℝ] E} {γ v : ℝ → E} {t : ℝ}

/-- The tensor ∇J in the chart. -/
def covariantJ (Γ : E → E →L[ℝ] E →L[ℝ] E) (J : E → E →L[ℝ] E)
    (x : E) := covJMap (Γ x) J x

def parallelJ (J : E → E →L[ℝ] E) (P Q : ℝ → E →L[ℝ] E)
    (γ : ℝ → E) (t : ℝ) := ((P t).comp (J (γ t))).comp (Q t)

def parallelD (Γ : E → E →L[ℝ] E →L[ℝ] E) (J : E → E →L[ℝ] E)
    (P Q : ℝ → E →L[ℝ] E) (γ v : ℝ → E) (t : ℝ) :=
  ((P t).comp (covariantJ Γ J (γ t) (v t))).comp (Q t)

/-- Quadratic expression obtained by differentiating the first derivative. -/
def secondJ (Γ : E → E →L[ℝ] E →L[ℝ] E) (J : E → E →L[ℝ] E)
    (x w : E) : E →L[ℝ] E :=
  let K := covariantJ Γ J x
  let G := Γ x w
  G.comp (K w) + fderiv ℝ (covariantJ Γ J) x w w - K (G w) - (K w).comp G

def parallelDD (Γ : E → E →L[ℝ] E →L[ℝ] E) (J : E → E →L[ℝ] E)
    (P Q : ℝ → E →L[ℝ] E) (γ v : ℝ → E) (t : ℝ) :=
  ((P t).comp (secondJ Γ J (γ t) (v t))).comp (Q t)

theorem parallel_derivative (hγ : HasDerivAt γ (v t) t) (hJ : DifferentiableAt ℝ J (γ t))
    (hp : HasDerivAt P ((P t).comp (Γ (γ t) (v t))) t)
    (hq : HasDerivAt Q (-((Γ (γ t) (v t)).comp (Q t))) t) :
    HasDerivAt (parallelJ J P Q γ) (parallelD Γ J P Q γ v t) t := by
  have h := hJ.hasFDerivAt.comp_hasDerivAt t hγ
  refine ((hp.clm_comp h).clm_comp hq).congr_deriv ?_
  apply ContinuousLinearMap.ext
  intro X
  simp [parallelD, covariantJ, covJMap]
  abel

theorem parallel_second_derivative (hγ : HasDerivAt γ (v t) t)
    (hv : HasDerivAt v (-(Γ (γ t) (v t) (v t))) t)
    (hd : DifferentiableAt ℝ (covariantJ Γ J) (γ t))
    (hp : HasDerivAt P ((P t).comp (Γ (γ t) (v t))) t)
    (hq : HasDerivAt Q (-((Γ (γ t) (v t)).comp (Q t))) t) :
    HasDerivAt (parallelD Γ J P Q γ v) (parallelDD Γ J P Q γ v t) t := by
  have h1 : HasDerivAt (fun s ↦ covariantJ Γ J (γ s)) (fderiv ℝ (covariantJ Γ J) (γ t) (v t)) t :=
    HasFDerivAt.comp_hasDerivAt (f := γ) (l := covariantJ Γ J) t hd.hasFDerivAt hγ
  have h := h1.clm_apply hv
  refine ((hp.clm_comp h).clm_comp hq).congr_deriv ?_
  apply ContinuousLinearMap.ext
  intro X
  simp [parallelDD, secondJ]
  abel

theorem secondJ_bound {x w : E} {M : ℝ} (hg : ‖Γ x‖ ≤ M)
    (hk : ‖covariantJ Γ J x‖ ≤ M) (hd : ∀ Y, ‖fderiv ℝ (covariantJ Γ J) x Y‖ ≤ M * ‖Y‖) :
    ‖secondJ Γ J x w‖ ≤ (3 * M ^ 2 + M) * ‖w‖ ^ 2 := by
  have hM := (norm_nonneg (Γ x)).trans hg
  let K := covariantJ Γ J x
  let G := Γ x w
  let L := fderiv ℝ (covariantJ Γ J) x w
  have hG : ‖G‖ ≤ M * ‖w‖ :=
    ((Γ x).le_opNorm w).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have hK : ‖K w‖ ≤ M * ‖w‖ := (K.le_opNorm w).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  have hL : ‖L‖ ≤ M * ‖w‖ :=
    hd w
  have h₁ := (G.opNorm_comp_le (K w)).trans (mul_le_mul hG hK (norm_nonneg _)
    (mul_nonneg hM (norm_nonneg _)))
  have h₂ := (L.le_opNorm w).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hgw := (G.le_opNorm w).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
  have h₃ := (K.le_opNorm (G w)).trans (mul_le_mul hk hgw (norm_nonneg _) hM)
  have h₄ := ((K w).opNorm_comp_le G).trans (mul_le_mul hK hG (norm_nonneg _)
    (mul_nonneg hM (norm_nonneg _)))
  have h₅ := (norm_add_le (G.comp (K w)) (L w)).trans (add_le_add h₁ h₂)
  have h₆ := (norm_sub_le (G.comp (K w) + L w) (K (G w))).trans (add_le_add h₅ h₃)
  exact ((norm_sub_le ((G.comp (K w) + L w) - K (G w)) ((K w).comp G)).trans (add_le_add h₆ h₄)).trans_eq (by ring)

theorem parallel_bounds {M r : ℝ}
    (hg : ‖Γ (γ t)‖ ≤ M) (hk : ‖covariantJ Γ J (γ t)‖ ≤ M)
    (hd : ∀ Y, ‖fderiv ℝ (covariantJ Γ J) (γ t) Y‖ ≤ M * ‖Y‖)
    (hp : ‖P t‖ ≤ M) (hq : ‖Q t‖ ≤ M) (hv : ‖v t‖ ≤ r) :
    ‖parallelD Γ J P Q γ v t‖ ≤ M ^ 3 * r ∧
    ‖parallelDD Γ J P Q γ v t‖ ≤ (M ^ 2 * (3 * M ^ 2 + M)) * r ^ 2 := by
  have hM := (norm_nonneg (P t)).trans hp
  have aux {B : E →L[ℝ] E} {a : ℝ} (hb : ‖B‖ ≤ a) :
      ‖((P t).comp B).comp (Q t)‖ ≤ M * a * M := by
    have hpb := ((P t).opNorm_comp_le B).trans (mul_le_mul hp hb (norm_nonneg _) hM)
    exact (opNorm_comp_le ((P t).comp B) (Q t)).trans (mul_le_mul hpb hq (norm_nonneg _)
      ((norm_nonneg ((P t).comp B)).trans hpb))
  have h₁ := ((covariantJ Γ J (γ t)).le_opNorm (v t)).trans
    (mul_le_mul hk hv (norm_nonneg _) hM)
  have h₂ := (secondJ_bound (w := v t) hg hk hd).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) (by positivity))
  exact ⟨(aux h₁).trans_eq (by ring), (aux h₂).trans_eq (by ring)⟩

variable {F G : ℝ × U → E}

/-- In a chart along a geodesic, the forward parallel translation Q(1)
corrected by W intertwines the almost complex structures exactly. The first
term in the correction is linear in initial velocity and the error is quadratic. -/
theorem corrected_parallel_endpoint [FiniteDimensional ℝ E] {M r : ℝ}
    (hg : Moving.GeodesicFamily Γ F G) (hp : Moving.InverseFrame Γ F G P)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Q (-((Γ (F (t,0)) (G (t,0))).comp (Q t))) t)
    (hinv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X, Q t (P t X) = X)
    (hj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X, J (F (t,0)) (J (F (t,0)) X) = -X)
    (horth : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X, ‖P t (J (F (t,0)) X)‖ = ‖P t X‖)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ J (F (t,0)))
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (covariantJ Γ J) (F (t,0)))
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1,
       ‖Γ (F (t,0))‖ ≤ M ∧ ‖covariantJ Γ J (F (t,0))‖ ≤ M ∧
       (∀ Y, ‖fderiv ℝ (covariantJ Γ J) (F (t,0)) Y‖ ≤ M * ‖Y‖) ∧
       ‖P t‖ ≤ M ∧ ‖Q t‖ ≤ M ∧ ‖G (t,0)‖ ≤ r)
    (hsmall : M ^ 3 * r ≤ 1) :
    ∃ W : E ≃ₗᵢ[ℝ] E, (∀ X, J (F (1,0)) (Q 1 (W X)) = Q 1 (W (J (F (0,0)) X))) ∧
      ‖W.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤
        M ^ 3 * r / 2 ∧
      ‖W.toContinuousLinearEquiv.toContinuousLinearMap -
        (ContinuousLinearMap.id ℝ E +
          R (J (F (0,0))) (covariantJ Γ J (F (0,0))) (G (0,0)))‖ ≤
        (M ^ 2 * (3 * M ^ 2 + M) / 2 + 3 * (M ^ 3) ^ 2 / 4) * r ^ 2 := by
  let γ := fun t : ℝ ↦ F (t,0)
  let v := fun t : ℝ ↦ G (t,0)
  have hback (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (X : E) : P t (Q t X) = X := by
    have hsur : Function.Surjective (P t) := LinearMap.surjective_of_injective
      (f := (P t).toLinearMap) (Function.LeftInverse.injective (g := Q t) (hinv t ht))
    obtain ⟨Y,rfl⟩ := hsur X
    rw [hinv t ht]
  have hγ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt γ (v t) t := by
    have hh := ((hg t ht).1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : U)))
    rw [(hg t ht).2.2.1.self_of_nhds] at hh
    exact hh
  have hv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt v (-(Γ (γ t) (v t) (v t))) t := by
    have hh := ((hg t ht).2.1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : U)))
    rw [(hg t ht).2.2.2.self_of_nhds] at hh
    exact hh
  have hJJ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (X : E) :
      parallelJ J P Q γ t (parallelJ J P Q γ t X) = -X := by
    simp only [parallelJ, comp_apply, hinv t ht, hj t ht, map_neg, hback t ht, γ]
  have ho (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (X : E) :
      ‖parallelJ J P Q γ t X‖ = ‖X‖ := by
    simp only [parallelJ, comp_apply, horth t ht, hback t ht, γ]
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖parallelD Γ J P Q γ v t‖ ≤ M ^ 3 * r ∧
      ‖parallelDD Γ J P Q γ v t‖ ≤ (M ^ 2 * (3 * M ^ 2 + M)) * r ^ 2 := by
    obtain ⟨hg',hk,hd,hp',hq',hv'⟩ := hbound t ht
    exact parallel_bounds hg' hk hd hp' hq' hv'
  obtain ⟨W,hW,h1,h2⟩ := unitary_endpoint (J := parallelJ J P Q γ)
    (D := parallelD Γ J P Q γ v) (DD := parallelDD Γ J P Q γ v)
    (M := M ^ 3) (K := M ^ 2 * (3 * M ^ 2 + M)) (r := r)
    (fun t ht ↦ (parallel_derivative (hγ t ht) (hJ t ht) (hp.2 t ht) (hq t ht)).hasDerivWithinAt)
    hJJ ho
    (fun t ht ↦ (parallel_second_derivative (hγ t ht) (hv t ht) (hK t ht)
      (hp.2 t ht) (hq t ht)).hasDerivWithinAt)
    (fun t ht ↦ (hb t ht).1) (fun t ht ↦ (hb t ht).2) hsmall
  have hq0 : Q 0 = ContinuousLinearMap.id ℝ E := by
    ext X
    simpa only [hp.1, id_apply] using hinv 0 (left_mem_Icc.mpr zero_le_one) X
  have h0 : parallelJ J P Q γ 0 = J (F (0,0)) := by
    ext X
    simp [parallelJ, γ, hp.1, hq0]
  have hd0 : parallelD Γ J P Q γ v 0 = covariantJ Γ J (F (0,0)) (G (0,0)) := by
    ext X
    simp [parallelD, γ, v, hp.1, hq0]
  rw [h0, hd0] at h2
  refine ⟨W,fun X ↦ ?_, h1, h2⟩
  have h := congrArg (Q 1) (hW X)
  rw [h0] at h
  simpa only [parallelJ, comp_apply, hinv 1 (right_mem_Icc.mpr zero_le_one), γ] using h

end MAKH.Transport
