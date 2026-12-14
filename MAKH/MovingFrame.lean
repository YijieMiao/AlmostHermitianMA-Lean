module

public import MAKH.Moving
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section

/-!
# Differential of an endpoint map in a chart

In coordinates we differentiate a smooth family of geodesics in its initial
data. We then express the resulting vector fields in a parallel frame by
differentiating the inverse parallel translation. This gives the Jacobi
equation and its quadratic error estimates from MA §3.2 and KH §6.1.
The map of initial data may vary both the base point and the initial velocity.
-/

noncomputable section

open Set Filter Topology

namespace MAKH.Moving

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {Γ : E → E →L[ℝ] E →L[ℝ] E} {F G : ℝ × U → E}
  {P Q : ℝ → E →L[ℝ] E} {t r M : ℝ}

/-- Ordinary derivative in the initial parameter. The first coordinate is time. -/
def variation (F : ℝ × U → E) (X : U) (t : ℝ) : E :=
  fderiv ℝ F (t, 0) (0, X)

/-- Velocity derivative corrected for the variation of the base point. -/
def velocityVariation (Γ : E → E →L[ℝ] E →L[ℝ] E) (F G : ℝ × U → E)
    (X : U) (t : ℝ) : E :=
  variation G X t + Γ (F (t, 0)) (variation F X t) (G (t, 0))

/-- Curvature contraction `Y ↦ R(Y,v)v` in terms of Christoffel coefficients. -/
def radialCurvature (Γ : E → E →L[ℝ] E →L[ℝ] E) (x v : E) : E →L[ℝ] E :=
  ((fderiv ℝ Γ x).flip v).flip v - ((fderiv ℝ Γ x) v).flip v +
    (Γ x).flip (Γ x v v) - (Γ x v).comp ((Γ x).flip v)

theorem radialCurvature_apply (Γ : E → E →L[ℝ] E →L[ℝ] E) (x v Y : E) :
    radialCurvature Γ x v Y =
      fderiv ℝ Γ x Y v v - fderiv ℝ Γ x v Y v +
        Γ x Y (Γ x v v) - Γ x v (Γ x Y v) := rfl

/-- A family in a single chart, on a neighborhood of the central geodesic.
The two equations are the coordinate equations for position and velocity. -/
def GeodesicAt (Γ : E → E →L[ℝ] E →L[ℝ] E) (F G : ℝ × U → E) (t : ℝ) : Prop :=
  ContDiffAt ℝ 2 F (t, 0) ∧ ContDiffAt ℝ 2 G (t, 0) ∧
    (∀ᶠ z in 𝓝 (t, (0 : U)), fderiv ℝ F z (1, 0) = G z) ∧
    (∀ᶠ z in 𝓝 (t, (0 : U)), fderiv ℝ G z (1, 0) = -(Γ (F z) (G z) (G z)))

/-- The geodesic equation on the entire unit parameter interval. -/
def GeodesicFamily (Γ : E → E →L[ℝ] E →L[ℝ] E) (F G : ℝ × U → E) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, GeodesicAt Γ F G t

private theorem time_derivative (hf : DifferentiableAt ℝ F (t, 0)) :
    HasDerivAt (fun s => F (s, 0)) (fderiv ℝ F (t, 0) (1, 0)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : U)))

/-- Commutation of the time and initial parameter derivatives. The velocity
is specified on a neighborhood, so its derivative is fixed by the family. -/
theorem variation_derivative (hf : ContDiffAt ℝ 2 F (t, 0))
    (hg : ∀ᶠ z in 𝓝 (t, (0 : U)), fderiv ℝ F z (1, 0) = G z) (X : U) :
    HasDerivAt (variation F X) (variation G X t) t := by
  have hd := (hf.fderiv_right (m := 1) le_rfl).differentiableAt_one
  have h := (time_derivative hd).clm_apply (hasDerivAt_const t ((0 : ℝ), X))
  have eq : (fun z : ℝ × U => fderiv ℝ F z (1, 0)) =ᶠ[𝓝 (t, 0)] G := hg
  unfold variation
  rw [← eq.fderiv_eq, fderiv_clm_apply hd (differentiableAt_const ((1 : ℝ), (0 : U)))]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, fderiv_fun_const,
    Pi.zero_apply, _root_.zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply]
  rw [hf.isSymmSndFDerivAt (by simp) (0,X) (1,0)]
  simp only [map_zero, add_zero] at h
  exact h

private theorem acceleration_variation
    (hg : GeodesicAt Γ F G t)
    (hΓ : DifferentiableAt ℝ Γ (F (t, 0))) (X : U) :
    HasDerivAt (variation G X)
      (-(Γ (F (t, 0)) (G (t, 0)) (variation G X t) +
         (Γ (F (t, 0)) (variation G X t) (G (t, 0)) +
          fderiv ℝ Γ (F (t, 0)) (variation F X t) (G (t, 0)) (G (t, 0))))) t := by
  obtain ⟨hf,hg,_,he⟩ := hg
  have df := hf.differentiableAt (by decide)
  have dg := hg.differentiableAt (by decide)
  have h := variation_derivative (G := -(fun z => (Γ ∘ F) z (G z) (G z))) hg he X
  have d := (((hΓ.hasFDerivAt.comp (t, 0) df.hasFDerivAt).clm_apply
    dg.hasFDerivAt).clm_apply dg.hasFDerivAt).neg
  unfold variation at *
  rw [d.fderiv] at h
  simp only [_root_.neg_apply, _root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] at h
  exact h


private theorem change_derivative {f : ℝ → E} {a b : E}
    (d : HasDerivAt f a t) (e : b = a) : HasDerivAt f b t := e.symm ▸ d

/-- Differentiation of the covariant velocity along the central geodesic.
All three first derivative terms from the geodesic acceleration are retained. -/
theorem velocityVariation_derivative (hg : GeodesicAt Γ F G t)
    (hΓ : DifferentiableAt ℝ Γ (F (t, 0))) (X : U) :
    HasDerivAt (velocityVariation Γ F G X)
      (-(radialCurvature Γ (F (t, 0)) (G (t, 0)) (variation F X t)) -
       Γ (F (t, 0)) (G (t, 0)) (velocityVariation Γ F G X t)) t := by
  obtain ⟨hf,hv,hf',hv'⟩ := hg
  have df := time_derivative (hf.differentiableAt (by decide))
  have dv := time_derivative (hv.differentiableAt (by decide))
  rw [hf'.self_of_nhds] at df
  rw [hv'.self_of_nhds] at dv
  have dΓ : HasDerivAt (fun s => Γ (F (s,0)))
      (fderiv ℝ Γ (F (t,0)) (G (t,0))) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s => F (s,0)) (l := Γ) t hΓ.hasFDerivAt df
  have d1 := HasDerivAt.clm_apply dΓ (variation_derivative (G := G) hf hf' X)
  have d2 := HasDerivAt.clm_apply d1 dv
  have h := (acceleration_variation (Γ := Γ) (F := F) (G := G) ⟨hf,hv,hf',hv'⟩ hΓ X).add d2
  refine change_derivative h ?_
  simp only [velocityVariation, radialCurvature_apply, map_add, map_neg,
    _root_.add_apply]
  abel

/-- The parallel frame maps coordinate vectors back to the initial vector space.
The sign of the differential equation is that of inverse parallel translation. -/
def InverseFrame (Γ : E → E →L[ℝ] E →L[ℝ] E) (F G : ℝ × U → E)
    (P : ℝ → E →L[ℝ] E) : Prop :=
  P 0 = ContinuousLinearMap.id ℝ E ∧
  ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt P ((P t).comp (Γ (F (t, 0)) (G (t, 0)))) t

/-- The curvature coefficient after parallel trivialization. -/
def frameCurvature (Γ : E → E →L[ℝ] E →L[ℝ] E) (F G : ℝ × U → E)
    (P Q : ℝ → E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  ((P t).comp (radialCurvature Γ (F (t, 0)) (G (t, 0)))).comp (Q t)

/-- Pointwise Jacobi equation. Only a germ in the transverse direction
is needed for second variation at a fixed curve. -/
theorem geodesic_jacobi_at
    (hg : GeodesicAt Γ F G t)
    (hp : HasDerivAt P ((P t).comp (Γ (F (t,0)) (G (t,0)))) t)
    (hinv : ∀ Y, Q t (P t Y) = Y)
    (hΓ : DifferentiableAt ℝ Γ (F (t,0)))
    (hsymm : ∀ Y Z, Γ (F (t,0)) Y Z = Γ (F (t,0)) Z Y) (X : U) :
    HasDerivAt (fun u => P u (variation F X u)) (P t (velocityVariation Γ F G X t)) t ∧
    HasDerivAt (fun u => P u (velocityVariation Γ F G X u))
      (-(frameCurvature Γ F G P Q t (P t (variation F X t)))) t := by
  constructor
  · have h := hp.clm_apply
      (variation_derivative hg.1 hg.2.2.1 X)
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [hsymm (G (t, 0)), add_comm, ← map_add] at h
    exact h
  · have h := hp.clm_apply (velocityVariation_derivative hg hΓ X)
    simp only [ContinuousLinearMap.comp_apply, map_sub, map_neg] at h
    simp only [frameCurvature, ContinuousLinearMap.comp_apply, hinv]
    refine change_derivative h ?_
    abel

/-- Jacobi equation for the variation of a geodesic with both initial
position and initial velocity allowed to move. The fields are computed by
actual Fréchet derivatives in the parameter, with no endpoint assumption. -/
theorem geodesic_jacobi
    (hg : GeodesicFamily Γ F G) (hp : InverseFrame Γ F G P)
    (hinv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ Y, Q t (P t Y) = Y)
    (hΓ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ Γ (F (t, 0)))
    (hsymm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ Y Z, Γ (F (t, 0)) Y Z = Γ (F (t, 0)) Z Y)
    (X : U) :
    IsJacobi (frameCurvature Γ F G P Q) (fun t => P t (variation F X t))
      (fun t => P t (velocityVariation Γ F G X t)) := by
  have hj (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :=
    geodesic_jacobi_at (hg s hs) (hp.2 s hs) (hinv s hs) (hΓ s hs) (hsymm s hs) X
  exact ⟨fun s hs => (hj s hs).1, fun s hs => (hj s hs).2⟩

/-- Norm of a real bilinear operator evaluated on two vectors. -/
private theorem bilinear_bound {B : E →L[ℝ] E →L[ℝ] E} (hb : ‖B‖ ≤ M) (u v : E) :
    ‖B u v‖ ≤ M * ‖u‖ * ‖v‖ :=
  ((B u).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    ((B.le_opNorm u).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _))

/-- The curvature coefficient is quadratic in the actual coordinate speed.
No derivative of the curvature, or sign of the sectional curvature, enters. -/
theorem radialCurvature_norm (x v : E) (hΓ : ‖Γ x‖ ≤ M)
    (hd : ∀ Y, ‖fderiv ℝ Γ x Y‖ ≤ M * ‖Y‖) :
    ‖radialCurvature Γ x v‖ ≤ (2*M + 2*M^2) * ‖v‖^2 := by
  have hM : 0 ≤ M := (norm_nonneg (Γ x)).trans hΓ
  refine (radialCurvature Γ x v).opNorm_le_bound (by positivity) ?_
  intro Y
  rw [radialCurvature_apply]
  have d1 := bilinear_bound (hd Y) v v
  have d2 := bilinear_bound (hd v) Y v
  have d3 := (bilinear_bound hΓ Y (Γ x v v)).trans
    (mul_le_mul_of_nonneg_left (bilinear_bound hΓ v v) (mul_nonneg hM (norm_nonneg _)))
  have d4 := (bilinear_bound hΓ v (Γ x Y v)).trans
    (mul_le_mul_of_nonneg_left (bilinear_bound hΓ Y v) (mul_nonneg hM (norm_nonneg _)))
  exact (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add d1 d2)) d3)) d4).trans_eq (by ring))

/-- An explicit uniform constant depending only on bounds for the frame,
Christoffel symbols and their first derivatives. -/
def frameBound (M : ℝ) : ℝ := M * (2*M + 2*M^2) * M

omit [NormedSpace ℝ U] in
theorem frameCurvature_norm (hg : ‖Γ (F (t,0))‖ ≤ M)
    (hd : ∀ Y, ‖fderiv ℝ Γ (F (t,0)) Y‖ ≤ M * ‖Y‖)
    (hv : ‖G (t,0)‖ ≤ r) (hp : ‖P t‖ ≤ M) (hq : ‖Q t‖ ≤ M) :
    ‖frameCurvature Γ F G P Q t‖ ≤ frameBound M * r ^ 2 := by
  have hM := (norm_nonneg (P t)).trans hp
  have hc := (radialCurvature_norm _ (G (t,0)) hg hd).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
      (by positivity : 0 ≤ 2*M+2*M^2))
  let R := radialCurvature Γ (F (t,0)) (G (t,0))
  have h₁ := ((P t).opNorm_comp_le R).trans (mul_le_mul hp hc (norm_nonneg _) hM)
  have h₂ := (((P t).comp R).opNorm_comp_le (Q t)).trans
    (mul_le_mul h₁ hq (norm_nonneg _) (by positivity))
  exact h₂.trans_eq (by unfold frameBound; ring)


variable [CompleteSpace E]

/-- The full endpoint error in a parallel frame. Both components of the
initial variation are arbitrary, also covering the first estimate of KH
`endpointjets`. Here `r` bounds the coordinate speed on the unit interval. -/
theorem geodesic_endpoint
    (hg : GeodesicFamily Γ F G) (hp : InverseFrame Γ F G P)
    (hinv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ Y, Q t (P t Y) = Y)
    (hΓ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ Γ (F (t, 0)))
    (hsymm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ Y Z, Γ (F (t, 0)) Y Z = Γ (F (t, 0)) Z Y)
    (hcont : ContinuousOn (frameCurvature Γ F G P Q) (Icc 0 1))
    (hcoeff : ∀ t ∈ Icc (0 : ℝ) 1, ‖Γ (F (t,0))‖ ≤ M ∧
      (∀ Y, ‖fderiv ℝ Γ (F (t,0)) Y‖ ≤ M * ‖Y‖) ∧
      ‖G (t,0)‖ ≤ r ∧ ‖P t‖ ≤ M ∧ ‖Q t‖ ≤ M)
    (hsmall : frameBound M * r ^ 2 ≤ 1 / 2) (X : U) :
    ‖P 1 (variation F X 1) - (variation F X 0 + velocityVariation Γ F G X 0)‖ ≤
      2 * frameBound M * r ^ 2 * (‖variation F X 0‖ + ‖velocityVariation Γ F G X 0‖) := by
  have bound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖frameCurvature Γ F G P Q s‖ ≤ frameBound M * r ^ 2 := by
    obtain ⟨a,b,c,d,e⟩ := hcoeff s hs
    exact frameCurvature_norm a b c d e
  have h := (jacobi_estimates hcont (geodesic_jacobi hg hp hinv hΓ hsymm X)
    bound hsmall (right_mem_Icc.mpr zero_le_one)).1
  simpa only [hp.1, ContinuousLinearMap.id_apply, one_smul, one_pow, mul_one] using h

/-- The horizontal and vertical blocks of the actual differential at time
one. Choose `horizontal = true` for the horizontal variation with parallel
initial velocity and `false` for a vertical change of velocity. -/
theorem geodesic_block {F G : ℝ × E → E}
    (hg : GeodesicFamily Γ F G) (hp : InverseFrame Γ F G P)
    (hinv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ Y, Q t (P t Y) = Y)
    (hΓ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ Γ (F (t, 0)))
    (hsymm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ Y Z, Γ (F (t, 0)) Y Z = Γ (F (t, 0)) Z Y)
    (hcont : ContinuousOn (frameCurvature Γ F G P Q) (Icc 0 1))
    (hcoeff : ∀ t ∈ Icc (0 : ℝ) 1, ‖Γ (F (t,0))‖ ≤ M ∧
      (∀ Y, ‖fderiv ℝ Γ (F (t,0)) Y‖ ≤ M * ‖Y‖) ∧
      ‖G (t,0)‖ ≤ r ∧ ‖P t‖ ≤ M ∧ ‖Q t‖ ≤ M)
    (hsmall : frameBound M * r ^ 2 ≤ 1 / 2) (horizontal : Bool)
    (hx : ∀ X, variation F X 0 = if horizontal then X else 0)
    (hv : ∀ X, velocityVariation Γ F G X 0 = if horizontal then 0 else X) :
    ‖(P 1).comp ((fderiv ℝ F (1,0)).comp (ContinuousLinearMap.inr ℝ ℝ E)) -
        ContinuousLinearMap.id ℝ E‖ ≤ 2 * frameBound M * r ^ 2 := by
  have hM := (norm_nonneg (Γ (F (0, 0)))).trans (hcoeff 0 ⟨le_rfl, zero_le_one⟩).1
  apply ContinuousLinearMap.opNorm_le_bound
  · unfold frameBound
    positivity
  intro X
  change ‖P 1 (variation F X 1) - X‖ ≤ _
  have h := geodesic_endpoint hg hp hinv hΓ hsymm hcont hcoeff hsmall X
  rw [hx X, hv X] at h
  cases horizontal <;> simpa using h

end MAKH.Moving
