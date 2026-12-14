module

public import MAKH.MovingEnergy
public import MAKH.MovingFrame
public import MAKH.Projection
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Weighted two-point test along moving endpoint paths, MA lines 575–648

We differentiate the specified weight and length cost before replacing
the length derivatives by the estimates from `moving_distance`. The scalar
functions `u,v` represent the potential along the two endpoint paths.
-/

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace MAKH.Moving

variable {d u v Φ ψ : ℝ → ℝ} {t r L b p q D l : ℝ}

/-- Weighted cost along endpoint paths. -/
def cost (L : ℝ) (Φ ψ u d : ℝ → ℝ) (t : ℝ) : ℝ :=
  L * Real.exp (Φ (u t)) * ψ (d t)

/-- Raw derivative before introducing the parameters of the weight. -/
theorem cost_deriv (L : ℝ)
    (hu : DifferentiableAt ℝ u t) (hd : DifferentiableAt ℝ d t)
    (hΦ : DifferentiableAt ℝ Φ (u t)) (hψ : DifferentiableAt ℝ ψ (d t)) :
    HasDerivAt (cost L Φ ψ u d)
      (L * (Real.exp (Φ (u t)) * (deriv Φ (u t) * deriv u t)) * ψ (d t) +
        L * Real.exp (Φ (u t)) * (deriv ψ (d t) * deriv d t)) t :=
  (((hΦ.hasDerivAt.comp t hu.hasDerivAt).exp).const_mul L).mul
    (hψ.hasDerivAt.comp t hd.hasDerivAt)

private theorem cost_near (L : ℝ)
    (hu : ContDiffAt ℝ 2 u 0) (hd : ContDiffAt ℝ 2 d 0)
    (hΦ : ContDiffAt ℝ 2 Φ (u 0)) (hψ : ContDiffAt ℝ 2 ψ (d 0)) :
    ∀ᶠ t in 𝓝 0, HasDerivAt (cost L Φ ψ u d)
      (L * (Real.exp (Φ (u t)) * (deriv Φ (u t) * deriv u t)) * ψ (d t) +
        L * Real.exp (Φ (u t)) * (deriv ψ (d t) * deriv d t)) t := by
  filter_upwards [hu.eventually (by simp), hd.eventually (by simp),
    hu.continuousAt.eventually (hΦ.eventually (by simp)),
    hd.continuousAt.eventually (hψ.eventually (by simp))] with t a c e f
  exact cost_deriv L (a.differentiableAt (by decide)) (c.differentiableAt (by decide))
    (e.differentiableAt (by decide)) (f.differentiableAt (by decide))

/-- The full second derivative, including the mixed weight–distance term. -/
theorem cost_second (L : ℝ)
    (hu : ContDiffAt ℝ 2 u 0) (hd : ContDiffAt ℝ 2 d 0)
    (hΦ : ContDiffAt ℝ 2 Φ (u 0)) (hψ : ContDiffAt ℝ 2 ψ (d 0))
    (hl : l = deriv Φ (u 0)) (hb : deriv (deriv Φ) (u 0) = -b * l)
    (hp : p = d 0 * deriv ψ (d 0) / ψ (d 0))
    (hq : q = (d 0) ^ 2 * deriv (deriv ψ) (d 0) / ψ (d 0))
    (hpos : 0 < d 0) (hψpos : 0 < ψ (d 0)) :
    HasDerivAt (deriv (cost L Φ ψ u d)) (cost L Φ ψ u d 0 *
      (l * deriv (deriv u) 0 + (l ^ 2 - b * l) * (deriv u 0) ^ 2 +
        2 * p * l / d 0 * deriv u 0 * deriv d 0 +
        q / (d 0) ^ 2 * (deriv d 0) ^ 2 + p / d 0 * deriv (deriv d) 0)) 0 := by
  have du := (hu.differentiableAt (by decide)).hasDerivAt
  have dd := (hd.differentiableAt (by decide)).hasDerivAt
  have dg := ((hΦ.differentiableAt (by decide)).hasDerivAt.comp 0 du).exp
  have dj := (hψ.differentiableAt (by decide)).hasDerivAt.comp 0 dd
  have d1 := ((derivative_differentiable hΦ).hasDerivAt.comp 0 du).mul
    (derivative_differentiable hu).hasDerivAt
  have d2 := ((derivative_differentiable hψ).hasDerivAt.comp 0 dd).mul
    (derivative_differentiable hd).hasDerivAt
  have h := ((((dg.mul d1).const_mul L).mul dj).add ((dg.const_mul L).mul d2))
  have heq := cost_near L hu hd hΦ hψ
  have h' := h.congr_of_eventuallyEq (f₁ := deriv (cost L Φ ψ u d))
    (heq.mono fun _ hx => hx.deriv)
  convert h' using 1
  simp only [Pi.mul_apply, Function.comp_apply, cost, hb, hp, hq, ← hl]
  field_simp
  ring


/-- First and second variation inequalities at the two-point maximum.
The second derivative of the distance has not yet been estimated. -/
theorem cost_max
    (hu : ContDiffAt ℝ 2 u 0) (hv : ContDiffAt ℝ 2 v 0) (hd : ContDiffAt ℝ 2 d 0)
    (hΦ : ContDiffAt ℝ 2 Φ (u 0)) (hψ : ContDiffAt ℝ 2 ψ (d 0))
    (hl : l = deriv Φ (u 0)) (hb : deriv (deriv Φ) (u 0) = -b * l)
    (hp : p = d 0 * deriv ψ (d 0) / ψ (d 0))
    (hq : q = (d 0) ^ 2 * deriv (deriv ψ) (d 0) / ψ (d 0))
    (hpos : 0 < d 0) (hψpos : 0 < ψ (d 0))
    (hD : D = cost L Φ ψ u d 0) (hmax : IsLocalMax (v - u - cost L Φ ψ u d) 0) :
    deriv v 0 - (1 + l * D) * deriv u 0 = p * D / d 0 * deriv d 0 ∧
    deriv (deriv v) 0 - (1 + l * D) * deriv (deriv u) 0 ≤
      D * ((l ^ 2 - b * l) * (deriv u 0) ^ 2 +
        2 * p * l / d 0 * deriv u 0 * deriv d 0 +
        q / (d 0) ^ 2 * (deriv d 0) ^ 2 + p / d 0 * deriv (deriv d) 0) := by
  have he := cost_near L hu hd hΦ hψ
  have hu1 := (hu.differentiableAt (by decide)).hasDerivAt
  have hv1 := (hv.differentiableAt (by decide)).hasDerivAt
  have h1 := (hv1.sub hu1).sub he.self_of_nhds
  have h2 := ((derivative_differentiable hv).hasDerivAt.sub
    (derivative_differentiable hu).hasDerivAt).sub
      (cost_second L hu hd hΦ hψ hl hb hp hq hpos hψpos)
  have heq : deriv (v - u - cost L Φ ψ u d) =ᶠ[𝓝 0]
      (deriv v - deriv u - deriv (cost L Φ ψ u d)) := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp),he] with t a c f
    exact (((c.differentiableAt (by decide)).hasDerivAt.sub
      (a.differentiableAt (by decide)).hasDerivAt).sub f.differentiableAt.hasDerivAt).deriv
  constructor
  · have hz := hmax.deriv_eq_zero
    rw [h1.deriv, ← hl] at hz
    rw [hD, cost, hp]
    field_simp
    linarith
  · have hz := second_nonpos hmax h1.continuousAt
    rw [heq.deriv_eq, h2.deriv, ← hD] at hz
    linarith

private theorem second_adjust {du dv x y a z r C : ℝ}
    (hD : 0 ≤ D) (hr : 0 < r) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hC : 0 ≤ C)
    (hf : dv - (1 + l * D) * du ≤
      D * ((l ^ 2 - b * l) * x ^ 2 + 2 * p * l / r * x * y +
        q / r ^ 2 * y ^ 2 + p / r * a))
    (ha : a ≤ (z - y ^ 2) / r + C * r) :
    dv - (1 + l * D) * du ≤
      D / r ^ 2 * (p * z + (q-p) * y ^ 2 + 2 * p * l * r * x * y +
        (l ^ 2 - b * l) * r ^ 2 * x ^ 2) + C * D := by
  refine hf.trans ?_
  calc
    _ ≤ D * ((l ^ 2 - b * l) * x ^ 2 + 2 * p * l / r * x * y +
        q / r ^ 2 * y ^ 2 + p / r * ((z - y ^ 2) / r + C * r)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ha (div_nonneg hp hr.le))) hD
    _ = D / r ^ 2 * (p * z + (q-p) * y ^ 2 + 2 * p * l * r * x * y +
          (l ^ 2 - b * l) * r ^ 2 * x ^ 2) + p * (C * D) := by
      field_simp
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left (mul_nonneg hC hD) hp1)


/-- MA two-point variations along arbitrary endpoint paths satisfying the
geometric comparison field data. The constant `2*K` is independent of the
weight, the distance, the potential and the endpoint vectors. -/
theorem two_point {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} {K a : ℝ} {A : ℝ → E →L[ℝ] E} {T V W : ℝ × ℝ → E}
    (X Y : E) (he : ‖e‖ = 1) (hr : 0 < r) (ha : 0 < a)
    (hK : 0 ≤ K) (hc : ∀ s ∈ Icc (0 : ℝ) r, ‖A s‖ ≤ K * ‖fullField X Y r s‖ ^ 2)
    (hT : ContinuousOn T (Icc (-a) a ×ˢ Icc 0 r))
    (hV : ContinuousOn V (Icc (-a) a ×ˢ Icc 0 r))
    (hW : ContinuousOn W (Icc (-a) a ×ˢ Icc 0 r))
    (hTV : ∀ t ∈ Ioo (-a) a, ∀ s ∈ Icc (0 : ℝ) r,
      HasDerivAt (fun u => T (u,s)) (V (t,s)) t)
    (hVW : ∀ t ∈ Ioo (-a) a, ∀ s ∈ Icc (0 : ℝ) r,
      HasDerivAt (fun u => V (u,s)) (W (t,s)) t)
    (h0 : ∀ s ∈ Icc (0 : ℝ) r, T (0,s) = e)
    (h1 : ∀ s ∈ Icc (0 : ℝ) r, V (0,s) = deriv (fullField X Y r) s)
    (h2 : ∀ s ∈ Icc (0 : ℝ) r, W (0,s) = -(A s e))
    (hd : ContDiffAt ℝ 2 d 0) (hd0 : d 0 = r)
    (hlen : ∀ᶠ t in 𝓝 0, d t ≤ ∫ s in (0 : ℝ)..r, ‖T (t,s)‖)
    (hu : ContDiffAt ℝ 2 u 0) (hv : ContDiffAt ℝ 2 v 0)
    (hΦ : ContDiffAt ℝ 2 Φ (u 0)) (hψ : ContDiffAt ℝ 2 ψ r)
    (hl : l = deriv Φ (u 0)) (hb : deriv (deriv Φ) (u 0) = -b * l)
    (hp : p = r * deriv ψ r / ψ r)
    (hq : q = r ^ 2 * deriv (deriv ψ) r / ψ r)
    (hpr : p ∈ Icc (0 : ℝ) 1) (hψpos : 0 < ψ r) (hL : 0 ≤ L)
    (hD : D = L * Real.exp (Φ (u 0)) * ψ r)
    (hmax : IsLocalMax (fun t => v t - u t - L * Real.exp (Φ (u t)) * ψ (d t)) 0) :
    let δ := ⟪e,Y⟫ - ⟪e,X⟫
    deriv v 0 - (1 + l * D) * deriv u 0 = p * D / r * δ ∧
    deriv (deriv v) 0 - (1 + l * D) * deriv (deriv u) 0 ≤
      D / r ^ 2 * (p * ‖Y-X‖ ^ 2 + (q-p) * δ ^ 2 +
        2 * p * l * r * deriv u 0 * δ + (l ^ 2 - b * l) * r ^ 2 * (deriv u 0) ^ 2) +
        2 * K * D * (‖X‖ ^ 2 + ‖Y‖ ^ 2) := by
  have hD0 : 0 ≤ D := hD.symm ▸ mul_nonneg (mul_nonneg hL (Real.exp_pos _).le) hψpos.le
  obtain ⟨hd1,hd2⟩ := moving_distance X Y he hr ha hK hc hT hV hW hTV hVW h0 h1 h2 hd hd0 hlen
  subst r
  obtain ⟨hfirst,hsecond⟩ := cost_max (L := L) hu hv hd hΦ hψ hl hb hp hq hr hψpos hD hmax
  rw [hd1] at hfirst hsecond
  refine ⟨hfirst, ?_⟩
  rw [show 2 * K * d 0 * (‖X‖ ^ 2 + ‖Y‖ ^ 2) =
    2 * K * (‖X‖ ^ 2 + ‖Y‖ ^ 2) * d 0 by ring] at hd2
  rw [show 2 * K * D * (‖X‖ ^ 2 + ‖Y‖ ^ 2) = 2 * K * (‖X‖ ^ 2 + ‖Y‖ ^ 2) * D by ring]
  exact second_adjust hD0 hr hpr.1 hpr.2 (by positivity) hsecond hd2


/-- On a geodesic path, the two scalar derivatives of the potential
are its differential and real covariant Hessian in chart coordinates. -/
theorem geodesic_potential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {γ : ℝ → E} {Γ : E →L[ℝ] E →L[ℝ] E} {X : E}
    (hφ : ContDiffAt ℝ 2 φ (γ 0)) (hγ : ContDiffAt ℝ 2 γ 0)
    (hx : deriv γ 0 = X) (ha : deriv (deriv γ) 0 = -(Γ X X)) :
    ContDiffAt ℝ 2 (φ ∘ γ) 0 ∧
    deriv (φ ∘ γ) 0 = fderiv ℝ φ (γ 0) X ∧
    deriv (deriv (φ ∘ γ)) 0 = MAKH.Chart.realHessian Γ φ (γ 0) X X := by
  have he : deriv (φ ∘ γ) =ᶠ[𝓝 0] (fun t => fderiv ℝ φ (γ t) (deriv γ t)) := by
    filter_upwards [hγ.eventually (by simp),
      hγ.continuousAt.eventually (hφ.eventually (by simp))] with t ht hu
    exact ((hu.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
      (ht.differentiableAt (by decide)).hasDerivAt).deriv
  have h := (hφ.fderiv_right (m := 1) le_rfl).differentiableAt_one
  have hg : DifferentiableAt ℝ (deriv γ) 0 :=
    (hγ.fderiv_right (m := 1) le_rfl).differentiableAt_one.clm_apply
      (differentiableAt_const (1 : ℝ))
  have hd := (h.hasFDerivAt.comp_hasDerivAt 0
      (hγ.differentiableAt (by decide)).hasDerivAt).clm_apply hg.hasDerivAt
  refine ⟨hφ.comp 0 hγ, by rw [he.eq_of_nhds, hx], ?_⟩
  rw [he.deriv_eq]
  simpa only [MAKH.Chart.realHessian, Function.comp_apply, hx, ha, map_neg, add_comm,
    sub_eq_add_neg] using hd.deriv

/-- Recovering the two covectors by independent variation of each endpoint.
The target and source tangent spaces may differ. -/
theorem endpoint_covectors {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {c h : ℝ} (hc : 0 < c)
    (e : E) (f : F) (du : E →L[ℝ] ℝ) (dv : F →L[ℝ] ℝ)
    (he : ∀ X Y, dv Y - c * du X = h * (⟪f,Y⟫ - ⟪e,X⟫)) :
    (∀ Y, dv Y = h * ⟪f,Y⟫) ∧ (∀ X, du X = h / c * ⟪e,X⟫) := by
  constructor
  · intro Y
    simpa using he 0 Y
  · intro X
    have hh := he X 0
    simp only [map_zero, inner_zero_right, zero_sub, mul_neg, neg_inj] at hh
    field_simp
    linarith


section Transverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Γ : E → E →L[ℝ] E →L[ℝ] E} {F G : ℝ × ℝ → E}
  {P Q S : ℝ → E →L[ℝ] E} {R : E →L[ℝ] E} {γ : ℝ → E} {e : E}
  {s M : ℝ}

private theorem space_derivative (hf : DifferentiableAt ℝ F (0, 0)) (s : ℝ) :
    HasDerivAt (fun u => F (0, u-s)) (variation F 1 0) s := by
  have h := ((hasDerivAt_const s (0 : ℝ)).prodMk ((hasDerivAt_id' s).sub_const s))
  have eq : ((0 : ℝ), s-s) = ((0 : ℝ), (0 : ℝ)) := by simp
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq s h eq.symm

/-- Identify the data used in `moving_distance` from a family of transverse
geodesics. At a fixed longitudinal coordinate `s`, the second parameter of
`F` is the increment in that coordinate. The initial velocities are obtained
by transporting the full interpolated vector with the parallel frame `S`.
Here `P` is inverse parallel translation in the transverse direction, and
`R` is inverse parallel translation back along the original segment. -/
theorem transverse_data (X Y : E) (r : ℝ)
    (hg : GeodesicAt Γ F G 0)
    (hp0 : P 0 = ContinuousLinearMap.id ℝ E)
    (hp : HasDerivAt P ((P 0).comp (Γ (F (0,0)) (G (0,0)))) 0)
    (hinv : ∀ Y, Q 0 (P 0 Y) = Y)
    (hΓ : DifferentiableAt ℝ Γ (F (0,0)))
    (hsymm : ∀ Y Z, Γ (F (0,0)) Y Z = Γ (F (0,0)) Z Y)
    (hf0 : ∀ᶠ u in 𝓝 s, F (0,u-s) = γ u)
    (hg0 : ∀ᶠ u in 𝓝 s, G (0,u-s) = S u (fullField X Y r u))
    (hγ : HasDerivAt γ (S s e) s)
    (hS : HasDerivAt S (-((Γ (γ s) (S s e)).comp (S s))) s)
    (hR : ∀ Y, R (S s Y) = Y) :
    let T := fun t => R (P t (variation F 1 t))
    let V := fun t => R (P t (velocityVariation Γ F G 1 t))
    let A := (R.comp (radialCurvature Γ (γ s) (S s (fullField X Y r s)))).comp (S s)
    T 0 = e ∧ HasDerivAt T (deriv (fullField X Y r) s) 0 ∧
    V 0 = deriv (fullField X Y r) s ∧ HasDerivAt V (-(A e)) 0 := by
  have hf := hg
  have xf := (space_derivative (hf.1.differentiableAt (by decide)) s).unique
    (hγ.congr_of_eventuallyEq hf0)
  have xg := (space_derivative (hf.2.1.differentiableAt (by decide)) s).unique
    ((hS.clm_apply (fullField_deriv X Y r s)).congr_of_eventuallyEq hg0)
  have ef := hf0.self_of_nhds
  have eg := hg0.self_of_nhds
  rw [sub_self] at ef eg
  have hv : velocityVariation Γ F G 1 0 = S s (deriv (fullField X Y r) s) := by
    rw [velocityVariation, xf, xg, ef, eg, (fullField_deriv X Y r s).deriv]
    simp only [_root_.neg_apply, ContinuousLinearMap.comp_apply]
    abel
  have hj := geodesic_jacobi_at hg hp hinv hΓ hsymm (1 : ℝ)
  have h1 := R.hasFDerivAt.comp_hasDerivAt 0 hj.1
  have h2 := R.hasFDerivAt.comp_hasDerivAt 0 hj.2
  have hi := hinv
  rw [hp0] at hi
  simp only [ContinuousLinearMap.id_apply] at hi
  simp only [hp0, hv, ContinuousLinearMap.id_apply, hR] at h1
  simp only [frameCurvature, ContinuousLinearMap.comp_apply, hp0,
    ContinuousLinearMap.id_apply, xf, hi, ef, eg, map_neg] at h2
  dsimp only
  refine ⟨?_,h1,?_,h2⟩
  · rw [hp0, ContinuousLinearMap.id_apply, xf, hR]
  · rw [hp0, ContinuousLinearMap.id_apply, hv, hR]

/-- Explicit curvature constant for the transverse Jacobi data. -/
theorem transverse_curvature (X Y : E) (r : ℝ)
    (hΓ : ‖Γ (γ s)‖ ≤ M) (hd : ∀ Y, ‖fderiv ℝ Γ (γ s) Y‖ ≤ M * ‖Y‖)
    (hR : ‖R‖ ≤ M) (hS : ‖S s‖ ≤ M) :
    ‖(R.comp (radialCurvature Γ (γ s) (S s (fullField X Y r s)))).comp (S s)‖ ≤
      frameBound M * M ^ 2 * ‖fullField X Y r s‖ ^ 2 := by
  let W := fullField X Y r s
  have hv : ‖S s W‖ ≤ M * ‖W‖ :=
    ((S s).le_opNorm W).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg W))
  have he := frameCurvature_norm (F := fun _ : ℝ × ℝ => γ s) (G := fun _ => S s W)
    (P := fun _ => R) (Q := fun _ => S s) (t := 0) hΓ hd hv hR hS
  rw [mul_pow, ← mul_assoc] at he
  exact he

end Transverse

end MAKH.Moving
