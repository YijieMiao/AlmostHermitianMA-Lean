module

import MAKH

open MAKH.Moving Set Filter Topology
open scoped RealInnerProductSpace

section Jacobi

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {A : ℝ → E →L[ℝ] E} {J V : ℝ → E} {r C t M : ℝ}

-- MA §3.2, with both components of the initial data unrestricted.
example (hA : ContinuousOn A (Icc 0 1))
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt J (V s) s)
    (hV : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt V (-(A s (J s))) s)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    J t - (J 0 + t • V 0) = -(∫ s in (0 : ℝ)..t, (t-s) • A s (J s)) :=
  jacobi_integral hA ⟨hJ,hV⟩ ht

example (hA : ContinuousOn A (Icc 0 1))
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt J (V s) s)
    (hV : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt V (-(A s (J s))) s)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ‖A s‖ ≤ C * r ^ 2) (hs : C * r ^ 2 ≤ 1 / 2)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖J t - (J 0 + t • V 0)‖ ≤ 2 * C * r ^ 2 * (‖J 0‖ + ‖V 0‖) * t ^ 2 ∧
    ‖V t - V 0‖ ≤ 2 * C * r ^ 2 * (‖J 0‖ + ‖V 0‖) * t ∧
    ‖deriv V t‖ ≤ 2 * C * r ^ 2 * (‖J 0‖ + ‖V 0‖) :=
  jacobi_estimates hA ⟨hJ,hV⟩ hc hs ht

variable {Γ : E → E →L[ℝ] E →L[ℝ] E} {P Q : ℝ → E →L[ℝ] E}

-- General geodesic family with arbitrary parameter space, also used in KH.
example {F G : ℝ × U → E}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 F (t,0) ∧ ContDiffAt ℝ 2 G (t,0) ∧
      (∀ᶠ z in 𝓝 (t,(0 : U)), fderiv ℝ F z (1,0) = G z) ∧
      (∀ᶠ z in 𝓝 (t,(0 : U)), fderiv ℝ G z (1,0) = -(Γ (F z) (G z) (G z))))
    (hp : P 0 = ContinuousLinearMap.id ℝ E ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt P ((P t).comp (Γ (F (t,0)) (G (t,0)))) t)
    (hinv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ Y, Q t (P t Y) = Y)
    (hΓ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ Γ (F (t,0)))
    (hsymm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ Y Z, Γ (F (t,0)) Y Z = Γ (F (t,0)) Z Y)
    (hcont : ContinuousOn (frameCurvature Γ F G P Q) (Icc 0 1))
    (hcoeff : ∀ t ∈ Icc (0 : ℝ) 1, ‖Γ (F (t,0))‖ ≤ M ∧
      (∀ Y, ‖fderiv ℝ Γ (F (t,0)) Y‖ ≤ M * ‖Y‖) ∧
      ‖G (t,0)‖ ≤ r ∧ ‖P t‖ ≤ M ∧ ‖Q t‖ ≤ M)
    (hsmall : frameBound M * r ^ 2 ≤ 1 / 2) (X : U) :
    ‖P 1 (fderiv ℝ F (1,0) (0,X)) - (fderiv ℝ F (0,0) (0,X) +
      (fderiv ℝ G (0,0) (0,X) + Γ (F (0,0)) (fderiv ℝ F (0,0) (0,X)) (G (0,0))))‖ ≤
      2 * frameBound M * r ^ 2 * (‖fderiv ℝ F (0,0) (0,X)‖ +
        ‖fderiv ℝ G (0,0) (0,X) + Γ (F (0,0)) (fderiv ℝ F (0,0) (0,X)) (G (0,0))‖) :=
  geodesic_endpoint hg hp hinv hΓ hsymm hcont hcoeff hsmall X

example {F G : ℝ × E → E} (hg : GeodesicFamily Γ F G) (hp : InverseFrame Γ F G P)
    (hinv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ Y, Q t (P t Y) = Y)
    (hΓ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ Γ (F (t,0)))
    (hsymm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ Y Z, Γ (F (t,0)) Y Z = Γ (F (t,0)) Z Y)
    (hcont : ContinuousOn (frameCurvature Γ F G P Q) (Icc 0 1))
    (hcoeff : ∀ t ∈ Icc (0 : ℝ) 1, ‖Γ (F (t,0))‖ ≤ M ∧
      (∀ Y, ‖fderiv ℝ Γ (F (t,0)) Y‖ ≤ M * ‖Y‖) ∧
      ‖G (t,0)‖ ≤ r ∧ ‖P t‖ ≤ M ∧ ‖Q t‖ ≤ M)
    (hsmall : frameBound M * r ^ 2 ≤ 1 / 2) (horizontal : Bool)
    (hx : ∀ X, variation F X 0 = if horizontal then X else 0)
    (hv : ∀ X, velocityVariation Γ F G X 0 = if horizontal then 0 else X) :
    ‖(P 1).comp ((fderiv ℝ F (1,0)).comp (ContinuousLinearMap.inr ℝ ℝ E)) -
      ContinuousLinearMap.id ℝ E‖ ≤ 2 * frameBound M * r ^ 2 :=
  geodesic_block hg hp hinv hΓ hsymm hcont hcoeff hsmall horizontal hx hv

end Jacobi

section Energy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : ℝ → E →L[ℝ] E} {e : E} {r K a : ℝ}

-- MA §2.4, actual index integral. Here A=s ↦ R(·,e)e.
example (he : ‖e‖ = 1) (X Y : E) (hr : 0 < r)
    (hA : ContinuousOn A (Icc 0 r)) (hK : ∀ s ∈ Icc (0 : ℝ) r, ‖A s‖ ≤ K) :
    |(∫ s in (0 : ℝ)..r, ‖deriv (testField e X Y r) s‖ ^ 2 -
      ⟪A s (testField e X Y r s), testField e X Y r s⟫) -
      (‖Y - X‖ ^ 2 - (⟪e, Y⟫ - ⟪e, X⟫) ^ 2) / r| ≤
      2 * K * r * (‖X‖ ^ 2 + ‖Y‖ ^ 2) :=
  index_estimate he X Y hr hA hK

-- Here A=s ↦ R(·,W(s))W(s), W(s) the full endpoint interpolation.
example {T V W : ℝ × ℝ → E} {d : ℝ → ℝ}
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
    (hlen : ∀ᶠ t in 𝓝 0, d t ≤ ∫ s in (0 : ℝ)..r, ‖T (t,s)‖) :
    deriv d 0 = ⟪e,Y⟫ - ⟪e,X⟫ ∧
    deriv (deriv d) 0 ≤ (‖Y-X‖ ^ 2 - (⟪e,Y⟫ - ⟪e,X⟫) ^ 2) / r +
      2 * K * r * (‖X‖ ^ 2 + ‖Y‖ ^ 2) :=
  moving_distance X Y he hr ha hK hc hT hV hW hTV hVW h0 h1 h2 hd hd0 hlen

end Energy

section Cost

variable {u v d Φ ψ : ℝ → ℝ} {l D r p q L b : ℝ}

-- MA 575–648. Both derivatives follow from the maximum, without postulating
-- derivatives of the distance or the weight product as separate inputs.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e : H} {K a : ℝ} {A : ℝ → H →L[ℝ] H} {T V W : ℝ × ℝ → H}
    (X Y : H) (he : ‖e‖ = 1) (hr : 0 < r) (ha : 0 < a)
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
        2 * K * D * (‖X‖ ^ 2 + ‖Y‖ ^ 2) :=
  two_point X Y he hr ha hK hc hT hV hW hTV hVW h0 h1 h2 hd hd0 hlen
    hu hv hΦ hψ hl hb hp hq hpr hψpos hL hD hmax

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {γ : ℝ → E} {Γ : E →L[ℝ] E →L[ℝ] E} {X : E}
    (hφ : ContDiffAt ℝ 2 φ (γ 0)) (hγ : ContDiffAt ℝ 2 γ 0)
    (hx : deriv γ 0 = X) (ha : deriv (deriv γ) 0 = -(Γ X X)) :
    ContDiffAt ℝ 2 (φ ∘ γ) 0 ∧
    deriv (φ ∘ γ) 0 = fderiv ℝ φ (γ 0) X ∧
    deriv (deriv (φ ∘ γ)) 0 =
      fderiv ℝ (fderiv ℝ φ) (γ 0) X X - fderiv ℝ φ (γ 0) (Γ X X) :=
  geodesic_potential hφ hγ hx ha

end Cost

-- The transverse Jacobi data for energy are computed in the chart from a germ
-- of the geodesic family at the unperturbed segment, not an endpoint estimate.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Γ : H → H →L[ℝ] H →L[ℝ] H} {F G : ℝ × ℝ → H}
    {P Q S : ℝ → H →L[ℝ] H} {R : H →L[ℝ] H} {γ : ℝ → H} {e : H}
    {s : ℝ} (X Y : H) (r : ℝ)
    (hg : ContDiffAt ℝ 2 F (0,0) ∧ ContDiffAt ℝ 2 G (0,0) ∧
      (∀ᶠ z in 𝓝 ((0 : ℝ),(0 : ℝ)), fderiv ℝ F z (1,0) = G z) ∧
      (∀ᶠ z in 𝓝 ((0 : ℝ),(0 : ℝ)), fderiv ℝ G z (1,0) = -(Γ (F z) (G z) (G z))))
    (hp0 : P 0 = ContinuousLinearMap.id ℝ H)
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
    V 0 = deriv (fullField X Y r) s ∧ HasDerivAt V (-(A e)) 0 :=
  transverse_data X Y r hg hp0 hp hinv hΓ hsymm hf0 hg0 hγ hS hR
