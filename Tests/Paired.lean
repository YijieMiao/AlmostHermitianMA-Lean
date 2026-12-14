module

import MAKH

open MAKH MAKH.Paired MAKH.Profile Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p q r L m B a A c C K G₀ ρ ε D : ℝ} {h H Z : ℝ → E}
  {u w : E → ℝ} {U : E × E → ℝ} {ψ : ℝ → ℝ}
  {F : E × E → E} {G : E → E} {J : E →L[ℝ] E}
  {d : E →L[ℝ] E →L[ℝ] E}

section Hessian

variable [CompleteSpace E]

-- MA §3.2. Test that the cost is the actual integral cost and the
-- Hessian is that of the deficit, including the center term.
example (hd : Data m ρ B r p q L u w U ψ h) (X : E) (hH : ContinuousOn H Paired.segment) :
    HasDerivAt (deriv (deficit m B u w U ψ h X H))
      (L*r^2 * (fderiv ℝ (fderiv ℝ w) 0 X X +
        weightForm B r p q (fderiv ℝ w 0 X) h H) +
        fderiv ℝ (fderiv ℝ u) 0 X X -
          ∫ z, fderiv ℝ (fderiv ℝ U) (0,h z) (X,H z) (X,H z) ∂intervalLaw) 0 :=
  (deficit_hessian hd X hH).2

example (hd : Data m ρ B r p q L u w U ψ h) (hm : Maximizes m ρ B u w U ψ h)
    (X : E) (hH : ContinuousOn H Paired.segment) (hmean : (∫ z, H z ∂intervalLaw) = 0) :
    0 ≤ Q B r p q L u w U h X H := Q_nonneg hd hm X hH hmean

example (hh : ContinuousOn h Paired.segment) (hB : 0 ≤ B) (hr : 0 < r)
    (hs : cost intervalLaw id B h = r^2) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (hq : q ≤ 0) (hc : |q+p^2-2*p| ≤ c) (hD : 0 ≤ D)
    (hb : ∀ z ∈ Paired.segment, ‖h z‖ ≤ D*r)
    (ho : ∀ X, ‖J X‖ = ‖X‖) (hsk : ∀ X, ⟪X,J X⟫ = 0) (hj : ∀ X, J (J X) = -X)
    (ξ : E →L[ℝ] ℝ) (X : E) (hX : ‖X‖ = 1) :
    let k := √(1+B)*(‖d‖/2*D)
    weightForm B r p q (ξ X) h (fun z => Transport.H J d ξ p (h z) X) +
      weightForm B r p q (ξ (J X)) h (fun z => Transport.H J d ξ p (h z) (J X)) ≤
      4*(4+c)*(|ξ X|+|ξ (J X)|)*k + 2*(2+c)*k^2 :=
  chosen_cancel (d := d) hh hB hr hs hp hp' hq hc hD hb ho hsk hj ξ X hX

-- MA §3.3. Verify the coefficient 2 in the mixed entry and the
-- coefficient of the vertical energy without any smoothness premise on Z.
example {S : ℝ → E →L[ℝ] E} (hd : Data m ρ B r p q L u w U ψ h)
    (hS : Represents S U h) (X : E) (hH : ContinuousOn H Paired.segment)
    (hZ : ContinuousOn Z Paired.segment) (s : ℝ) :
    Q B r p q L u w U h X (fun z => H z + s • Z z) =
      Q B r p q L u w U h X H +
      2*s*(L*r^2*mixedForm B r p q (fderiv ℝ w 0 X) h H Z -
         ∫ z, fderiv ℝ (fderiv ℝ U) (0,h z) (X,H z) (0,Z z) ∂intervalLaw) +
      s^2*(L*r^2*(p*cost intervalLaw id B Z/r^2 + (q+p^2-2*p)*speed B r h Z ^ 2) -
        ∫ z, ⟪S z (Z z),Z z⟫ ∂intervalLaw) :=
  Q_shift hd hS X hH hZ s

example {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    (hd : Data m ρ B r p q L u w (u ∘ F) ψ h)
    (hmax : Maximizes m ρ B u w (u ∘ F) ψ h) (hn : NormalEndpoint F ρ K)
    (ho : ∀ X, ‖J X‖ = ‖X‖) (hp : 1 ≤ p) (hp' : p ≤ 2) (hq : q ≤ 0)
    (hL : 1 ≤ L) (hε : r ≤ ε) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hG₀ : 0 ≤ G₀) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hw : ‖fderiv ℝ w 0‖ ≤ a) (hβ : |q+p^2-2*p| ≤ c)
    (hb : ∀ z ∈ Paired.segment, ‖h z‖ ≤ D*r)
    (hu : ∀ z ∈ Paired.segment, ContDiffAt ℝ 2 u (h z))
    (hdu : ∀ v, ‖v‖ ≤ ρ → HasFDerivAt u (innerSL ℝ (G v)) v)
    (hG : ∀ z ∈ Paired.segment, ContDiffAt ℝ 1 G (h z))
    (hgrad : ∀ z ∈ Paired.segment, ‖G (h z)‖ ≤ G₀)
    (hop : ∀ z ∈ Paired.segment, ‖fderiv ℝ G (h z)‖ ≤ C*L)
    (hcmp : Horizontal B r p q L A ε u w F h J d) :
    √(∫ z, ∑ i, ‖(fderiv ℝ G (h z) - ∫ y, fderiv ℝ G (h y) ∂intervalLaw)
      (e i)‖^2 ∂intervalLaw) ≤
      varianceConstant (Fintype.card ι) A B C ((2*a+‖d‖/2)*D) a c ((C+G₀)*K*D) * L * ε :=
  variance_of_horizontal e hd hmax hn ho hp hp' hq hL hε hA hB hC hD hK hG₀ ha hc
    hw hβ hb hu hdu hG hgrad hop hcmp

end Hessian

-- MA §§3.1–3.4. The initial field h is only measurable. No variance,
-- Euler equation, interior bound or representative is assumed for h.
example [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    (hρ : 0 < ρ) (hr : 0 < r) (hp : 1 ≤ p) (hp' : p ≤ 2) (hq : q ≤ 0)
    (hL : 1 ≤ L) (hε : r ≤ ε) (hε' : ε ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hG₀ : 0 ≤ G₀) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hgap : 2*(C*L) ≤ p*L*(1+B)) (hsmall : 2*r/√(1/3) ≤ ρ/2)
    (hn : NormalEndpoint F ρ K) (hzero : ∀ v, ‖v‖ ≤ ρ → F (0,v) = v)
    (ho : ∀ X, ‖J X‖ = ‖X‖)
    (hw : ContDiffAt ℝ 2 w 0) (hξ : ‖fderiv ℝ w 0‖ ≤ a)
    (hψ : ContDiffAt ℝ 2 ψ r) (hpos : 0 < ψ r)
    (hpr : p = r * deriv ψ r / ψ r)
    (hqr : q + p^2 - p = r^2 * deriv (deriv ψ) r / ψ r)
    (hβ : |q+p^2-2*p| ≤ c) (hD : m * Real.exp (w 0) * ψ r = L*r^2)
    (hU : Continuous u) (hG : Continuous G)
    (hu : ∀ v, ‖v‖ < ρ → ContDiffAt ℝ 2 u v)
    (hf : ∀ x, ‖x‖ < ρ → ∀ v, ‖v‖ < ρ → ContDiffAt ℝ 2 (u ∘ F) (x,v))
    (hdu : ∀ v, ‖v‖ ≤ 2*ρ → HasFDerivAt u (innerSL ℝ (G v)) v)
    (hsm : ∀ v, ‖v‖ < ρ → ContDiffAt ℝ ∞ G v)
    (hgrad : ∀ v, ‖v‖ < ρ → ‖G v‖ ≤ G₀)
    (hg : ∀ x y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → ‖G x - G y‖ ≤ C*L * ‖x - y‖)
    (hh : AEStronglyMeasurable h intervalLaw) (hm : (∫ z, h z ∂intervalLaw) = 0)
    (hb : ∀ᵐ z ∂intervalLaw, ‖h z‖ ≤ ρ)
    (hs : cost intervalLaw id B h = r^2)
    (hval : (∫ z, u (h z) ∂intervalLaw) - u 0 = L*r^2)
    (hmax : ∀ x : E, ‖x‖ < ρ → ∀ g : ℝ → E, Integrable g intervalLaw →
      (∫ z, g z ∂intervalLaw) = 0 → (∀ᵐ z ∂intervalLaw, ‖g z‖ ≤ ρ) →
      (∫ z, u (F (x,g z)) ∂intervalLaw) - u x ≤
        m * Real.exp (w x) * ψ (√(cost intervalLaw id B g)))
    (hcmp : ∀ g : ℝ → E, g =ᵐ[intervalLaw] h →
      (∀ z ∈ Paired.segment, ContDiffAt ℝ ∞ g z) →
      Data m ρ B r p q L u w (u ∘ F) ψ g → Maximizes m ρ B u w (u ∘ F) ψ g →
      Horizontal B r p q L A ε u w F g J d) :
    2 - p ≤ 2 * maxConstant B C (varianceConstant (Fintype.card ι) A B C
      ((2*a+‖d‖/2)*(2/√(1/3))) a c ((C+G₀)*K*(2/√(1/3)))) * ε :=
  max_scale_of_horizontal e hρ hr hp hp' hq hL hε hε' hA hB hC hK hG₀ ha hc
    hgap hsmall hn hzero ho hw hξ hψ hpos hpr hqr hβ hD hU hG hu hf hdu hsm
    hgrad hg hh hm hb hs hval hmax hcmp

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

-- MA §§3.2–3.3. Only the upper comparison and the pullback data,
-- including the original modulus, are given here.
example [CompleteSpace E] {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [CompactSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hd : Data m ρ B r p q L u w (u ∘ F) ψ h)
    (hm : Maximizes m ρ B u w (u ∘ F) ψ h)
    {M : Matrix ι ι ℂ} {Y W V : α → Matrix ι ι ℂ} {s R Ω₀ : ℝ}
    (hM : M.PosDef) (hs : 0 < s)
    (hY : ∀ z, (Y z).PosDef) (hW : ∀ z, star (W z) * W z = 1)
    (cY : Continuous Y) (cW : Continuous W) (cV : Continuous V)
    (hmean : (∫ z, V z ∂μ) = 0) (hV : ∀ z, ‖V z‖ ≤ R) (hR : R ≤ 1/2)
    (hmod : ∀ z, Real.log M.det.re - Real.log (Y z).det.re ≤ Ω₀)
    (hA : 0 ≤ A) (hsize : Fintype.card ι * (s-1) + Ω₀ + 8*Fintype.card ι*R^2 ≤ A*ε^2)
    (hop : s • M ≤ (C*L) • (1 : Matrix ι ι ℂ))
    (f : E ≃ₗ[ℝ] (ι → ℂ)) (hunit : ∀ X : E, ‖X‖ = 1 → matVal 1 (f X) = 1) :
    let T := fun z => W z * (1+V z)
    let N := ∫ z, star (T z) * Y z * T z ∂μ
    (∀ X : E, ‖X‖ = 1 → pairedQ B r p q L u w F h J d X ≤
      2*(matVal (s • M) (f X) - matVal N (f X))) →
    N.PosDef ∧ N ≤ s • M ∧ Horizontal B r p q L (2*A*C) ε u w F h J d :=
  horizontal_of_pullback hd hm hM hs hY hW cY cW cV hmean hV hR hmod hA hsize hop f hunit

-- The first variation in the center is evaluated without imposing a
-- mean-zero condition on the constant base vector X.
example [CompleteSpace E] (hd : Data m ρ B r p q L u w U ψ h)
    (hm : Maximizes m ρ B u w U ψ h) (X : E) :
    (∫ z, fderiv ℝ U (0,h z) (X,0) ∂intervalLaw) - fderiv ℝ u 0 X =
      L*r^2 * fderiv ℝ w 0 X :=
  center_first hd hm X

-- MA (3.12). The pointwise residual and budget are explicit.
example [CompleteSpace E] {Φ : ℝ → ℝ} {l b : ℝ}
    (hd : Data m ρ B r p q L u (Φ ∘ u) (u ∘ F) ψ h)
    (hmax : Maximizes m ρ B u (Φ ∘ u) (u ∘ F) ψ h)
    (hn : NormalEndpoint F ρ K) (hu : ∀ z ∈ Paired.segment, ContDiffAt ℝ 2 u (h z))
    (hΦ : ContDiffAt ℝ 2 Φ (u 0)) (hl : deriv Φ (u 0) = l)
    (hb : deriv (deriv Φ) (u 0) = -b*l)
    (ho : ∀ X, ‖J X‖ = ‖X‖) (hsk : ∀ X, ⟪X,J X⟫ = 0) (hj : ∀ X, J (J X) = -X)
    (X Y : E) (hX : ‖X‖ = 1) {N g α β δ err : ℝ}
    (hproj : fderiv ℝ (fderiv ℝ u) 0 X X + fderiv ℝ (fderiv ℝ u) 0 (J X) (J X) =
      2*(A-1) - fderiv ℝ u 0 Y)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hp : 1 ≤ p) (hp' : p ≤ 2) (hq : q ≤ 0)
    (hc : |q+p^2-2*p| ≤ c) (hD : 0 ≤ D) (hsize : ∀ z ∈ Paired.segment, ‖h z‖ ≤ D*r)
    (W : ℝ → E) (hw : ContinuousOn W Paired.segment) (T : E →L[ℝ] E)
    (hδ : 0 ≤ δ)
    (h₁ : ∀ z ∈ Paired.segment, ‖W z - fderiv ℝ F (0,h z) (Y,0) - T (h z)‖ ≤ α)
    (h₂ : ∀ z ∈ Paired.segment, ‖W z - fderiv ℝ F (0,h z) (Y,0)‖ ≤ β)
    (h₃ : ∀ z ∈ Paired.segment, ‖fderiv ℝ u (h z) - fderiv ℝ u 0‖ ≤ δ)
    (hC : 0 ≤ C) (hl' : 2*(C+1) ≤ l) (hb' : 2*C^2 ≤ b) :
    let ξ := fderiv ℝ (Φ ∘ u) 0
    let t := |ξ X|+|ξ (J X)|
    let k := correctionSize B D d
    let H := chosen J d ξ p h
    let P := fun U => ∫ z, endpointB (u ∘ F) h U (H U) z ∂intervalLaw
    2*(N-g) - (∫ z, fderiv ℝ u (h z) (W z) ∂intervalLaw) - err ≤ P X + P (J X) →
    L*r^2*(4*(4+c)*t*k + 2*(2+c)*k^2) + 2*(g-1) + err + (‖fderiv ℝ u 0‖*α + δ*β) ≤
      L*r^2 * (C*(1+t+(r+L⁻¹)*t^2)) →
    C*(r+L⁻¹)*t^2 ≤ 1 →
    pairedQ B r p q L u (Φ ∘ u) F h J d X ≤ 2*((1+l*(L*r^2))*A-N) :=
  compare_of_errors hd hmax hn hu hΦ hl hb ho hsk hj X Y hX hproj hB hL hp hp' hq hc
    hD hsize W hw T hδ h₁ h₂ h₃ hC hl' hb'

-- Arbitrary real directions in the full slice of MA §3.2, including the
-- case of zero second variation in either direction.
example [CompleteSpace E] (hd : Data m ρ B r p q L u w U ψ h)
    (hmax : Maximizes m ρ B u w U ψ h) (X Y : E)
    (hH : ContinuousOn H Paired.segment) (hZ : ContinuousOn Z Paired.segment)
    (hHm : (∫ z, H z ∂intervalLaw) = 0) (hZm : (∫ z, Z z ∂intervalLaw) = 0) :
    Qcross B r p q L u w U h X Y H Z ^ 2 ≤
      Q B r p q L u w U h X H * Q B r p q L u w U h Y Z :=
  Qcross_sq_le hd hmax X Y hH hZ hHm hZm
