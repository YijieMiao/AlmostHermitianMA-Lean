module

public import MAKH.FrozenChainAbsorb

@[expose] public section

open Matrix Metric Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace MAKH.Frozen

variable {d ι V : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [Nonempty d] [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι]

variable {X Y : Type*} [PseudoMetricSpace Y]

/-- Actual chartwise covariant Hessian values over all centres in all charts. -/
def chartValues (S : X → Set V) (u : X → V → ℝ)
    (Γ : X → V → V →L[ℝ] V →L[ℝ] V) (Q : X → V → V →L[ℝ] V) : Set ℝ :=
  hessianValues (fun i : Σ x, S x => u i.1) (fun i => (i.2 : V))
    (fun i => Γ i.1 i.2) (fun i => Q i.1 i.2)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- MA §4.1 in arbitrary chart families. The two PDE inputs concern only unit
balls with constant coefficients. The only assumed finiteness of the covariant
Hessian is for an individual member. Neither frozen residuals nor a sequence of
approximants is a hypothesis. The output constant precedes the chart and solution.
A modulus is chosen on each prescribed set of centres before choosing the solution. -/
theorem chart_estimates (e : OrthonormalBasis d ℝ V)
    (hpde : ∀ l L : ℝ, 0 < l → l ≤ L → DirichletOnUnit e l L ∧
      ∃ D ν : ℝ, 0 ≤ D ∧ 0 < ν ∧ EKOnUnit e l L D ν)
    (S : X → Set V) (hne : ∃ x p, p ∈ S x)
    {c T C η s₀ r₀ L K M N A₀ E₀ : ℝ}
    (hc : 0 < c) (hT : 0 < T) (hC : 0 < C) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ 1) (hL : 0 < L) (hr₀ : L*s₀ ≤ r₀)
    (hK : 0 ≤ K) (hA₀ : 0 ≤ A₀) (hE₀ : 0 ≤ E₀)
    (Ω : ℝ → ℝ) (hm : MonotoneOn Ω (Icc 0 r₀)) (hΩ : ∀ t ∈ Ioc 0 r₀, 0 ≤ Ω t)
    (hi : IntegrableOn (fun t => Ω t / t) (Ioc 0 r₀)) :
    ∃ H₀ : ℝ, ∀ j : X, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (u : X → V → ℝ) (F : Y → ℝ) (ψ : X → V → Y) (G : X → V → ℝ) (b : ℝ)
      (E : X → V → Matrix ι ι ℂ) (W : X → V → Matrix d ι ℂ)
      (Γ : X → V → V →L[ℝ] V →L[ℝ] V) (Q : X → V → V →L[ℝ] V),
    let H := sSup (chartValues S u Γ Q)
    let A := fun x z => E x z + project (W x z) (hessian e (u x) z)
    BddAbove (chartValues S u Γ Q) →
    (∀ y z, dist y z ≤ r₀ → |F y - F z| ≤ Ω (dist y z)) →
    (∀ x p, p ∈ S x → ‖Q x p‖ ≤ M) →
    (∀ x p, p ∈ S x → ‖Γ x p‖ ≤ N) →
    (∀ x p, p ∈ S x → (gram (W x p)).map Complex.ofReal ∈ window d η) →
    (∀ x p, p ∈ S x → |F (ψ x p) + b - G x p| ≤ A₀) →
    (∀ x p, p ∈ S x → ‖E x p - 1‖ ≤ E₀) →
    (∀ x p, p ∈ S x → ContinuousOn (u x) (closedBall p s₀)) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s₀, ContDiffAt ℝ 2 (u x) z) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s₀, ‖fderiv ℝ (u x) z‖ ≤ K) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s₀, dist (ψ x z) (ψ x p) ≤ L * dist z p) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s₀, |G x z - G x p| ≤ C * dist z p) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s₀, ‖E x z - E x p‖ ≤ C * (1+H) * dist z p) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s₀,
      ‖project (W x z) - project (W x p)‖ ≤ C * dist z p) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s₀, ‖hessian e (u x) z‖ ≤ C * (1+H)) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s₀,
      (A x z).PosDef ∧ c ≤ (A x z).det.re ∧ (A x z).trace.re ≤ T) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s₀,
      (A x z).det.re = Real.exp (F (ψ x z) + b - G x z)) →
    H ≤ H₀ ∧ ∀ x ∈ S j, ∀ y ∈ S j, dist x y ≤ δ → ‖Jet.d2 (u j) x - Jet.d2 (u j) y‖ < ε := by
  obtain ⟨κ,J,hκ,hκ₁,hJ,hdef⟩ := frozen_defect (X := V) (M := Y) (ι := ι) (d := d) hc hT hC
  have hκ' : κ ≤ κ⁻¹ := hκ₁.le.trans ((one_le_inv₀ hκ).mpr hκ₁.le)
  have hη' : η ≤ η⁻¹ := hη₁.trans ((one_le_inv₀ hη).mpr hη₁)
  obtain ⟨hd,D,ν,hD,hν,hek⟩ := hpde (κ * (η/2)) (κ⁻¹ * (η⁻¹/2))
    (by positivity) (mul_le_mul hκ' (div_le_div_of_nonneg_right hη' zero_le_two)
      (by positivity) (by positivity))
  obtain ⟨τ,ht,ht',hsmall⟩ := choose_ratio D hν
  have ht₁ : τ < 1 := by linarith only [ht']
  let Z := (2 * Fintype.card d * (κ * (η/2)))⁻¹/τ^2
  let B := (A₀ + Fintype.card ι * κ⁻¹ * E₀) / (Fintype.card d * (κ * (η/2)))
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨s,hs,hss,habs⟩ := iteration_small_scale (τ := τ) (D := M^2 * D) (C := Z*J) hs₀
  let R := L*s
  have hR : 0 < R := mul_pos hL hs
  have hR₀ : R ≤ r₀ := (mul_le_mul_of_nonneg_left hss hL.le).trans hr₀
  have hsub : Ioc 0 R ⊆ Ioc 0 r₀ := Ioc_subset_Ioc le_rfl hR₀
  have hm' := hm.mono (hsub.trans Ioc_subset_Icc_self)
  have hΩ' (t) (htm : t ∈ Ioc 0 R) := hΩ t (hsub htm)
  have hi' := hi.mono_set hsub
  let H₁ := 2 * (M^2 * (B + D * (2 * ((2*K+B/2)/s) + 2*Z *
      (Ω R + (∫ t in Ioc 0 R, Ω t / t) / |Real.log τ| + J*s/(1-τ))) + K*N))
  let H₀ := max 0 H₁
  have hH₀ : 0 ≤ H₀ := le_max_left _ _
  let μ := residuals Ω R s τ (J*(1+H₀))
  obtain ⟨hnn,hsum,_⟩ := residuals_sum hR hs ht ht₁ (show 0 ≤ J*(1+H₀) by positivity)
    hm' hΩ' hi'
  refine ⟨H₀,?_⟩
  intro j ε hε
  obtain ⟨δ,hδ,heq⟩ := chain_equicontinuous (ι := ι) e hd hek hκ hκ₁.le hη hs
    (hss.trans hs₁) ht ht' hν hsmall hK hB μ hnn hsum (S j) ε hε
  refine ⟨δ,hδ,?_⟩
  intro u F ψ G b E W Γ Q H A hfin hF hQ hΓ hw hval hE₀' hu hdu hg hψ hG hE hW hN hA he
  obtain ⟨x₀,p₀,hp₀⟩ := hne
  let I := Σ x, S x
  let i₀ : I := ⟨x₀,p₀,hp₀⟩
  let _ : Nonempty I := ⟨i₀⟩
  have hH : 0 ≤ H := by
    refine le_csSup hfin ?_
    refine ⟨i₀,0,0,by simp,by simp,?_⟩
    simp [Chart.realHessian]
  let f₀ := fun x p => F (ψ x p) + b - G x p
  have hb (x p) (hp : p ∈ S x) : (|f₀ x p| + Fintype.card ι * κ⁻¹ * ‖E x p - 1‖) /
      (Fintype.card d * (κ * (η/2))) ≤ B :=
    div_le_div_of_nonneg_right (add_le_add (hval x p hp)
      (mul_le_mul_of_nonneg_left (hE₀' x p hp) (by positivity))) (by positivity)
  have hu' (x p) (hp : p ∈ S x) := (hu x p hp).mono (closedBall_subset_closedBall hss)
  have hdu' (x p) (hp : p ∈ S x) (z) (hz : z ∈ ball p s) :=
    hdu x p hp z (ball_subset_ball hss hz)
  have hg' (x p) (hp : p ∈ S x) (z) (hz : z ∈ ball p s) :=
    hg x p hp z (ball_subset_ball hss hz)
  have hres (x p) (hp : p ∈ S x) (i : ℕ) (z) (hz : z ∈ ball p (s*τ^i)) :
      |op κ (E x p) (W x p) (hessian e (u x) z) - f₀ x p| ≤
        Ω (R*τ^i) + J*(1+H)*(s*τ^i) := by
    have hsi : s*τ^i ≤ s₀ :=
      (mul_le_of_le_one_right hs.le (pow_le_one₀ ht.le ht₁.le)).trans hss
    have hball := ball_subset_ball (x := p) hsi
    have hh := (hdef p (s*τ^i) H r₀ L b (ψ x) F (G x) Ω (E x) (W x) (hessian e (u x))
      (by positivity) hH ((mul_le_mul_of_nonneg_left hsi hL.le).trans hr₀) hm hF
      (fun y hy => (hψ x p hp y (hball hy)).trans (mul_le_mul_of_nonneg_left
        (mem_ball.mp hy).le hL.le))
      (fun y hy => hG x p hp y (hball hy)) (fun y hy => hE x p hp y (hball hy))
      (fun y hy => hW x p hp y (hball hy)) (fun y hy => hN x p hp y (hball hy))
      (fun y hy => hA x p hp y (hball hy)) (fun y hy => he x p hp y (hball hy))).1 z hz
    have he' : Real.log (A x p).det.re = f₀ x p := by
      rw [he x p hp p (mem_ball_self hs₀),Real.log_exp]
    rw [← he',show R*τ^i = L*(s*τ^i) from mul_assoc _ _ _]
    exact hh
  have hfinal : H ≤ H₁ :=
    chain_absorb e hd hek hκ hκ₁.le hη hD hs (hss.trans hs₁) ht ht' hν hsmall hR hJ.le
      habs Ω hm' hΩ' hi' (fun i : I => (i.2 : V)) (fun i => u i.1)
      (fun i => f₀ i.1 i.2) (fun i => E i.1 i.2) (fun i => W i.1 i.2)
      (fun i => Γ i.1 i.2) (fun i => Q i.1 i.2)
      (fun i => hQ _ _ i.2.2) (fun i => hΓ _ _ i.2.2)
      (fun i => hw _ _ i.2.2) (fun i => hb _ _ i.2.2)
      (fun i => hu' _ _ i.2.2) (fun i => hdu' _ _ i.2.2) (fun i => hg' _ _ i.2.2)
      hfin (fun i => hres _ _ i.2.2)
  have hbound : H ≤ H₀ := hfinal.trans (le_max_right _ _)
  refine ⟨hbound,heq (u j) (f₀ j) (E j) (W j) (hw j) (hb j) (hu' j) (hdu' j) (hg' j) ?_⟩
  intro p hp i z hz
  refine (hres j p hp i z hz).trans ?_
  unfold μ residuals
  rw [mul_assoc (J*(1+H₀))]
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right hbound _) hJ.le) (by positivity)) _

end MAKH.Frozen
