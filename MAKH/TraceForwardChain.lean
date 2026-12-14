module

public import MAKH.FrozenChainAbsorb
public import MAKH.ViscIsometry

@[expose] public section

open Matrix Metric Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace MAKH.Frozen

variable {d ι V : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [Nonempty d] [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι]

variable {Y : Type*} [PseudoMetricSpace Y]
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- A single chart suffices to bound the second derivatives up to any
fixed geometric conversion factor M. H is allowed to vary with the
solution. The second conclusion applies only after global absorption. -/
theorem local_chain (e : OrthonormalBasis d ℝ V) (S : Set V)
    {c T C η s₀ r₀ L K M A₀ E₀ : ℝ}
    (hc : 0 < c) (hT : 0 < T) (hC : 0 < C) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ 1) (hL : 0 < L) (hr₀ : L*s₀ ≤ r₀)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hA₀ : 0 ≤ A₀) (hE₀ : 0 ≤ E₀)
    (Ω : ℝ → ℝ) (hm : MonotoneOn Ω (Icc 0 r₀)) (hΩ : ∀ t ∈ Ioc 0 r₀, 0 ≤ Ω t)
    (hi : IntegrableOn (fun t => Ω t / t) (Ioc 0 r₀)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ H₀ : ℝ, 0 ≤ H₀ → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (u : V → ℝ) (F : Y → ℝ) (ψ : V → Y) (G : V → ℝ) (b : ℝ)
      (E : V → Matrix ι ι ℂ) (W : V → Matrix d ι ℂ) (H : ℝ),
    let A := fun z => E z + project (W z) (hessian e u z)
    0 ≤ H →
    (∀ y z, dist y z ≤ r₀ → |F y - F z| ≤ Ω (dist y z)) →
    (∀ p ∈ S, (gram (W p)).map Complex.ofReal ∈ window d η) →
    (∀ p ∈ S, |F (ψ p) + b - G p| ≤ A₀) →
    (∀ p ∈ S, ‖E p - 1‖ ≤ E₀) →
    (∀ p ∈ S, ContinuousOn u (closedBall p s₀)) →
    (∀ p ∈ S, ∀ z ∈ ball p s₀, ContDiffAt ℝ 2 u z) →
    (∀ p ∈ S, ∀ z ∈ ball p s₀, ‖fderiv ℝ u z‖ ≤ K) →
    (∀ p ∈ S, ∀ z ∈ ball p s₀, dist (ψ z) (ψ p) ≤ L * dist z p) →
    (∀ p ∈ S, ∀ z ∈ ball p s₀, |G z - G p| ≤ C * dist z p) →
    (∀ p ∈ S, ∀ z ∈ ball p s₀, ‖E z - E p‖ ≤ C * (1+H) * dist z p) →
    (∀ p ∈ S, ∀ z ∈ ball p s₀,
      ‖project (W z) - project (W p)‖ ≤ C * dist z p) →
    (∀ p ∈ S, ∀ z ∈ ball p s₀, ‖hessian e u z‖ ≤ C * (1+H)) →
    (∀ p ∈ S, ∀ z ∈ ball p s₀,
      (A z).PosDef ∧ c ≤ (A z).det.re ∧ (A z).trace.re ≤ T) →
    (∀ p ∈ S, ∀ z ∈ ball p s₀,
      (A z).det.re = Real.exp (F (ψ z) + b - G z)) →
    (∀ x ∈ S, M * (‖Jet.d2 u x‖ + 1) ≤ C₀ + H/2) ∧
    (H ≤ H₀ → ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ δ → ‖Jet.d2 u x - Jet.d2 u y‖ < ε) := by
  obtain ⟨κ,J,hκ,hκ₁,hJ,hdef⟩ := frozen_defect (X := V) (M := Y) (ι := ι) (d := d) hc hT hC
  have hκ' : κ ≤ κ⁻¹ := hκ₁.le.trans ((one_le_inv₀ hκ).mpr hκ₁.le)
  have hη' : η ≤ η⁻¹ := hη₁.trans ((one_le_inv₀ hη).mpr hη₁)
  obtain ⟨hd,D,ν,hD,hν,hek⟩ := MAKH.ViscIsometry.frozen_pde e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2))
    (by positivity) (mul_le_mul hκ' (div_le_div_of_nonneg_right hη' zero_le_two)
      (by positivity) (by positivity))
  obtain ⟨τ,ht,ht',hsmall⟩ := choose_ratio D hν
  have ht₁ : τ < 1 := by linarith only [ht']
  let Z := (2 * Fintype.card d * (κ * (η/2)))⁻¹/τ^2
  let B := (A₀ + Fintype.card ι * κ⁻¹ * E₀) / (Fintype.card d * (κ * (η/2)))
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨s,hs,hss,habs⟩ := iteration_small_scale (τ := τ) (D := M * D) (C := Z*J) hs₀
  let R := L*s
  have hR : 0 < R := mul_pos hL hs
  have hR₀ : R ≤ r₀ := (mul_le_mul_of_nonneg_left hss hL.le).trans hr₀
  have hsub : Ioc 0 R ⊆ Ioc 0 r₀ := Ioc_subset_Ioc le_rfl hR₀
  have hm' := hm.mono (hsub.trans Ioc_subset_Icc_self)
  have hΩ' (t) (htm : t ∈ Ioc 0 R) := hΩ t (hsub htm)
  have hi' := hi.mono_set hsub
  let C₁ := M * (B + D * (2 * ((2*K+B/2)/s) + 2*Z *
      (Ω R + (∫ t in Ioc 0 R, Ω t / t) / |Real.log τ| + J*s/(1-τ))) + 1)
  refine ⟨max 1 C₁,lt_max_of_lt_left zero_lt_one,?_⟩
  intro H₀ hH₀ ε hε
  let μ := residuals Ω R s τ (J*(1+H₀))
  obtain ⟨hnn,hsum,_⟩ := residuals_sum hR hs ht ht₁ (show 0 ≤ J*(1+H₀) by positivity)
    hm' hΩ' hi'
  obtain ⟨δ,hδ,heq⟩ := chain_equicontinuous (ι := ι) e hd hek hκ hκ₁.le hη hs
    (hss.trans hs₁) ht ht' hν hsmall hK hB μ hnn hsum S ε hε
  refine ⟨δ,hδ,?_⟩
  intro u F ψ G b E W H A hH hF hw hval hE₀' hu hdu hg hψ hG hE hW hN hA he
  let f₀ := fun p => F (ψ p) + b - G p
  have hb (p) (hp : p ∈ S) : (|f₀ p| + Fintype.card ι * κ⁻¹ * ‖E p - 1‖) /
      (Fintype.card d * (κ * (η/2))) ≤ B :=
    div_le_div_of_nonneg_right (add_le_add (hval p hp)
      (mul_le_mul_of_nonneg_left (hE₀' p hp) (by positivity))) (by positivity)
  have hu' (p) (hp : p ∈ S) := (hu p hp).mono (closedBall_subset_closedBall hss)
  have hdu' (p) (hp : p ∈ S) (z) (hz : z ∈ ball p s) :=
    hdu p hp z (ball_subset_ball hss hz)
  have hg' (p) (hp : p ∈ S) (z) (hz : z ∈ ball p s) :=
    hg p hp z (ball_subset_ball hss hz)
  have hres (p) (hp : p ∈ S) (i : ℕ) (z) (hz : z ∈ ball p (s*τ^i)) :
      |op κ (E p) (W p) (hessian e u z) - f₀ p| ≤
        Ω (R*τ^i) + J*(1+H)*(s*τ^i) := by
    have hsi : s*τ^i ≤ s₀ :=
      (mul_le_of_le_one_right hs.le (pow_le_one₀ ht.le ht₁.le)).trans hss
    have hball := ball_subset_ball (x := p) hsi
    have hh := (hdef p (s*τ^i) H r₀ L b ψ F G Ω E W (hessian e u)
      (by positivity) hH ((mul_le_mul_of_nonneg_left hsi hL.le).trans hr₀) hm hF
      (fun y hy => (hψ p hp y (hball hy)).trans (mul_le_mul_of_nonneg_left
        (mem_ball.mp hy).le hL.le))
      (fun y hy => hG p hp y (hball hy)) (fun y hy => hE p hp y (hball hy))
      (fun y hy => hW p hp y (hball hy)) (fun y hy => hN p hp y (hball hy))
      (fun y hy => hA p hp y (hball hy)) (fun y hy => he p hp y (hball hy))).1 z hz
    have he' : Real.log (A p).det.re = f₀ p := by
      rw [he p hp p (mem_ball_self hs₀),Real.log_exp]
    rw [← he',show R*τ^i = L*(s*τ^i) from mul_assoc _ _ _]
    exact hh
  constructor
  · intro p hp
    let μ' := residuals Ω R s τ (J*(1+H))
    obtain ⟨_,hsum',hts⟩ := residuals_sum hR hs ht ht₁ (show 0 ≤ J*(1+H) by positivity)
      hm' hΩ' hi'
    have hloc (i : ℕ) (z) (hz : z ∈ ball p (s*τ^i)) :
        |op κ (E p) (W p) (hessian e u z) - f₀ p| ≤ μ' i := by
      unfold μ' residuals
      rw [mul_assoc (J*(1+H))]
      exact hres p hp i z hz
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hub⟩ :=
      hessian_chain_bound e hd hek (E p) hκ hκ₁.le hη (hw p hp) u p (f₀ p) hs
        (hss.trans hs₁) ht ht' hν hsmall (hb p hp) (hu' p hp) (hdu' p hp) (hg' p hp)
        μ' hloc hD hsum'
    have hzt : 0 ≤ 2*Z := by unfold Z; positivity
    have htot := hub.2.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hts hzt) _) hD) _)
    refine (mul_le_mul_of_nonneg_left (add_le_add_left htot 1) hM).trans ?_
    have ha := mul_le_mul_of_nonneg_right habs hH
    apply le_trans _ (add_le_add_left (le_max_right 1 C₁) (H/2))
    unfold C₁
    simp only [div_eq_mul_inv] at ha ⊢
    linarith only [ha]
  intro hbound
  refine heq u f₀ E W hw hb hu' hdu' hg' ?_
  intro p hp i z hz
  refine (hres p hp i z hz).trans ?_
  unfold μ residuals
  rw [mul_assoc (J*(1+H₀))]
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right hbound _) hJ.le) (by positivity)) _

end MAKH.Frozen
