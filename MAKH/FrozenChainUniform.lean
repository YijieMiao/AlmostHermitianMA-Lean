module

public import MAKH.FrozenChainPoint

@[expose] public section

open Matrix Metric Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace MAKH.Frozen

variable {d ι V : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [Nonempty d] [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι]

/-- MA L1922–1942. A common sequence of PDE residual bounds yields a single
radius before the function, frozen values and frame are chosen. The approximating
polynomials are constructed in the proof. -/
theorem chain_equicontinuous (e : OrthonormalBasis d ℝ V)
    {κ η D ν : ℝ}
    (hd : DirichletOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)))
    (hek : EKOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)) D ν)
    (hκ : 0 < κ) (h₁ : κ ≤ 1) (hη : 0 < η)
    {s τ K B : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (ht : 0 < τ) (ht' : τ < 1/4) (hν : 0 < ν) (hsmall : D * τ^ν ≤ 1/2)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (μ : ℕ → ℝ) (hpos : ∀ i, 0 ≤ μ i) (hμ : Summable μ)
    (S : Set V) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (u : V → ℝ) (f₀ : V → ℝ) (E : V → Matrix ι ι ℂ) (W : V → Matrix d ι ℂ),
      (∀ p ∈ S, (gram (W p)).map Complex.ofReal ∈ window d η) →
      (∀ p ∈ S, (|f₀ p| + Fintype.card ι * κ⁻¹ * ‖E p - 1‖) /
        (Fintype.card d * (κ * (η/2))) ≤ B) →
      (∀ p ∈ S, ContinuousOn u (closedBall p s)) →
      (∀ p ∈ S, ∀ z ∈ ball p s, ContDiffAt ℝ 2 u z) →
      (∀ p ∈ S, ∀ z ∈ ball p s, ‖fderiv ℝ u z‖ ≤ K) →
      (∀ p ∈ S, ∀ i, ∀ z ∈ ball p (s*τ^i), |op κ (E p) (W p) (hessian e u z) - f₀ p| ≤ μ i) →
      ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ δ → ‖Jet.d2 u x - Jet.d2 u y‖ < ε := by
  let C := (2 * Fintype.card d * (κ * (η/2)))⁻¹
  let a := errors ((2*K+B/2)/s) (C/τ^2) μ
  have ht1 : τ < 1 := by linarith only [ht']
  have hC : 0 < C := by unfold C; positivity
  have ha : 0 ≤ (2*K+B/2)/s := by positivity
  have hcτ : 0 ≤ C/τ^2 := by positivity
  have hsum : Summable a := (errors_sum ha hcτ hpos hμ).1
  obtain ⟨δ,hδ,he⟩ := Jet.jets_equicontinuous (S := S) (D := D) hs ht ht1
    (errors_nonneg ha hcτ hpos) hsum ε hε
  refine ⟨δ,hδ,?_⟩
  intro u f₀ E W hw hb hu hdu hg hr
  have hc (p : V) : ∃ (c : ℕ → ℝ) (L : ℕ → V →L[ℝ] ℝ) (A : ℕ → V →L[ℝ] V →L[ℝ] ℝ),
      p ∈ S → (∀ i v w, A i v w = A i w v) ∧
        (∀ i, ∀ z ∈ ball p (s*τ^i), |u z - Jet.poly p (c i) (L i) (A i) z| ≤ a i * (s*τ^i)^2) ∧
        (∀ i, ‖A (i+1) - A i‖ ≤ D * a i) := by
    by_cases hp : p ∈ S
    · obtain ⟨c,L,A,_,_,_,_,hsym,_,herr,hstep⟩ := polynomial_chain_at e hd hek (E p)
        hκ h₁ hη (hw p hp) u p (f₀ p) hs hs₁ ht ht' hν hsmall (hb p hp)
        (hu p hp) (hdu p hp) (hg p hp) μ (hr p hp)
      exact ⟨c,L,A,fun _ => ⟨hsym,herr,hstep⟩⟩
    exact ⟨0,0,0,fun h => (hp h).elim⟩
  choose c L A h using hc
  exact he u c L A hdu (fun p hp => (h p hp).1)
    (fun p hp => (h p hp).2.1) (fun p hp => (h p hp).2.2)

/-- The right hand side of MA (4.1) on all radii. R is the scaled initial
radius; J is the Lipschitz coefficient including the contribution of H. -/
noncomputable def residuals (Ω : ℝ → ℝ) (R s τ J : ℝ) (i : ℕ) : ℝ :=
  Ω (R * τ^i) + J * s * τ^i

/-- Positive nondecreasing Dini data suffice. There is no doubling requirement. -/
theorem residuals_sum {Ω : ℝ → ℝ} {R s τ J : ℝ}
    (hR : 0 < R) (hs : 0 < s) (ht : 0 < τ) (ht' : τ < 1) (hJ : 0 ≤ J)
    (hm : MonotoneOn Ω (Ioc 0 R)) (hΩ : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hi : IntegrableOn (fun t => Ω t / t) (Ioc 0 R)) :
    (∀ i, 0 ≤ residuals Ω R s τ J i) ∧ Summable (residuals Ω R s τ J) ∧
    (∑' i, residuals Ω R s τ J i) ≤ Ω R + (∫ t in Ioc 0 R, Ω t / t) / |Real.log τ| +
      J * s / (1-τ) := by
  obtain ⟨hsum,hbound⟩ := dini_geometric_sum hR ht ht' hm hΩ hi
  have hgeo := (summable_geometric_of_lt_one ht.le ht').mul_left (J*s)
  refine ⟨?_,hsum.add hgeo,?_⟩
  · intro i
    exact add_nonneg (hΩ _ ⟨mul_pos hR (pow_pos ht i),
      mul_le_of_le_one_right hR.le (pow_le_one₀ ht.le ht'.le)⟩) (by positivity)
  · unfold residuals
    rw [hsum.tsum_add hgeo,tsum_mul_left,tsum_geometric_of_lt_one ht.le ht',
      div_eq_mul_inv (J*s)]
    exact add_le_add_left hbound _

end MAKH.Frozen
