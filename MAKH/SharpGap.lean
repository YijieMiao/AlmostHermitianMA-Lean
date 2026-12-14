module
public import MAKH.SharpFamily
public import MAKH.PerronGap

@[expose] public section
noncomputable section
namespace MAKH.Sharp

open Matrix Set Metric MeasureTheory MAKH MAKH.Frozen MAKH.Sharp
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal
variable {m : ℕ} {ι X Y : Type*} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace Y]
local notation "d" => Fin (m+1)
local notation "V" => EuclideanSpace ℝ (Fin (m+1))

/-- Reduction of exact Hölder recovery in the chart family to a uniform
one-sided difference bound for the continuous Perron class. The bound
is an open analytic input, not an assumption on the MA potentials. -/
theorem exact_of_gap
    (hstep : ∀ l L : ℝ, 0 < l → l ≤ L → ∃ ρ C : ℝ, 1/8 < ρ ∧ ρ < 1/4 ∧ 0 ≤ C ∧
      ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
      ∀ u : V → ℝ, ContinuousOn u (ball 0 1) →
      Perron.IsSubsolution (EuclideanSpace.basisFun d ℝ) G u →
      Perron.IsSupersolution (EuclideanSpace.basisFun d ℝ) G u →
      Frozen.SmoothApprox (EuclideanSpace.basisFun d ℝ) G u →
      (∀ y ∈ ball (0:V) 1, |u y| ≤ 1) →
      ∀ j : ℕ, Perron.Oscillation.Gap u ((1/16)*(1/2)^j) (C*ρ^j))
    (S : X → Set V) (j : X) (p : V) {R : ℝ} (hR : 0 < R) (hp : closedBall p R ⊆ S j)
    {c T C η s L K M N₀ A₀ E₀ : ℝ}
    (hc : 0 < c) (hT : 0 < T) (hC : 0 < C) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hs : 0 < s) (hs₁ : s ≤ 1) (hr : 2*R < s) (hL : 0 < L)
    (hK : 0 ≤ K) (hM : 0 < M) (hN : 0 ≤ N₀) (hA₀ : 0 ≤ A₀) (hE₀ : 0 ≤ E₀)
    {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1) (B U : ℝ≥0) :
    ∃ D : ℝ≥0,
    ∀ (u : X → V → ℝ) (F : Y → ℝ) (ψ : X → V → Y) (G : X → V → ℝ) (b : ℝ)
      (E : X → V → Matrix ι ι ℂ) (W : X → V → Matrix d ι ℂ)
      (Γ : X → V → V →L[ℝ] V →L[ℝ] V) (Q : X → V → V →L[ℝ] V),
    let H := sSup (chartValues S u Γ Q)
    let A := fun x z => E x z + project (W x z) (N (u x) z)
    BddAbove (chartValues S u Γ Q) →
    HolderWith B α F →
    (∀ x p, p ∈ S x → ‖Q x p‖ ≤ M) →
    (∀ x p, p ∈ S x → ‖Γ x p‖ ≤ N₀) →
    (∀ x p, p ∈ S x → (gram (W x p)).map Complex.ofReal ∈ window d η) →
    (∀ x p, p ∈ S x → |F (ψ x p) + b - G x p| ≤ A₀) →
    (∀ x p, p ∈ S x → ‖E x p - 1‖ ≤ E₀) →
    (∀ x p, p ∈ S x → ContinuousOn (u x) (closedBall p s)) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s, ContDiffAt ℝ 3 (u x) z) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s, ‖fderiv ℝ (u x) z‖ ≤ K) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s, dist (ψ x z) (ψ x p) ≤ L * dist z p) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s, |G x z - G x p| ≤ C * dist z p) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s, ‖E x z - E x p‖ ≤ C * (1+H) * dist z p) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s, ‖project (W x z) - project (W x p)‖ ≤ C * dist z p) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s, ‖N (u x) z‖ ≤ C * (1+H)) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s,
      (A x z).PosDef ∧ c ≤ (A x z).det.re ∧ (A x z).trace.re ≤ T) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s, (A x z).det.re = Real.exp (F (ψ x z) + b - G x z)) →
    (∀ z ∈ closedBall p R, ‖project (W j z)‖ ≤ C) →
    (∀ z ∈ closedBall p R, ∀ v, ‖v‖ ≤ 1 → ∃ w, ‖w‖ ≤ 1 ∧ M • Q j z w = v) →
    (∀ z ∈ closedBall p R, |u j z| ≤ U) →
    HolderOnWith D α (Jet.d2 (u j)) (closedBall p (R/2))
    := by
  refine exact_chart (ι:=ι) (Y:=Y) ?_ S j p hR hp hc hT hC hη hη₁ hs hs₁ hr hL hK hM hN
    hA₀ hE₀ hα hα' B U
  intro l L hl hlL
  obtain ⟨ρ,C',hρ,hρ',hC',hgap⟩ := hstep l L hl hlL
  obtain ⟨D,ν,hD,hν,hdir,hek⟩ := Perron.Oscillation.pde_of_gap _ hl hρ hρ' hC' hgap
  exact ⟨hdir,D,ν,hD.le,hν,hek⟩

end MAKH.Sharp
