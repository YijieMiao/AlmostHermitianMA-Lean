module

public import MAKH.FrozenChainPDE

@[expose] public section

open Matrix Metric Set Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace MAKH.Frozen

variable {d ι V : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The actual scalar sequence in (4.2). c already includes the factor τ⁻². -/
noncomputable def errors (a c : ℝ) (μ : ℕ → ℝ) : ℕ → ℝ
  | 0 => a
  | i+1 => errors a c μ i / 2 + c * μ i

theorem errors_nonneg {a c : ℝ} {μ : ℕ → ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hμ : ∀ i, 0 ≤ μ i) (i : ℕ) : 0 ≤ errors a c μ i := by
  induction i with
  | zero => exact ha
  | succ i ih =>
    exact add_nonneg (div_nonneg ih zero_le_two) (mul_nonneg hc (hμ i))

theorem errors_sum {a c : ℝ} {μ : ℕ → ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hμ : ∀ i, 0 ≤ μ i) (hs : Summable μ) :
    Summable (errors a c μ) ∧ (∑' i, errors a c μ i) ≤ 2*a + 2*c*∑' i, μ i :=
  iteration_sum (errors_nonneg ha hc hμ) hμ hc hs (fun _ => le_rfl)

private theorem chain_choice {T : Type*} (p : ℕ → T → Prop) (R : ℕ → T → T → Prop)
    (x : T) (hx : p 0 x) (step : ∀ i y, p i y → ∃ z, p (i+1) z ∧ R i y z) :
    ∃ f : ℕ → T, f 0 = x ∧ (∀ i, p i (f i)) ∧ ∀ i, R i (f i) (f (i+1)) := by
  let next (i : ℕ) (y : {y // p i y}) : {z // p (i+1) z} :=
    ⟨(step i y.1 y.2).choose,(step i y.1 y.2).choose_spec.1⟩
  let f : ∀ i, {y // p i y} := Nat.rec (motive := fun i => {y // p i y}) ⟨x,hx⟩ next
  exact ⟨fun i => (f i).1,rfl,fun i => (f i).2,fun i => (step i (f i).1 (f i).2).choose_spec.2⟩

variable [Nonempty d] [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι]

/-- MA L1811–1880. Construction at every scale, from the unit-ball PDE
inputs alone and a residual bound. No polynomial, error sequence, comparison
solution, or extension of a derivative to the boundary is supplied by the caller.
B is an arbitrary upper bound, allowing uniform choices for different centres. -/
theorem polynomial_chain (e : OrthonormalBasis d ℝ V)
    {κ η D ν : ℝ}
    (hd : DirichletOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)))
    (hek : EKOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)) D ν)
    (E : Matrix ι ι ℂ) {W : Matrix d ι ℂ}
    (hκ : 0 < κ) (h₁ : κ ≤ 1) (hη : 0 < η)
    (hw : (gram W).map Complex.ofReal ∈ window d η)
    (u : V → ℝ) (f₀ : ℝ) {s τ K B : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (ht : 0 < τ) (ht' : τ < 1/4) (hν : 0 < ν) (hsmall : D * τ^ν ≤ 1/2)
    (hB : (|f₀| + Fintype.card ι * κ⁻¹ * ‖E - 1‖) /
      (Fintype.card d * (κ * (η/2))) ≤ B)
    (hu : ContinuousOn u (closedBall 0 s))
    (hdu : ∀ z ∈ ball (0:V) s, ContDiffAt ℝ 2 u z)
    (hg : ∀ z ∈ ball (0:V) s, ‖fderiv ℝ u z‖ ≤ K)
    (μ : ℕ → ℝ)
    (hr : ∀ i, ∀ z ∈ ball (0:V) (s*τ^i), |op κ E W (hessian e u z) - f₀| ≤ μ i) :
    let C := (2 * Fintype.card d * (κ * (η/2)))⁻¹
    let a := errors ((2*K+B/2)/s) (C/τ^2) μ
    ∃ (c : ℕ → ℝ) (L : ℕ → V →L[ℝ] ℝ) (A : ℕ → V →L[ℝ] V →L[ℝ] ℝ),
      c 0 = u 0 ∧ L 0 = fderiv ℝ u 0 ∧
      (∃ t : ℝ, |t| ≤ B ∧ A 0 = t • innerSL ℝ) ∧ ‖A 0‖ ≤ B ∧
      (∀ i v w, A i v w = A i w v) ∧
      (∀ i x, op κ E W (hessian e (Jet.poly 0 (c i) (L i) (A i)) x) = f₀) ∧
      (∀ i, ∀ z ∈ ball (0:V) (s*τ^i),
        |u z - Jet.poly 0 (c i) (L i) (A i) z| ≤ a i * (s*τ^i)^2) ∧
      (∀ i, ‖A (i+1) - A i‖ ≤ D * a i) := by
  intro C a
  have ht1 : τ ≤ 1 := by linarith only [ht']
  have hC : 0 < C := by unfold C; positivity
  have hc : 1 ≤ 2 * Fintype.card d * (κ * (η/2)) * C := (mul_inv_cancel₀ (by positivity)).ge
  have hK := (norm_nonneg _).trans (hg 0 (mem_ball_self hs))
  have hB₀ : 0 ≤ B := le_trans (by positivity) hB
  have hμ (i) : 0 ≤ μ i := (abs_nonneg _).trans (hr i 0 (mem_ball_self (by positivity)))
  have ha (i) : 0 ≤ a i := errors_nonneg (by positivity) (by positivity) hμ i
  let T := ℝ × (V →L[ℝ] ℝ) × (V →L[ℝ] V →L[ℝ] ℝ)
  let P := fun v : T => Jet.poly (0:V) v.1 v.2.1 v.2.2
  let p := fun (i : ℕ) (v : T) =>
    (∀ z w, v.2.2 z w = v.2.2 w z) ∧
    (∀ x, op κ E W (hessian e (P v) x) = f₀) ∧
    (∀ z ∈ ball (0:V) (s*τ^i), |u z - P v z| ≤ a i * (s*τ^i)^2)
  let R := fun (i : ℕ) (v w : T) => ‖w.2.2 - v.2.2‖ ≤ D * a i
  obtain ⟨t,htB,hA,hF,_⟩ := initial_polynomial e u 0 E hκ h₁ hη hw f₀ hs hs₁
    (fun z hz => (hdu z hz).differentiableAt (by simp)) hg
  let v₀ : T := (u 0, fderiv ℝ u 0, t • innerSL ℝ)
  have hp₀ : p 0 v₀ := by
    refine ⟨?_,fun x => (hF x).2,?_⟩
    · intro z w
      change t * inner ℝ z w = t * inner ℝ w z
      rw [real_inner_comm]
    · rw [pow_zero,mul_one]
      exact initial_error u 0 _ hs hs₁
        (fun z hz => (hdu z hz).differentiableAt (by simp)) hg (hA.trans hB)
  have step (i : ℕ) (v : T) (hv : p i v) : ∃ w, p (i+1) w ∧ R i v w := by
    let r := s * τ^i
    have hr₀ : 0 < r := by unfold r; positivity
    have hr₁ : r ≤ s := mul_le_of_le_one_right hs.le (pow_le_one₀ ht.le ht1)
    have hu' := hu.mono (closedBall_subset_closedBall hr₁)
    have hp' : ContinuousOn (P v) (closedBall 0 r) := by unfold P Jet.poly; fun_prop
    obtain ⟨g,hg₀,hb,hreg,he,_,hD,hmod⟩ :=
      comparison_exists e hd hek E hκ h₁ hη hw u (P v) hr₀ (ha i) hu' hp' hv.2.2
    obtain ⟨hsym,hP,hinc,herr⟩ := improve e E hκ h₁ hη hw u g f₀ v.1 v.2.1 v.2.2 hv.1
      hr₀ ht (by linarith only [ht']) (ha i) hν hsmall hc hu'
      (fun z hz => hdu z (ball_subset_ball hr₁ hz)) hg₀ hreg hD hmod (hv.2.1 0) (hr i) hb
      (fun y hy => (he y hy).trans (hv.2.1 0))
    refine ⟨(v.1 + r^2*g 0,v.2.1 + r • fderiv ℝ g 0,v.2.2 + Jet.d2 g 0),
      ⟨hsym,fun x => (hP x).2,?_⟩,hinc⟩
    rw [pow_succ,← mul_assoc]
    exact herr
  obtain ⟨f,h0,hp,hstep⟩ := chain_choice p R v₀ hp₀ step
  refine ⟨fun i => (f i).1,fun i => (f i).2.1,fun i => (f i).2.2,
    ?_,?_,⟨t,htB.trans hB,?_⟩,?_,fun i => (hp i).1,fun i => (hp i).2.1,
    fun i => (hp i).2.2,hstep⟩
  all_goals simp only [h0,v₀]
  exact hA.trans hB

end MAKH.Frozen
