module

public import MAKH.FrozenChain

@[expose] public section

open Matrix Metric Set Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace MAKH.Frozen

variable {d ι V : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [Fintype d] [DecidableEq d] in
/-- Translation commutes with the coordinate Hessian, including at points
where the Fréchet derivative uses its totalized value. -/
theorem translated_hessian (e : d → V) (u : V → ℝ) (p y : V) :
    hessian e (fun z => u (p + z)) y = hessian e u (p+y) := by
  have he : fderiv ℝ (fun z => u (p + z)) = fun z => fderiv ℝ u (p+z) :=
    funext fun _ => fderiv_comp_add_left p
  unfold hessian
  rw [he, fderiv_comp_add_left]

variable [Nonempty d] [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι]

/-- The construction in the original chart at any centre, with coefficients
in the common coordinate vector space. -/
theorem polynomial_chain_at (e : OrthonormalBasis d ℝ V)
    {κ η D ν : ℝ}
    (hd : DirichletOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)))
    (hek : EKOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)) D ν)
    (E : Matrix ι ι ℂ) {W : Matrix d ι ℂ}
    (hκ : 0 < κ) (h₁ : κ ≤ 1) (hη : 0 < η)
    (hw : (gram W).map Complex.ofReal ∈ window d η)
    (u : V → ℝ) (p : V) (f₀ : ℝ) {s τ K B : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (ht : 0 < τ) (ht' : τ < 1/4) (hν : 0 < ν) (hsmall : D * τ^ν ≤ 1/2)
    (hB : (|f₀| + Fintype.card ι * κ⁻¹ * ‖E - 1‖) /
      (Fintype.card d * (κ * (η/2))) ≤ B)
    (hu : ContinuousOn u (closedBall p s))
    (hdu : ∀ z ∈ ball p s, ContDiffAt ℝ 2 u z)
    (hg : ∀ z ∈ ball p s, ‖fderiv ℝ u z‖ ≤ K)
    (μ : ℕ → ℝ)
    (hr : ∀ i, ∀ z ∈ ball p (s*τ^i), |op κ E W (hessian e u z) - f₀| ≤ μ i) :
    let C := (2 * Fintype.card d * (κ * (η/2)))⁻¹
    let a := errors ((2*K+B/2)/s) (C/τ^2) μ
    ∃ (c : ℕ → ℝ) (L : ℕ → V →L[ℝ] ℝ) (A : ℕ → V →L[ℝ] V →L[ℝ] ℝ),
      c 0 = u p ∧ L 0 = fderiv ℝ u p ∧
      (∃ t : ℝ, |t| ≤ B ∧ A 0 = t • innerSL ℝ) ∧ ‖A 0‖ ≤ B ∧
      (∀ i v w, A i v w = A i w v) ∧
      (∀ i x, op κ E W (hessian e (Jet.poly p (c i) (L i) (A i)) x) = f₀) ∧
      (∀ i, ∀ z ∈ ball p (s*τ^i),
        |u z - Jet.poly p (c i) (L i) (A i) z| ≤ a i * (s*τ^i)^2) ∧
      (∀ i, ‖A (i+1) - A i‖ ≤ D * a i) := by
  intro C a
  let f := fun x => u (p+x)
  have hball {t : ℝ} {y : V} (hy : y ∈ ball (0:V) t) : p+y ∈ ball p t := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    simpa using hy
  have hmap : MapsTo (fun x => p+x) (closedBall (0:V) s) (closedBall p s) := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    simpa using hx
  have hf : ContinuousOn f (closedBall 0 s) :=
    hu.comp (continuous_const.add continuous_id).continuousOn hmap
  have hf' (z) (hz : z ∈ ball (0:V) s) : ContDiffAt ℝ 2 f z :=
    (hdu _ (hball hz)).comp z (contDiffAt_const.add contDiffAt_id)
  have hfg (z) (hz : z ∈ ball (0:V) s) : ‖fderiv ℝ f z‖ ≤ K := by
    unfold f
    rw [fderiv_comp_add_left]
    exact hg _ (hball hz)
  have hfr (i) (z) (hz : z ∈ ball (0:V) (s*τ^i)) :
      |op κ E W (hessian e f z) - f₀| ≤ μ i := by
    unfold f
    rw [translated_hessian]
    exact hr i _ (hball hz)
  obtain ⟨c,L,A,hc,hL,hA,hb,hsym,hF,herr,hstep⟩ := polynomial_chain e hd hek E
    hκ h₁ hη hw f f₀ hs hs₁ ht ht' hν hsmall hB hf hf' hfg μ hfr
  refine ⟨c,L,A,?_,?_,hA,hb,hsym,?_,?_,hstep⟩
  · simpa only [f,add_zero] using hc
  · simpa only [f,fderiv_comp_add_left,add_zero] using hL
  · intro i x
    have he := hF i x
    unfold hessian at he ⊢
    rw [Jet.poly_hessian _ _ _ _ (hsym i)] at he ⊢
    exact he
  · intro i z hz
    have hy : z-p ∈ ball (0:V) (s*τ^i) := by
      rw [mem_ball,dist_zero_right,← dist_eq_norm]
      exact mem_ball.mp hz
    simpa only [f,add_sub_cancel,Jet.poly,sub_zero] using herr i _ hy

/-- MA L1882–1903. The conclusion includes actual polynomials at every scale,
the norm bound on D²u at the centre and the explicit summable tail. The only
sequence required in the assumptions is a bound on the PDE residual. -/
theorem hessian_chain_bound (e : OrthonormalBasis d ℝ V)
    {κ η D ν : ℝ}
    (hd : DirichletOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)))
    (hek : EKOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)) D ν)
    (E : Matrix ι ι ℂ) {W : Matrix d ι ℂ}
    (hκ : 0 < κ) (h₁ : κ ≤ 1) (hη : 0 < η)
    (hw : (gram W).map Complex.ofReal ∈ window d η)
    (u : V → ℝ) (p : V) (f₀ : ℝ) {s τ K B : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (ht : 0 < τ) (ht' : τ < 1/4) (hν : 0 < ν) (hsmall : D * τ^ν ≤ 1/2)
    (hB : (|f₀| + Fintype.card ι * κ⁻¹ * ‖E - 1‖) /
      (Fintype.card d * (κ * (η/2))) ≤ B)
    (hu : ContinuousOn u (closedBall p s))
    (hdu : ∀ z ∈ ball p s, ContDiffAt ℝ 2 u z)
    (hg : ∀ z ∈ ball p s, ‖fderiv ℝ u z‖ ≤ K)
    (μ : ℕ → ℝ)
    (hr : ∀ i, ∀ z ∈ ball p (s*τ^i), |op κ E W (hessian e u z) - f₀| ≤ μ i) (hD : 0 ≤ D) (hμ : Summable μ) :
    let C := (2 * Fintype.card d * (κ * (η/2)))⁻¹
    let a := errors ((2*K+B/2)/s) (C/τ^2) μ
    ∃ (c : ℕ → ℝ) (L : ℕ → V →L[ℝ] ℝ) (A : ℕ → V →L[ℝ] V →L[ℝ] ℝ),
      c 0 = u p ∧ L 0 = fderiv ℝ u p ∧
      (∃ t : ℝ, |t| ≤ B ∧ A 0 = t • innerSL ℝ) ∧ ‖A 0‖ ≤ B ∧
      (∀ i v w, A i v w = A i w v) ∧
      (∀ i x, op κ E W (hessian e (Jet.poly p (c i) (L i) (A i)) x) = f₀) ∧
      (∀ i, ∀ z ∈ ball p (s*τ^i),
        |u z - Jet.poly p (c i) (L i) (A i) z| ≤ a i * (s*τ^i)^2) ∧
      (∀ i, ‖A (i+1) - A i‖ ≤ D * a i) ∧
      Summable a ∧ Tendsto A atTop (𝓝 (Jet.d2 u p)) ∧
      (∀ i, ‖Jet.d2 u p - A i‖ ≤ D * ∑' j, a (i+j)) ∧
      ‖Jet.d2 u p‖ ≤ B + D * (2 * ((2*K+B/2)/s) + 2*(C/τ^2)*∑' i, μ i) := by
  intro C a
  have ht1 : τ < 1 := by linarith only [ht']
  have hC : 0 < C := by unfold C; positivity
  have hK := (norm_nonneg _).trans (hg p (mem_ball_self hs))
  have hB₀ : 0 ≤ B := le_trans (by positivity) hB
  have hpos (i) : 0 ≤ μ i := (abs_nonneg _).trans (hr i p (mem_ball_self (by positivity)))
  have ha : 0 ≤ (2*K+B/2)/s := by positivity
  have hcτ : 0 ≤ C/τ^2 := by positivity
  obtain ⟨hsum,hb⟩ := errors_sum ha hcτ hpos hμ
  obtain ⟨c,L,A,hc,hL,hA,hbA,hsym,hF,herr,hstep⟩ := polynomial_chain_at e hd hek E
    hκ h₁ hη hw u p f₀ hs hs₁ ht ht' hν hsmall hB hu hdu hg μ hr
  obtain ⟨hlim,htail⟩ := Jet.jet_tail hs ht ht1 (errors_nonneg ha hcτ hpos)
    hsum hdu hsym herr hstep
  refine ⟨c,L,A,hc,hL,hA,hbA,hsym,hF,herr,hstep,hsum,hlim,htail,?_⟩
  have h₀ := htail 0
  simp only [zero_add] at h₀
  exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le (Jet.d2 u p) (A 0)).trans h₀)).trans
    (add_le_add hbA (mul_le_mul_of_nonneg_left hb hD))

end MAKH.Frozen
