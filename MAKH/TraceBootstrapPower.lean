module

public import MAKH.TraceForward
public import MAKH.FrozenChainRegular

@[expose] public section

noncomputable section
open Matrix Metric Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff NNReal
namespace MAKH.TraceBootstrap
open MAKH.Frozen

variable {V d ι : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype ι] [DecidableEq ι]
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 2400000

/-- A geometric forcing error in the quadratic iteration gives geometric
decay with a possibly smaller, strictly positive exponent. -/
theorem errors_power {τ a c L : ℝ} (ht : 0 < τ) (ht' : τ < 1/4)
    (hc : 0 ≤ c) (hL : 0 ≤ L) :
    ∃ α B : ℝ, 0 < α ∧ α < 1 ∧ 0 < B ∧
      ∀ i : ℕ, errors a c (fun i ↦ L*τ^i) i ≤ B * (τ^α)^i := by
  have hf : Continuous (fun t : ℝ ↦ τ^t) := by fun_prop
  have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), 3/4 ≤ τ^t :=
    ((hf.tendsto 0).eventually (le_mem_nhds (by norm_num : 3/4 < τ^(0:ℝ)))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨α,hα,hρ⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) 1 from
    Ioo_mem_nhdsGT zero_lt_one).and hl).exists
  let B := max (|a|+1) (4*c*L)
  have hb : 0 < B := lt_max_of_lt_left (by positivity)
  refine ⟨α,B,hα.1,hα.2,hb,?_⟩
  intro i
  induction i with
  | zero =>
    rw [errors,pow_zero,mul_one]
    exact ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)).trans (le_max_left _ _)
  | succ i ih =>
    rw [errors,pow_succ]
    have h₁ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht.le (show τ ≤ τ^α by linarith only [ht',hρ]) i)
      (mul_nonneg hc hL)
    have hp : 0 < (τ^α)^i := by positivity
    have h₂ := mul_le_mul_of_nonneg_right (show 4*c*L ≤ B from le_max_right _ _) hp.le
    have h₃ := mul_le_mul_of_nonneg_left hρ (mul_pos hb hp).le
    linarith only [ih,h₁,h₂,h₃]

/-- Lipschitz frozen residuals imply C²,α on the open set of centres.
There is no Hölder, C³, or uniform continuity hypothesis on the Hessian. -/
theorem holder_from_residual (e : OrthonormalBasis d ℝ V)
    {κ η s K B L U : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hs : 0 < s) (hs₁ : s ≤ 1) (hL : 0 ≤ L)
    {S : Set V} (ho : IsOpen S)
    (u f : V → ℝ) (E : V → Matrix ι ι ℂ) (W : V → Matrix d ι ℂ)
    (hw : ∀ x ∈ S, (gram (W x)).map Complex.ofReal ∈ window d η)
    (hb : ∀ x ∈ S, (|f x| + Fintype.card ι * κ⁻¹ * ‖E x - 1‖) /
      (Fintype.card d * (κ * (η/2))) ≤ B)
    (hu : ∀ x ∈ S, ContinuousOn u (closedBall x s))
    (hdu : ∀ x ∈ S, ∀ z ∈ ball x s, ContDiffAt ℝ 2 u z)
    (hu₀ : ∀ x ∈ S, ∀ z ∈ ball x s, |u z| ≤ U)
    (hg : ∀ x ∈ S, ∀ z ∈ ball x s, ‖fderiv ℝ u z‖ ≤ K)
    (hr : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r ≤ s → ∀ z ∈ ball x r,
      |op κ (E x) (W x) (hessian e u z) - f x| ≤ L*r) :
    ∃ α D : ℝ≥0, 0 < α ∧ α < 1 ∧ HolderOnWith D α (Jet.d2 u) S := by
  have hκ' : κ ≤ κ⁻¹ := hκ₁.trans ((one_le_inv₀ hκ).mpr hκ₁)
  have hη' : η ≤ η⁻¹ := hη₁.trans ((one_le_inv₀ hη).mpr hη₁)
  obtain ⟨hd,D,ν,hD,hν,hek⟩ := MAKH.ViscIsometry.frozen_pde e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2))
    (by positivity) (mul_le_mul hκ' (div_le_div_of_nonneg_right hη' zero_le_two)
      (by positivity) (by positivity))
  obtain ⟨τ,ht,ht',hsmall⟩ := choose_ratio D hν
  let Z := (2 * Fintype.card d * (κ * (η/2)))⁻¹/τ^2
  obtain ⟨α,H,hα,hα',hH,herror⟩ := errors_power (a:=(2*K+B/2)/s) ht ht'
    (show 0 ≤ Z by unfold Z; positivity) (mul_nonneg hL hs.le)
  let A := max U (H*s^2)
  have hA : 0 < A := lt_max_of_lt_right (by positivity)
  obtain ⟨P,hP,hjet⟩ := all_jets (V:=V) ht ht' hα
  have hh := hjet S u s A ho hs hA (fun x hx z hz ↦
    (hu₀ x hx z hz).trans (le_max_left _ _))
  have hpoly (x) (hx : x ∈ S) (i : ℕ) :
      ∃ (c : ℝ) (M : V →L[ℝ] ℝ) (N : V →L[ℝ] V →L[ℝ] ℝ),
        (∀ v w, N v w = N w v) ∧ ∀ z ∈ ball x (s*τ^i),
        |u z - Jet.poly x c M N z| ≤ A * (τ^α)^i * (τ^i)^2 := by
    have hres (j : ℕ) (z) (hz : z ∈ ball x (s*τ^j)) :
        |op κ (E x) (W x) (hessian e u z) - f x| ≤ L*s*τ^j := by
      rw [mul_assoc]
      exact hr x hx _ (by positivity)
        (mul_le_of_le_one_right hs.le (pow_le_one₀ ht.le (by linarith))) _ hz
    obtain ⟨c,M,N,_,_,_,_,hsy,_,hest,_⟩ := polynomial_chain_at e hd hek (E x)
      hκ hκ₁ hη (hw x hx) u x (f x) hs hs₁ ht ht' hν hsmall (hb x hx) (hu x hx)
      (hdu x hx) (hg x hx) (fun j ↦ L*s*τ^j) hres
    refine ⟨c i,M i,N i,hsy i,fun z hz ↦ (hest i z hz).trans ?_⟩
    refine (mul_le_mul_of_nonneg_right (herror i) (sq_nonneg _)).trans ?_
    calc H * (τ^α)^i * (s*τ^i)^2 = H*s^2 * (τ^α)^i * (τ^i)^2 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
           (by positivity)) (by positivity)
  refine ⟨⟨α,hα.le⟩,⟨P*A/s^(2+α),by positivity⟩,hα,hα',?_⟩
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  exact (dist_eq_norm (Jet.d2 u x) (Jet.d2 u y)).trans_le ((hh hpoly).2 x hx y hy)

end MAKH.TraceBootstrap
