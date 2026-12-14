module

public import MAKH.ViscInteriorSmooth
public import MAKH.JetTaylor
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

@[expose] public section
noncomputable section
open Metric MeasureTheory Filter Topology Set
open scoped Convolution ContDiff
namespace MAKH.Regularize
open MAKH.Frozen MAKH.Perron

section Central
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Limit of the centered second difference for a C² function. -/
theorem lift_central_limit {f : V → ℝ} (hf : ContDiff ℝ 2 f) (y v : V) (hv : ‖v‖ = 1) :
    Tendsto (fun t : ℝ => (t^2)⁻¹ * (f (y+t • v)+f (y-t • v)-2*f y))
      (𝓝[>] 0) (𝓝 (Jet.d2 f y v v)) := by
  have hc : ContinuousAt (Jet.d2 f) y :=
    (((hf.contDiffAt (x:=y)).fderiv_right (m:=1) le_rfl).fderiv_right (m:=0) le_rfl).continuousAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := (Metric.continuousAt_iff (f:=Jet.d2 f) (a:=y)).mp hc (ε/16) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with t ht
  have ht' := ht.1
  have h₂ := Jet.taylor_error (u:=f) (x:=y) (s:=2*t) (ε:=ε/16) (by positivity) (by positivity)
    (fun _ _ => hf.contDiffAt) (fun z hz => by
      have he := (h (by linarith [mem_ball.mp hz,ht.2] : dist z y < δ)).le
      exact (dist_eq_norm (Jet.d2 f z) (Jet.d2 f y)).symm.le.trans he)
  have htv : ‖t • v‖ < 2*t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht',hv,mul_one]
    linarith
  have h₁ := abs_le.mp (h₂ (y+t • v) (by simpa [mem_ball,dist_eq_norm] using htv))
  have h₃ := abs_le.mp (h₂ (y-t • v) (by simpa [mem_ball,dist_eq_norm] using htv))
  have h₄ := Jet.poly_centered y (f y) (fderiv ℝ f y) (Jet.d2 f y) y v t
  rw [show Jet.poly y (f y) (fderiv ℝ f y) (Jet.d2 f y) y = f y by simp [Jet.poly]] at h₄
  rw [Real.dist_eq,abs_lt,← div_eq_inv_mul]
  have hp : 0 < t^2 := by positivity
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hp]
    linarith only [h₁.1,h₃.1,h₄,mul_pos hε hp]
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hp]
    linarith only [h₁.2,h₃.2,h₄,mul_pos hε hp]

end Central

section Convolution
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [μ.IsAddHaarMeasure]

/-- A translated upper bound on symmetric differences survives averaging
with a nonnegative normalized kernel. Both translates use the same center. -/
theorem lift_kernel {k f q : V → ℝ} (hk : Continuous k)
    (hs : HasCompactSupport k) (hn : ∀ z, 0 ≤ k z) (hi : ∫ z, k z ∂μ = 1)
    (hf : Continuous f) (hq : ContDiff ℝ 2 q)
    (he : ∀ y, q y = ∫ z, k z * f (y-z) ∂μ)
    {m r : ℝ} (hr : 0 < r) {y v : V} (hv : ‖v‖ = 1)
    (hd : ∀ z, k z ≠ 0 → ∀ t ∈ Ioo (0:ℝ) r,
      (t^2)⁻¹ * (f (y-z+t • v)+f (y-z-t • v)-2*f (y-z)) ≤ m) :
    Jet.d2 q y v v ≤ m := by
  have hki := hk.integrable_of_hasCompactSupport (μ:=μ) hs
  have hint (p : V) : Integrable (fun z => k z * f (p-z)) μ :=
    (hk.mul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hs.mul_right (f':=fun z => f (p-z)))
  apply le_of_tendsto (lift_central_limit hq y v hv)
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  rw [← div_eq_inv_mul,div_le_iff₀ (sq_pos_of_pos ht.1)]
  have hm : (∫ z, k z * f (y+t • v-z) + k z * f (y-t • v-z) -
        2*(k z*f (y-z)) ∂μ) ≤ ∫ z, k z*(m*t^2) ∂μ := by
    refine integral_mono (((hint _).add (hint _)).sub ((hint _).const_mul _))
      (hki.mul_const _) ?_
    intro z
    by_cases hz : k z = 0
    · simp [hz]
    have hh := hd z hz t ht
    rw [← div_eq_inv_mul,div_le_iff₀ (sq_pos_of_pos ht.1),
      show y-z+t • v = y+t • v-z by abel,show y-z-t • v = y-t • v-z by abel] at hh
    linarith only [mul_le_mul_of_nonneg_left hh (hn z)]
  erw [integral_sub ((hint (y+t • v)).add (hint (y-t • v))) ((hint y).const_mul 2),
    integral_add (hint _) (hint _),integral_const_mul,integral_mul_const,hi,one_mul] at hm
  rwa [he,he,he]

end Convolution

section Approximation
variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
  {G : Matrix d d ℝ → ℝ} {u : V → ℝ} {l L : ℝ}

/-- A single sequence works for all centers, directions, radii and
bounds. Only the starting index for the second-derivative estimate
depends on the radius. -/
theorem lift_smooth (e : OrthonormalBasis d ℝ V) (hl : 0 < l) (hL : l ≤ L)
    (hG : UnitOperator l L G) (hc : ContinuousOn u (ball 0 1)) (hs : IsSubsolution e G u) :
    ∃ U : ℕ → V → ℝ, (∀ n, ContDiff ℝ ∞ (U n)) ∧
      (∀ x ∈ ball (0:V) (1/8), Tendsto (fun n => U n x) atTop (𝓝 (u x))) ∧
      (∀ n, ∀ x ∈ ball (0:V) (1/8), 0 ≤ G (hessian e (U n) x)) ∧
      ∀ r : ℝ, 0 < r → r ≤ 1/8 → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ ball (0:V) (1/8),
        ∀ v : V, ‖v‖ = 1 → ∀ m : ℝ,
          (∀ y ∈ ball x r, ∀ t ∈ Ioo (0:ℝ) r,
            (t^2)⁻¹ * (u (y+t • v)+u (y-t • v)-2*u y) ≤ m) →
          ∀ y ∈ ball x (r/2), Jet.d2 (U n) y v v ≤ m := by
  classical
  let : Nontrivial V := ⟨_,_,e.orthonormal.ne_zero (Classical.arbitrary d)⟩
  borelize V
  let μ : Measure V := Measure.addHaar
  let B := closedBall (0:V) (1/2)
  have hB : B ⊆ ball (0:V) 1 := closedBall_subset_ball (by norm_num)
  let g : C(↥B,ℝ) := ⟨_,continuousOn_iff_continuous_domRestrict.mp (hc.mono hB)⟩
  obtain ⟨f,hf⟩ := g.exists_restrict_eq isClosed_closedBall
  have hfu (x : V) (hx : x ∈ B) : f x = u x := DFunLike.congr_fun hf (⟨x,hx⟩ : ↥B)
  let δ (n : ℕ) := min (1/8:ℝ) (1/(n+1:ℝ))
  have δpos (n : ℕ) : 0 < δ n := by unfold δ; positivity
  let φ (n : ℕ) : ContDiffBump (0:V) := ⟨δ n/2,δ n,half_pos (δpos n),half_lt_self (δpos n)⟩
  let U (n : ℕ) := (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (f : V → ℝ)
  have hU (n : ℕ) : ContDiff ℝ ∞ (U n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed
      f.continuous.locallyIntegrable
  have hδ : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n => (δpos n).le) (fun _ => min_le_right _ _)
  have hz (n : ℕ) {z : V} (h : (φ n).normed μ z ≠ 0) : ‖z‖ < δ n := by
    have h' : z ∈ Function.support ((φ n).normed μ) := h
    rw [ContDiffBump.support_normed_eq,mem_ball_zero_iff] at h'
    exact h'
  refine ⟨U,hU,?_,?_,?_⟩
  · intro x hx
    have hb : x ∈ B :=
      closedBall_subset_closedBall (by norm_num : (1:ℝ)/8 ≤ 1/2) (ball_subset_closedBall hx)
    rw [← hfu _ hb]
    exact ContDiffBump.convolution_tendsto_right_of_continuous (μ:=μ) (φ:=φ) hδ f.continuous x
  · intro n x hx
    apply ViscInterior.convolution_is_classical_subsolution e hl hL hG hs
      (φ n).continuous_normed (φ n).hasCompactSupport_normed
      (φ n).nonneg_normed (φ n).integral_normed f.continuous
      ((hU n).of_le (by simp)) (fun _ => rfl)
    filter_upwards [isOpen_ball.mem_nhds hx] with p hp z hne
    have hb : p-z ∈ B := mem_closedBall_zero_iff.mpr
      ((norm_sub_le _ _).trans (by
        have hz' : ‖z‖ < 1/8 := (hz n hne).trans_le (min_le_left _ _)
        linarith only [mem_ball_zero_iff.mp hp,hz']))
    exact ⟨hB hb,hfu _ hb⟩
  intro r hr hr'
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hδ.eventually (gt_mem_nhds (half_pos hr)))
  refine ⟨N,?_⟩
  intro n hn x hx v hv m hdiff y hy
  apply lift_kernel (φ n).continuous_normed (φ n).hasCompactSupport_normed
    (φ n).nonneg_normed (φ n).integral_normed f.continuous
    ((hU n).of_le (by simp)) (fun _ => rfl) hr hv
  intro z hne t ht
  have hball : y-z ∈ ball x r := by
    have ht' := dist_triangle (y-z) y x
    rw [dist_eq_norm (y-z) y,sub_right_comm,sub_self,zero_sub,norm_neg] at ht'
    exact mem_ball.mpr (by linarith only [ht',mem_ball.mp hy,(hz n hne).trans (hN n hn)])
  have hsmall : ‖y-z‖ < 1/4 := by
    have h := dist_triangle (y-z) x 0
    rw [dist_zero_right,dist_zero_right] at h
    linarith only [h,mem_ball.mp hball,mem_ball_zero_iff.mp hx,hr']
  have hs' : ‖t • v‖ ≤ 1/8 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,hv,mul_one]
    exact ht.2.le.trans hr'
  have h₁ : y-z+t • v ∈ B := mem_closedBall_zero_iff.mpr
    ((norm_add_le _ _).trans (by linarith only [hsmall,hs']))
  have h₂ : y-z-t • v ∈ B := mem_closedBall_zero_iff.mpr
    ((norm_sub_le _ _).trans (by linarith only [hsmall,hs']))
  have h₃ : y-z ∈ B := mem_closedBall_zero_iff.mpr (by linarith only [hsmall])
  rw [hfu _ h₁,hfu _ h₂,hfu _ h₃]
  exact hdiff _ hball t ht

end Approximation

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] {l L : ℝ}
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

/-- Transfer the second-difference caps to the same smooth subsolution
sequence at every point of the interior ball. -/
theorem lift (hl : 0 < l) (hL : l ≤ L) {G : Matrix d d ℝ → ℝ} {u : E → ℝ}
    (hG : UnitOperator l L G) (hc : ContinuousOn u (ball 0 1)) (hs : Perron.IsSubsolution e G u) :
    ∃ U : ℕ → E → ℝ, (∀ n, ContDiff ℝ 2 (U n)) ∧
      (∀ x ∈ ball (0:E) (1/8), Tendsto (fun n => U n x) atTop (𝓝 (u x))) ∧
      (∀ n, ∀ x ∈ ball (0:E) (1/8), 0 ≤ G (hessian e (U n) x)) ∧
      ∀ x ∈ ball (0:E) (1/8), ∀ (v : E), ‖v‖ = 1 → ∀ (r m : ℝ), 0 < r → r ≤ 1/8 →
        (∀ y ∈ ball x r, ∀ t ∈ Ioo (0:ℝ) r, (t^2)⁻¹ * (u (y+t • v)+u (y-t • v)-2*u y) ≤ m) →
        ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ ball x (r/2), Jet.d2 (U n) y v v ≤ m := by
  obtain ⟨U,hU,ht,hu,h⟩ := lift_smooth e hl hL hG hc hs
  refine ⟨U,fun n => (hU n).of_le (by simp),ht,hu,?_⟩
  intro x hx v hv r m hr hr' hcap
  obtain ⟨N,hN⟩ := h r hr hr'
  exact ⟨N,fun n hn => hN n hn x hx v hv m hcap⟩

end MAKH.Regularize









