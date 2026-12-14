module

public import MAKH.Dyadic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The real Hessian and the complex trace of the local example in MA §5

The center calculation only uses constancy of the cutoff on [0, 1/2].
The neighborhood on which all cutoffs are simultaneously constant may
shrink as the truncation index grows. The two real coordinates are the
first complex coordinate of the flat chart.
-/

noncomputable section

open Set Filter MeasureTheory Topology
open scoped Real

namespace MAKH.Flat

/-- The finite local potential in real coordinates. -/
def potential (ω η : ℝ → ℝ) (R : ℝ) (N : ℕ) (x y : ℝ) : ℝ :=
  (x ^ 2 - y ^ 2) * ∑ i ∈ Finset.range (N + 1),
    ω (R * (1 / 2) ^ i) * η (√(x ^ 2 + y ^ 2) / (R * (1 / 2) ^ i))

/-- Euclidean Laplacian, whose quarter is the z,z̄ component in the flat chart. -/
def laplacian (U : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (deriv (fun t => U t y)) x + deriv (deriv (U x)) y

variable {ω η : ℝ → ℝ} {R r₀ : ℝ}

private theorem square_deriv (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
  simpa using (hasDerivAt_id' x).fun_pow 2

/-- The directional formula holds after an arbitrary constant normalization.
No differentiability of η away from the center is needed. -/
theorem center_direction (ω : ℝ → ℝ) (hR : 0 < R)
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1) (N : ℕ) (a b δ c : ℝ) :
    deriv (deriv (fun t => δ * potential ω η R N (a * t) (b * t) - c)) 0 =
      δ * (a ^ 2 - b ^ 2) * (2 * ∑ i ∈ Finset.range (N + 1), ω (R * (1 / 2) ^ i)) := by
  let M := ∑ i ∈ Finset.range (N + 1), ω (R * (1 / 2) ^ i)
  let K := δ * (a ^ 2 - b ^ 2) * M
  have hc : ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∈ Finset.range (N + 1),
      η (√((a * t) ^ 2 + (b * t) ^ 2) / (R * (1 / 2) ^ i)) = 1 := by
    rw [eventually_all_finset]
    intro i _
    have hi : ContinuousAt
        (fun t : ℝ => √((a * t) ^ 2 + (b * t) ^ 2) / (R * (1 / 2) ^ i)) 0 := by
      fun_prop
    filter_upwards [hi.eventually_lt (continuousAt_const (y := (1 / 2 : ℝ)))
      (by simp)] with t ht
    exact hη _ ⟨by positivity, ht.le⟩
  have he : (fun t => δ * potential ω η R N (a * t) (b * t) - c) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => K * t ^ 2 - c) := by
    filter_upwards [hc] with t ht
    have hsum : (∑ i ∈ Finset.range (N + 1), ω (R * (1 / 2) ^ i) *
        η (√((a * t) ^ 2 + (b * t) ^ 2) / (R * (1 / 2) ^ i))) = M :=
      Finset.sum_congr rfl (fun i hi => by rw [ht i hi, mul_one])
    unfold potential
    rw [hsum]
    dsimp only [K]
    ring
  have hfirst : deriv (fun t : ℝ => K * t ^ 2 - c) = fun t => K * (2 * t) :=
    funext fun t => (((square_deriv t).const_mul K).sub_const c).deriv
  rw [he.deriv.deriv_eq, hfirst,
    (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_mul K).deriv]
  dsimp only [K, M]
  ring

/-- The two actual coordinate second derivatives have opposite signs. -/
theorem center_partials (ω : ℝ → ℝ) (hR : 0 < R)
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1) (N : ℕ) :
    deriv (deriv (fun t => potential ω η R N t 0)) 0 =
        2 * ∑ i ∈ Finset.range (N + 1), ω (R * (1 / 2) ^ i) ∧
    deriv (deriv (potential ω η R N 0)) 0 =
        -(2 * ∑ i ∈ Finset.range (N + 1), ω (R * (1 / 2) ^ i)) := by
  constructor
  · simpa using center_direction ω hR hη N 1 0 1 0
  · simpa using center_direction ω hR hη N 0 1 1 0

theorem center_laplacian (ω : ℝ → ℝ) (hR : 0 < R)
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1) (N : ℕ) :
    laplacian (potential ω η R N) 0 0 = 0 := by
  obtain ⟨hx, hy⟩ := center_partials ω hR hη N
  rw [laplacian, hx, hy, add_neg_cancel]

/-- Divergence at the center is a statement about actual second derivatives. -/
theorem center_xx_tendsto (hR : 0 < R) (hle : R ≤ r₀)
    (hm : MonotoneOn ω (Ioc 0 r₀)) (hnn : ∀ t ∈ Ioc 0 r₀, 0 ≤ ω t)
    (hd : ¬ IntegrableOn (fun t => ω t / t) (Ioc 0 r₀))
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1) :
    Tendsto (fun N : ℕ => deriv (deriv (fun t => potential ω η R N t 0)) 0)
      atTop atTop := by
  refine (tendsto_twice_dyadic_sum_of_not_dini hR hle hm hnn hd).congr' ?_
  exact Eventually.of_forall fun N => (center_partials ω hR hη N).1.symm

/-- The same divergence survives fixed positive rescaling and subtraction
of any sequence of constants, in particular the supremum normalization. -/
theorem normalized_center_xx_tendsto (hR : 0 < R) (hle : R ≤ r₀)
    (hm : MonotoneOn ω (Ioc 0 r₀)) (hnn : ∀ t ∈ Ioc 0 r₀, 0 ≤ ω t)
    (hd : ¬ IntegrableOn (fun t => ω t / t) (Ioc 0 r₀))
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1) {δ : ℝ} (hδ : 0 < δ) (c : ℕ → ℝ) :
    Tendsto (fun N : ℕ => deriv (deriv (fun t => δ * potential ω η R N t 0 - c N)) 0)
      atTop atTop := by
  refine ((tendsto_twice_dyadic_sum_of_not_dini hR hle hm hnn hd).const_mul_atTop hδ).congr'
    (Eventually.of_forall fun N => ?_)
  simpa using (center_direction ω hR hη N 1 0 δ (c N)).symm

/-- Harmonic quadratic multiplied by a radial function. -/
def profile (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (x ^ 2 - y ^ 2) * f (√(x ^ 2 + y ^ 2))

private theorem radius_deriv {x y : ℝ} (h : 0 < x ^ 2 + y ^ 2) :
    HasDerivAt (fun t : ℝ => √(t ^ 2 + y ^ 2)) (x / √(x ^ 2 + y ^ 2)) x := by
  convert ((square_deriv x).add_const (y ^ 2)).sqrt h.ne' using 1
  rw [mul_div_mul_left _ _ two_ne_zero]

private theorem profile_deriv {x y : ℝ} (h : 0 < x ^ 2 + y ^ 2) (hf : ContDiff ℝ 2 η) :
    HasDerivAt (fun t => profile η t y)
      (2 * x * η (√(x ^ 2 + y ^ 2)) +
        (x ^ 2 - y ^ 2) * (deriv η (√(x ^ 2 + y ^ 2)) * (x / √(x ^ 2 + y ^ 2)))) x :=
  ((square_deriv x).sub_const (y ^ 2)).fun_mul
    (((hf.differentiable (by norm_num)) _).hasDerivAt.comp x (radius_deriv h))

private theorem profile_xx {x y : ℝ} (h : 0 < x ^ 2 + y ^ 2) (hf : ContDiff ℝ 2 η) :
    let s := √(x ^ 2 + y ^ 2)
    deriv (deriv (fun t => profile η t y)) x =
      2 * η s + 4 * x * (deriv η s * (x / s)) +
        (x ^ 2 - y ^ 2) * (deriv (deriv η) s * (x / s) ^ 2 +
          deriv η s * ((s - x * (x / s)) / s ^ 2)) := by
  let ρ := fun t => √(t ^ 2 + y ^ 2)
  have hs : ρ x ≠ 0 := (Real.sqrt_pos_of_pos h).ne'
  have hρ : HasDerivAt ρ (x / ρ x) x := radius_deriv h
  have he : deriv (fun t => profile η t y) =ᶠ[𝓝 x] fun t =>
      2 * t * η (ρ t) + (t ^ 2 - y ^ 2) * (deriv η (ρ t) * (t / ρ t)) := by
    have hc : ContinuousAt (fun t : ℝ => t ^ 2 + y ^ 2) x := by fun_prop
    filter_upwards [continuousAt_const.eventually_lt hc h] with t ht
    exact (profile_deriv ht hf).deriv
  have hm := ((hf.differentiable (by norm_num)) _).hasDerivAt.comp x hρ
  have hn := (hf.differentiable_deriv_two _).hasDerivAt.comp x hρ
  have hd := (((hasDerivAt_id' x).const_mul 2).fun_mul hm).fun_add
    (((square_deriv x).sub_const (y ^ 2)).fun_mul
      (hn.fun_mul ((hasDerivAt_id' x).fun_div hρ hs)))
  rw [he.deriv_eq]
  refine hd.deriv.trans ?_
  dsimp only [ρ, Function.comp_apply]
  ring

/-- The coefficient 5 results from the two first-order product terms and
the planar radial Laplacian. Both coordinate second derivatives are computed. -/
theorem laplacian_profile {x y : ℝ} (h : 0 < x ^ 2 + y ^ 2) (hf : ContDiff ℝ 2 η) :
    laplacian (profile η) x y =
      (x ^ 2 - y ^ 2) * (deriv (deriv η) (√(x ^ 2 + y ^ 2)) +
        5 * deriv η (√(x ^ 2 + y ^ 2)) / √(x ^ 2 + y ^ 2)) := by
  have hswap : profile η x = -(fun t => profile η t x) := by
    ext t
    simp only [profile, Pi.neg_apply]
    rw [add_comm (t ^ 2)]
    ring
  have h' : 0 < y ^ 2 + x ^ 2 := by rwa [add_comm]
  rw [laplacian, hswap, deriv.neg', deriv.fun_neg, profile_xx h hf, profile_xx h' hf,
    add_comm (y ^ 2)]
  set s := √(x ^ 2 + y ^ 2)
  have hs : 0 < s := Real.sqrt_pos_of_pos h
  have hsq : s ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt h.le
  field_simp
  linear_combination
    (x ^ 2 - y ^ 2) * (deriv η s - s * deriv (deriv η) s) * hsq

/-- The function β defined by the actual coordinate Laplacian. -/
def beta (η : ℝ → ℝ) (x y : ℝ) : ℝ := laplacian (profile η) x y / 4

private theorem beta_zero (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1) :
    beta η 0 0 = 0 := by
  have h : profile η = potential (fun _ => 1) η 1 0 := by
    ext x y
    simp [profile, potential]
  rw [beta, h, center_laplacian _ one_pos hη, zero_div]

private theorem deriv_eq_zero {A : Set ℝ} {c : ℝ} (hA : UniqueDiffOn ℝ A)
    (hd : Differentiable ℝ η) (hc : EqOn η (fun _ => c) A) :
    EqOn (deriv η) (fun _ => 0) A := by
  intro x hx
  rw [← (hd x).hasDerivAt.hasDerivWithinAt.derivWithin (hA x hx),
    derivWithin_congr hc (hc hx), derivWithin_fun_const]
  rfl

private theorem beta_zero_of_flat {x y c : ℝ} {A : Set ℝ} (h : 0 < x ^ 2 + y ^ 2)
    (hf : ContDiff ℝ 2 η) (hA : UniqueDiffOn ℝ A) (hc : EqOn η (fun _ => c) A)
    (hs : √(x ^ 2 + y ^ 2) ∈ A) : beta η x y = 0 := by
  have h₁ := deriv_eq_zero hA (hf.differentiable (by norm_num)) hc
  have h₂ := deriv_eq_zero hA hf.differentiable_deriv_two h₁
  rw [beta, laplacian_profile h hf, h₂ hs, h₁ hs]
  simp

/-- Strict support bounds include vanishing on both boundary circles. -/
theorem beta_support (hf : ContDiff ℝ 2 η)
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1)
    (hzero : ∀ s ∈ Ici (1 : ℝ), η s = 0)
    {x y : ℝ} (hn : beta η x y ≠ 0) :
    √(x ^ 2 + y ^ 2) ∈ Ioo (1 / 2 : ℝ) 1 := by
  have h : 0 < x ^ 2 + y ^ 2 := by
    by_contra! hx
    have hx' : x = 0 := by nlinarith [sq_nonneg y]
    have hy' : y = 0 := by nlinarith [sq_nonneg x]
    rw [hx', hy'] at hn
    exact hn (beta_zero hη)
  constructor
  · by_contra! hs
    exact hn (beta_zero_of_flat h hf (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1/2))
      (c := 1) (fun {s} ht => hη s ht) ⟨Real.sqrt_nonneg _, hs⟩)
  · by_contra! hs
    exact hn (beta_zero_of_flat h hf (uniqueDiffOn_Ici 1) (c := 0)
      (fun {s} ht => hzero s ht) hs)

private theorem sqrt_scaled {x y r : ℝ} (hr : 0 < r) :
    √((x / r) ^ 2 + (y / r) ^ 2) = √(x ^ 2 + y ^ 2) / r := by
  rw [div_pow, div_pow, ← add_div, Real.sqrt_div (by positivity), Real.sqrt_sq hr.le]

/-- At any nonzero point, differentiation cancels the quadratic factor in
the dilation. At the origin this follows from exact harmonic cancellation. -/
theorem laplacian_potential (ω : ℝ → ℝ) (hR : 0 < R) (hf : ContDiff ℝ 2 η)
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1) (N : ℕ) (x y : ℝ) :
    laplacian (potential ω η R N) x y / 4 =
      ∑ i ∈ Finset.range (N + 1), ω (R * (1 / 2) ^ i) *
        beta η (x / (R * (1 / 2) ^ i)) (y / (R * (1 / 2) ^ i)) := by
  by_cases h : 0 < x ^ 2 + y ^ 2
  swap
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    subst x y
    simp [center_laplacian ω hR hη, beta_zero hη]
  let r : ℕ → ℝ := fun i => R * (1 / 2) ^ i
  have hr (i) : 0 < r i := by dsimp [r]; positivity
  let S := Finset.range (N + 1)
  let f := fun t => ∑ i ∈ S, ω (r i) * η (t / r i)
  let g := fun t => ∑ i ∈ S, ω (r i) * (deriv η (t / r i) * (1 / r i))
  have hc : ContDiff ℝ 2 f := by
    unfold f
    apply ContDiff.sum
    intro i _
    fun_prop
  have hg : deriv f = g := by
    ext t
    apply HasDerivAt.deriv
    unfold f g
    apply HasDerivAt.fun_sum
    intro i _
    exact (((hf.differentiable (by norm_num)) _).hasDerivAt.comp t
      ((hasDerivAt_id' t).div_const (r i))).const_mul _
  have hg' (t) : deriv g t =
      ∑ i ∈ S, ω (r i) * ((deriv (deriv η) (t / r i) * (1 / r i)) * (1 / r i)) := by
    apply HasDerivAt.deriv
    unfold g
    apply HasDerivAt.fun_sum
    intro i _
    exact (((hf.differentiable_deriv_two _).hasDerivAt.comp t
      ((hasDerivAt_id' t).div_const (r i))).mul_const _).const_mul _
  change laplacian (profile f) x y / 4 = ∑ i ∈ S, ω (r i) * beta η (x / r i) (y / r i)
  rw [laplacian_profile h hc, hg, hg']
  unfold g
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have hi := hr i
  have hi' : 0 < (x / r i) ^ 2 + (y / r i) ^ 2 := by
    rw [div_pow, div_pow, ← add_div]
    exact div_pos h (sq_pos_of_pos hi)
  rw [beta, laplacian_profile hi' hf, sqrt_scaled hi]
  have hs := Real.sqrt_pos_of_pos h
  field_simp

/-- The scaled support statement matches the annuli of the dyadic proof. -/
theorem scaled_beta_support (hR : 0 < R) (hf : ContDiff ℝ 2 η)
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1)
    (hzero : ∀ s ∈ Ici (1 : ℝ), η s = 0) (i : ℕ)
    {x y : ℝ} (hn : beta η (x / (R * (1 / 2) ^ i)) (y / (R * (1 / 2) ^ i)) ≠ 0) :
    √(x ^ 2 + y ^ 2) ∈ Ioc (R * (1 / 2) ^ (i + 1)) (R * (1 / 2) ^ i) := by
  have hi : 0 < R * (1 / 2) ^ i := by positivity
  have hs := beta_support hf hη hzero hn
  rw [sqrt_scaled hi] at hs
  rw [pow_succ, ← mul_assoc, mul_comm (R * (1 / 2) ^ i)]
  exact ⟨(lt_div_iff₀ hi).mp hs.1, ((div_lt_one hi).mp hs.2).le⟩

/-- β is C¹ on the whole plane when η is C³. Around the singularity
of the radial coordinate, β vanishes on a neighborhood. -/
theorem beta_contDiff (hf : ContDiff ℝ 3 η)
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1)
    (hzero : ∀ s ∈ Ici (1 : ℝ), η s = 0) :
    ContDiff ℝ 1 (fun z : ℝ × ℝ => beta η z.1 z.2) := by
  have hf₂ : ContDiff ℝ 2 η := hf.of_le (by norm_num)
  let q := fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2
  have hq : ContDiff ℝ 1 q := by unfold q; fun_prop
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : 0 < q z
  · let ρ := fun w => √(q w)
    have hρ : ContDiffAt ℝ 1 ρ z := hq.contDiffAt.sqrt h.ne'
    have hs : ρ z ≠ 0 := (Real.sqrt_pos_of_pos h).ne'
    have h₁ : ContDiff ℝ 2 (deriv η) := hf.deriv'
    have h₂ : ContDiff ℝ 1 (deriv (deriv η)) := h₁.deriv'
    have h₁' : ContDiffAt ℝ 1 (fun w => deriv η (ρ w)) z :=
      (h₁.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt.fun_comp z hρ
    have h₂' : ContDiffAt ℝ 1 (fun w => deriv (deriv η) (ρ w)) z :=
      h₂.contDiffAt.fun_comp z hρ
    have ho : ContDiffAt ℝ 1 (fun w : ℝ × ℝ => (w.1 ^ 2 - w.2 ^ 2) *
        (deriv (deriv η) (ρ w) + 5 * deriv η (ρ w) / ρ w) / 4) z := by
      fun_prop (disch := first | exact hs | norm_num)
    apply ho.congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt hq.continuous.continuousAt h] with w hw
    exact congrArg (· / 4) (laplacian_profile hw hf₂)
  · have he : √(q z) < 1 / 2 := by
      rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt h)]
      norm_num
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hq.continuous.continuousAt.sqrt.eventually_lt continuousAt_const he] with w hw
    by_contra hn
    exact (beta_support hf₂ hη hzero hn).1.not_gt hw

/-- The same constant controls the uniform and Lipschitz bounds of all
rescaled profiles. The product distance is the max of the coordinate
distances, hence at most the Euclidean distance. -/
theorem beta_bounds (hf : ContDiff ℝ 3 η)
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1)
    (hzero : ∀ s ∈ Ici (1 : ℝ), η s = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x y, |beta η x y| ≤ C) ∧
      ∀ r : ℝ, 0 < r → ∀ z w : ℝ × ℝ,
        |beta η (z.1 / r) (z.2 / r) - beta η (w.1 / r) (w.2 / r)| ≤
          C * (dist z w / r) := by
  let b := fun z : ℝ × ℝ => beta η z.1 z.2
  have hc : ContDiff ℝ 1 b := beta_contDiff hf hη hzero
  have hs : HasCompactSupport b := by
    have hI : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
    apply HasCompactSupport.of_support_subset_isCompact (hI.prod hI)
    intro z hz
    have h := (beta_support (x := z.1) (y := z.2) (hf.of_le (by norm_num)) hη hzero hz).2
    have hu := (Real.sqrt_lt (by positivity) (by norm_num : (0 : ℝ) ≤ 1)).mp h
    simp only [mem_prod, mem_Icc]
    constructor <;> constructor <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  obtain ⟨A, hA⟩ := hs.exists_bound_of_continuous hc.continuous
  obtain ⟨B, hB⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hc one_ne_zero
  refine ⟨max A B, (NNReal.coe_nonneg B).trans (le_max_right _ _), fun x y => ?_, ?_⟩
  · simpa only [b, Real.norm_eq_abs] using (hA (x,y)).trans (le_max_left A (B : ℝ))
  intro r hr z w
  have hd := hB.dist_le_mul (r⁻¹ • z) (r⁻¹ • w)
  rw [Real.dist_eq, dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
    inv_mul_eq_div] at hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right A (B : ℝ))
    (div_nonneg dist_nonneg hr.le))
  simpa only [b, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inv_mul_eq_div] using hd

/-- The local plane example. A single δ gives bounded positive first
eigenvalue, bounded logarithm and its prescribed modulus for all partial
sums, while the normalized real second derivatives diverge. This statement
does not address the extension to a global torus or its C¹ estimate. -/
theorem local_non_dini (hm : MonotoneOn ω (Icc 0 r₀))
    (hc : ConcaveOn ℝ (Icc 0 r₀) ω) (hz : ω 0 = 0)
    (hd : ¬ IntegrableOn (fun t => ω t / t) (Ioc 0 r₀)) (hR : R ∈ Ioc 0 r₀)
    (hf : ContDiff ℝ 3 η) (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1)
    (hzero : ∀ s ∈ Ici (1 : ℝ), η s = 0) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ N : ℕ, ∀ z : ℝ × ℝ,
        let B := fun w : ℝ × ℝ => laplacian (potential ω η R N) w.1 w.2 / 4
        |δ * B z| ≤ 1 / 2 ∧ |Real.log (1 + δ * B z)| ≤ 1 ∧
        ∀ w : ℝ × ℝ, dist z w ≤ r₀ →
          |Real.log (1 + δ * B z) - Real.log (1 + δ * B w)| ≤ ω (dist z w)) ∧
      ∀ c : ℕ → ℝ, Tendsto
        (fun N : ℕ => deriv (deriv (fun t => δ * potential ω η R N t 0 - c N)) 0)
        atTop atTop := by
  obtain ⟨C, _, hb, hl⟩ := beta_bounds hf hη hzero
  obtain ⟨δ, hδ, hest⟩ := exists_delta_annular_log_modulus (q := 1 / 2)
    C hm hc hz hR (by norm_num) (by norm_num)
  have hf₂ : ContDiff ℝ 2 η := hf.of_le (by norm_num)
  have hpos : ∀ t ∈ Ioc 0 r₀, 0 ≤ ω t := by
    intro t ht
    exact hz ▸ hm ⟨le_rfl, ht.1.le.trans ht.2⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
  refine ⟨δ, hδ, ?_, normalized_center_xx_tendsto hR.1 hR.2
    (hm.mono Ioc_subset_Icc_self) hpos hd hη hδ⟩
  intro N z
  let ρ := fun w : ℝ × ℝ => √(w.1 ^ 2 + w.2 ^ 2)
  let b := fun (i : ℕ) (w : ℝ × ℝ) =>
    beta η (w.1 / (R * (1 / 2) ^ i)) (w.2 / (R * (1 / 2) ^ i))
  have hr (i : ℕ) : 0 < R * (1 / 2) ^ i := mul_pos hR.1 (by positivity)
  have h := hest ρ b (fun i _ hn => scaled_beta_support hR.1 hf₂ hη hzero i hn)
    (fun _ _ => hb _ _) (fun i => hl _ (hr i)) (Finset.range (N + 1)) z
  dsimp only
  simp_rw [laplacian_potential ω hR.1 hf₂ hη]
  exact h

end MAKH.Flat
