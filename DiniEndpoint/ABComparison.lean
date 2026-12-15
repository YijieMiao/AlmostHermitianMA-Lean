module

public import DiniEndpoint.ABIteration
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The one-sided comparison between successive elliptic problems

The contact hypotheses below specify the estimates required from the smooth
elliptic solutions, their geodesic comparison and their lifted second
variation. This file proves the implications of those estimates. It does
not construct the auxiliary solutions or their contact points.
-/

@[expose] public section
open Filter Topology
noncomputable section
namespace MAKH.AB

set_option maxHeartbeats 650000

/-- The normalized penalty coefficient is bounded below using only the
comparison with zero in the same fiber. Here `k` is K |z|² / 2, and
`a`, `a₀` are the directional derivatives of consecutive solutions. -/
theorem one_sided {L U d β μ t k a a₀ cv δ : ℝ}
    (hL : 0 < L) (hU : 0 ≤ U) (hd : 0 ≤ d) (hβ : 0 ≤ β)
    (ht : 0 < t) (hk : 0 ≤ k) (hkt : L^2 * k ≤ t) (hlarge : U ≤ L^3)
    (hmin : a + k * (cv + L^3 * β) ≤ δ)
    (hmax : δ ≤ a₀ + k * (cv + U * d + U * β) + U * t * μ) :
    (a - a₀) / t ≤ U * μ + U / L^2 * d := by
  have hsq : 0 < L^2 := by positivity
  have h1 : k * (U * d) ≤ (U / L^2 * d) * t := by
    calc
      k * (U * d) = U / L^2 * d * (L^2 * k) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hkt (by positivity)
  have h2 := mul_le_mul_of_nonneg_left hlarge (mul_nonneg hk hβ)
  apply (div_le_iff₀ ht).mpr
  linarith only [h1,h2,hmin,hmax]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- In the tangent bundle, apply this to `x = D_V`, `y = I_V`. The
actual bilinear form is tested on the difference, preserving the sign
of the mixed term. The eigenvalue deficit `D` may have either sign. -/
theorem direction (Q : LinearMap.BilinForm ℝ E) (x y : E)
    (hsym : ∀ u v, Q u v = Q v u) (hpos : ∀ u, 0 ≤ Q u u)
    {D em ev : ℝ} (hm : D - em ≤ Q x y) (hv : Q y y ≤ D + ev) :
    D ≤ Q x x + 2 * em + ev := by
  have h := hpos (x-y)
  rw [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right,
    LinearMap.BilinForm.sub_right, hsym y x] at h
  linarith only [h,hm,hv]

/-- Exponential and positive-part power used in the weighted eigenvalue. -/
def weight (p : ℕ) (s q : ℝ) : ℝ := Real.exp (p*q) * max s 0 ^ p

/-- Positive-part power difference coefficient, written without a
separate case for exponent zero. -/
def powCoef (p : ℕ) (S : ℝ) : ℝ :=
  ∑ i ∈ Finset.range p, S^i * S^(p-1-i)

theorem powCoef_nonneg (p : ℕ) {S : ℝ} (hS : 0 ≤ S) : 0 ≤ powCoef p S :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem pos_power_le (p : ℕ) {S x y : ℝ} (hS : 0 ≤ S)
    (hx : x ≤ S) (hy : y ≤ S) :
    max x 0 ^ p - max y 0 ^ p ≤ powCoef p S * max (x-y) 0 := by
  have hx₀ := le_max_right x (0 : ℝ)
  have hy₀ := le_max_right y (0 : ℝ)
  have hpos : 0 ≤ ∑ i ∈ Finset.range p,
      max x 0 ^ i * max y 0 ^ (p-1-i) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hsum : (∑ i ∈ Finset.range p, max x 0 ^ i * max y 0 ^ (p-1-i)) ≤
      powCoef p S := by
    refine Finset.sum_le_sum ?_
    intro i _
    exact mul_le_mul (pow_le_pow_left₀ hx₀ (max_le hx hS) i)
      (pow_le_pow_left₀ hy₀ (max_le hy hS) _) (by positivity) (by positivity)
  have hgap : max x 0 - max y 0 ≤ max (x-y) 0 := by
    apply sub_le_iff_le_add.mpr
    refine max_le ?_ (add_nonneg (le_max_right _ _) hy₀)
    linarith only [le_max_left (x-y) (0:ℝ),le_max_left y (0:ℝ)]
  rw [← geom_sum₂_mul]
  exact (mul_le_mul_of_nonneg_left hgap hpos).trans
    (mul_le_mul_of_nonneg_right hsum (le_max_right _ _))

/-- Exponential difference using the tangent line at the larger
argument. This only needs an upper bound on the first exponent. -/
theorem exp_le_gap (p : ℕ) {A q r : ℝ} (hq : q ≤ A) :
    Real.exp (p*q) - Real.exp (p*r) ≤ Real.exp (p*A) * ((p:ℝ)*|q-r|) := by
  have h := Real.add_one_le_exp ((p:ℝ)*r - p*q)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h
  have hq' := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg p))
  calc
    _ ≤ Real.exp (p*q) * (p*(q-r)) := by linarith only [h]
    _ ≤ Real.exp (p*q) * (p*|q-r|) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg p)) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right hq' (by positivity)

def slope (p : ℕ) (S A : ℝ) : ℝ := Real.exp (p*A) * powCoef p S
def drift (p : ℕ) (S A : ℝ) : ℝ := S^p * Real.exp (p*A) * p

/-- The weighted difference is linear in the positive part of the
Hessian difference. No absolute value on the latter is needed. -/
theorem weight_sub_le (p : ℕ) {x y S A q r : ℝ}
    (hS : 0 ≤ S) (hx : x ≤ S) (hy : y ≤ S) (hq : q ≤ A) :
    weight p x q - weight p y r ≤
      slope p S A * max (x-y) 0 + drift p S A * |q-r| := by
  have hp := powCoef_nonneg p hS
  have h1 := mul_le_mul_of_nonneg_left (pos_power_le p hS hx hy) (Real.exp_pos (p*q)).le
  have h2 := mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg p)))
    (show 0 ≤ powCoef p S * max (x-y) 0 from by positivity)
  have h3 := mul_le_mul_of_nonneg_left (exp_le_gap (r:=r) p hq)
    (show 0 ≤ max y 0 ^ p from by positivity)
  have h4 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (le_max_right y 0) (max_le hy hS) p)
    (show 0 ≤ Real.exp (p*A) * (p*|q-r|) from by positivity)
  unfold weight slope drift
  linarith only [h1,h2,h3,h4]

/-- Uniform choices made before considering any particular refinement.
`U` collects geometric constants, `P` can depend on Λ = `L`.
The bound on the coefficient in the final recurrence is a condition
on Λ alone and does not involve `P`. -/
structure Choices (p : ℕ) (S A L U P c : ℝ) : Prop where
  size : 0 ≤ S
  large : 0 < L
  geometric : 0 ≤ U
  remainder : 0 ≤ P
  coercive : 0 < c
  cutoff : U ≤ L^3
  ratio : U / L ≤ 1
  contract : slope p S A * (U/L*2) ≤ 1/2

def horizontalCost (L U P : ℝ) : ℝ := P + 2*L*U + 3*(U/L)
def directionCost (L U P : ℝ) : ℝ := (U/L) * horizontalCost L U P + 3*P
def comparisonCost (p : ℕ) (S A L U P : ℝ) : ℝ :=
  P + slope p S A * directionCost L U P + drift p S A * P

theorem Choices.cost_nonneg {p : ℕ} {S A L U P c : ℝ} (h : Choices p S A L U P c) :
    0 ≤ comparisonCost p S A L U P := by
  have := h.size
  have := h.large
  have := h.geometric
  have := h.remainder
  have := powCoef_nonneg p h.size
  unfold comparisonCost slope drift directionCost horizontalCost
  positivity

/-- The scaled horizontal estimate. The terms involving `B` and `F` here
are `t * ℬ` and `t * ℱ`. The first variation is used with its original
sign, and the square-root error is absorbed pointwise. -/
theorem horizontal {L U P c d β μ B F raw grad : ℝ}
    (hL : 0 < L) (hU : 0 ≤ U) (hUL : U / L ≤ 1)
    (hd : 0 ≤ d) (hμ : μ ≤ β)
    (hF : 0 ≤ F) (hFB : F ≤ B)
    (hsmall : U * (1 / L + Real.sqrt μ) + U / L ≤ c)
    (hgrad : grad ≤ U * μ + U / L^2 * d)
    (hraw : raw ≤ d + P*β - c*B + L*(U*μ + grad) +
        U*(1/L + Real.sqrt μ)*F + U/L*(B + 3*β)) :
    raw ≤ 2*d + horizontalCost L U P * β := by
  have h1 := mul_le_mul_of_nonneg_left hFB
    (show 0 ≤ U * (1/L + Real.sqrt μ) from by positivity)
  have h2 := mul_le_mul_of_nonneg_right hsmall (hF.trans hFB)
  have h3 := mul_le_mul_of_nonneg_left hgrad hL.le
  have h4 : L * (U / L^2 * d) ≤ d := by
    calc
      L * (U / L^2 * d) = U/L*d := by field_simp
      _ ≤ d := by simpa using mul_le_mul_of_nonneg_right hUL hd
  have h5 := mul_le_mul_of_nonneg_left hμ (mul_nonneg hL.le hU)
  unfold horizontalCost
  linarith only [hraw,h1,h2,h3,h4,h5]

/-- Data at a nontrivial contact. The form is already divided by
`b_* K`, `raw = -t ℒ Φ`, `x` and `y` are the two normalized Hessian
entries, and the comparison along the geodesic is measured in units
of the time step. Each estimate to be supplied by the geometric proof
is a separate field. -/
structure Contact (E : Type*) [AddCommGroup E] [Module ℝ E] (p : ℕ)
    (S A L U P c d M M' β : ℝ) where
  μ : ℝ
  t : ℝ
  k : ℝ
  a : ℝ
  a₀ : ℝ
  cv : ℝ
  δ : ℝ
  F : ℝ
  B : ℝ
  raw : ℝ
  x : ℝ
  y : ℝ
  q : ℝ
  r : ℝ
  Q : LinearMap.BilinForm ℝ E
  D : E
  I : E
  ht : 0 < t
  hk : 0 ≤ k
  radius : L^2 * k ≤ t
  hμ : μ ≤ β
  hF : 0 ≤ F
  hFB : F ≤ B
  small : U * (1/L + Real.sqrt μ) + U/L ≤ c
  lower : a + k * (cv + L^3 * β) ≤ δ
  upper : δ ≤ a₀ + k * (cv + U * d + U * β) + U * t * μ
  lift : raw ≤ d + P*β - c*B + L*(U*μ + (a-a₀)/t) +
        U*(1/L + Real.sqrt μ)*F + U/L*(B + 3*β)
  symm : ∀ X Y, Q X Y = Q Y X
  psd : ∀ X, 0 ≤ Q X X
  trace : Q D D ≤ (U/L)*raw
  mixed : (x-y) - P*β ≤ Q D I
  vertical : Q I I ≤ (x-y) + P*β
  hx : x ≤ S
  hy : y ≤ S
  hq : q ≤ A
  close : |q-r| ≤ P*β
  touch : M - weight p x q ≤ P*β
  next : weight p y r ≤ M'

variable {p : ℕ} {S A L U P c d M M' β : ℝ}

/-- The two Taylor inequalities, horizontal trace estimate and the
single direction give a bound on the normalized eigenvalue loss. -/
theorem Contact.deficit (h : Contact E p S A L U P c d M M' β)
    (hc : Choices p S A L U P c) (hd : 0 ≤ d) (hβ : 0 ≤ β) :
    max (h.x-h.y) 0 ≤ U/L*2*d + directionCost L U P * β := by
  have hpos := hc.large
  have hgeom := hc.geometric
  have hrem := hc.remainder
  have hgrad := one_sided hc.large hc.geometric hd hβ h.ht h.hk h.radius
    hc.cutoff h.lower h.upper
  have hraw := horizontal hc.large hc.geometric hc.ratio hd h.hμ h.hF h.hFB
    h.small hgrad h.lift
  have ht := h.trace.trans
    (mul_le_mul_of_nonneg_left hraw (div_nonneg hgeom hpos.le))
  have hv := direction h.Q h.D h.I h.symm h.psd h.mixed h.vertical
  apply max_le
  · unfold directionCost
    linarith only [ht,hv]
  · unfold directionCost horizontalCost
    positivity

/-- Lipschitz control of the weighted power converts the directional
deficit into the positive loss of the weighted maximum. -/
theorem Contact.contract (h : Contact E p S A L U P c d M M' β)
    (hc : Choices p S A L U P c) (hd : 0 ≤ d) (hβ : 0 ≤ β) :
    max (M-M') 0 ≤ d/2 + comparisonCost p S A L U P * β := by
  have hs := hc.size
  have hpow := powCoef_nonneg p hs
  have hL : 0 ≤ slope p S A := by unfold slope; positivity
  have hD : 0 ≤ drift p S A := by unfold drift; positivity
  have hw := weight_sub_le p hs h.hx h.hy (r:=h.r) h.hq
  have hh := mul_le_mul_of_nonneg_left (h.deficit hc hd hβ) hL
  have he := mul_le_mul_of_nonneg_left h.close hD
  have hc' := mul_le_mul_of_nonneg_right hc.contract hd
  apply max_le
  · unfold comparisonCost
    linarith only [h.next,h.touch,hw,hh,he,hc']
  · exact add_nonneg (by positivity) (mul_nonneg hc.cost_nonneg hβ)

/-- Required contact data along one sequence of elliptic problems. At
the floor `1/4` no nontrivial contact is needed. -/
structure ContactChain (E : Type*) [AddCommGroup E] [Module ℝ E] (p : ℕ)
    (S A L U P c : ℝ) (M b : ℕ → ℝ) (N : ℕ) : Prop where
  start : 1 ≤ M 0
  finish : M N ≤ 1/4
  floor : ∀ j, j ≤ N → 1/4 ≤ M j
  error : ∀ j, j < N → 0 ≤ b j
  contact : ∀ j, j+1 < N → 1/4 < M (j+1) →
    Nonempty (Contact E p S A L U P c (drop M j) (M (j+1)) (M (j+2)) (b j))

theorem ContactChain.toChain {u b : ℕ → ℝ} {N : ℕ}
    (h : ContactChain E p S A L U P c u b N)
    (hc : Choices p S A L U P c) :
    Chain u b (comparisonCost p S A L U P) N := by
  refine ⟨h.start,h.finish,h.error,?_⟩
  intro j hj
  have hβ := h.error j (by omega)
  rcases le_or_gt (u (j+1)) (1/4) with low|high
  · have hle := low.trans (h.floor (j+2) (by omega))
    have hz : drop u (j+1) = 0 := max_eq_right (sub_nonpos.mpr hle)
    rw [hz]
    exact add_nonneg (div_nonneg (drop_nonneg u j) (by norm_num)) (mul_nonneg hc.cost_nonneg hβ)
  · obtain ⟨H⟩ := h.contact j hj high
    exact H.contract hc (drop_nonneg u j) hβ

/-- Exclusion of a refining family of comparison contacts at all small
positive scales. Here the pair of directions at each contact is
represented in the fixed model space `E`. -/
theorem no_contact_chain (E : Type*) [AddCommGroup E] [Module ℝ E]
    {β : ℝ → ℕ → ℕ → ℝ} (hc : Choices p S A L U P c)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ N : ℕ,
      (∑ j ∈ Finset.range N, β r N j) < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ¬ ∃ M : ℕ → ℕ → ℝ,
      Tendsto (fun N => drop (M N) 0) atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, ContactChain E p S A L U P c (M N) (β r N) N := by
  filter_upwards [no_chain hc.cost_nonneg hs] with r hr
  rintro ⟨u,hu,H⟩
  exact hr ⟨u,hu,H.mono fun _ hi => hi.toChain hc⟩


/-- The choice of Λ precedes the choice of the solution and is
independent of the error constant P. It may also be made larger
than an arbitrary cutoff comparison threshold. -/
theorem choose_parameters (p : ℕ) (S A U c L₀ : ℝ)
    (hS : 0 ≤ S) (hU : 0 ≤ U) (hc : 0 < c) :
    ∃ L > L₀, ∃ μ₀ > (0 : ℝ), (∀ P, 0 ≤ P → Choices p S A L U P c) ∧
      ∀ μ ≤ μ₀, U * (1 / L + Real.sqrt μ) + U / L ≤ c := by
  obtain ⟨L,hL⟩ := exists_gt (max (max (max L₀ 1) U) (max (4*U/c) (4*slope p S A*U)))
  have h₀ := lt_of_le_of_lt (le_max_left _ _) hL
  have h₁ := lt_of_le_of_lt (le_max_left _ _) h₀
  have h₂ := lt_of_le_of_lt (le_max_right _ _) hL
  have h1 : 1 < L := lt_of_le_of_lt (le_max_right _ _) h₁
  have hpos : 0 < L := by linarith only [h1]
  have hu : U < L := lt_of_le_of_lt (le_max_right _ _) h₀
  have h2 : 4*U/c < L := lt_of_le_of_lt (le_max_left _ _) h₂
  have h3 : 4*slope p S A*U < L := lt_of_le_of_lt (le_max_right _ _) h₂
  let a := c / (2 * (U+1))
  have ha : 0 < a := by unfold a; positivity
  refine ⟨L,lt_of_le_of_lt (le_max_left _ _) h₁,a^2,by positivity,?_,?_⟩
  · intro P hP
    refine ⟨hS,hpos,hU,hP,hc,?_,?_,?_⟩
    · have hpow := mul_nonneg (sub_nonneg.mpr h1.le)
        (show 0 ≤ L * (L+1) by positivity)
      linarith only [hu,hpow]
    · exact (div_le_iff₀ hpos).mpr (by simpa using hu.le)
    · field_simp
      linarith only [h3]
  · intro μ hμ
    have hμ' : Real.sqrt μ ≤ a := (Real.sqrt_le_iff).mpr ⟨ha.le,hμ⟩
    have h4 : U/L ≤ c/4 := by
      rw [div_le_iff₀ hpos]
      linarith only [(div_lt_iff₀ hc).mp h2]
    have h5 : U * Real.sqrt μ ≤ c/2 := by
      calc
        U * Real.sqrt μ ≤ U*a := mul_le_mul_of_nonneg_left hμ' hU
        _ ≤ (U+1)*a := by linarith only [ha]
        _ = c/2 := by unfold a; field_simp
    rw [mul_add, ← mul_div_assoc, mul_one]
    linarith only [h4,h5]

/-- A horizontal unit vector in the lifted frame. The hypotheses
`hv` and `hu` are the linear reconstruction and Parseval identities
for the coefficients of the base vector. The lifted directions
themselves need not be orthogonal. -/
theorem frame_trace {ι : Type*} [Fintype ι] (Q : LinearMap.BilinForm ℝ E)
    (hpos : ∀ X, 0 ≤ Q X X) (e : ι → E) (u : ι → ℝ) (V : E)
    (hv : ∑ i, u i • e i = V) (hu : ∑ i, u i ^ 2 = 1) :
    Q V V ≤ ∑ i, Q (e i) (e i) := by
  have hfirst : ∑ i, u i * Q V (e i) = Q V V := by
    simpa [map_sum,smul_eq_mul] using congrArg (Q V) hv
  have hsecond : ∑ i, u i * Q (e i) V = Q V V := by
    simpa [map_sum, LinearMap.sum_apply, smul_eq_mul] using
      congrArg (fun z => Q z V) hv
  have hlast : ∑ i, u i^2 * Q V V = Q V V := by
    rw [← Finset.sum_mul,hu,one_mul]
  have hsum : 0 ≤ ∑ i, (Q (e i) (e i) - u i * Q V (e i)
      - u i * Q (e i) V + u i^2 * Q V V) := by
    apply Finset.sum_nonneg
    intro i _
    have h := hpos (e i - u i • V)
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    linarith only [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    hfirst,hsecond,hlast] at hsum
  linarith only [hsum]

/-- From the weighted lifted trace to the normalized horizontal
estimate in `Contact.trace`. In manuscript notation the weights
`b i` are Λ K aᵢ / 2, with one entry for each real direction. -/
theorem horizontal_of_frame {ι : Type*} [Fintype ι] (Q : LinearMap.BilinForm ℝ E)
    (hpos : ∀ X, 0 ≤ Q X X) (e : ι → E) (u b : ι → ℝ) (V : E)
    (hv : ∑ i, u i • e i = V) (hu : ∑ i, u i ^ 2 = 1)
    {L U raw : ℝ} (hL : 0 < L) (hcoeff : ∀ i, L ≤ U * b i)
    (hraw : raw = ∑ i, b i * Q (e i) (e i)) :
    Q V V ≤ U/L*raw := by
  refine (frame_trace Q hpos e u V hv hu).trans ?_
  rw [hraw, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  have hi : 1 ≤ U/L*b i := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL, one_mul]
    exact hcoeff i
  simpa using mul_le_mul_of_nonneg_right hi (hpos (e i))

end MAKH.AB
