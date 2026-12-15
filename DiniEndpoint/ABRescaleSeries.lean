module

public import DiniEndpoint.ABRescale
public import DiniEndpoint.ABSharpSeries

/-! Annular log increments from local matrix estimates, including
pairs meeting both sides of the boundary of a chart ball. -/

@[expose] public section
noncomputable section
open Matrix Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace MAKH.ABSharp
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ} {r C : ℝ}

omit [NormedSpace ℝ V] in
private theorem inactive (f : V → ℝ) (H : V) : error f H 0 0 = 0 := by
  simp [error,inc]

/-- It suffices to control H in the ball. If a point lies outside,
the increment there is independent of the chosen value of H. -/
theorem DerivativeBounds.localized_oscillation (d : DerivativeBounds f r C)
    {H E K H' E' K' : V} {β δ t : ℝ}
    (hb : β ≤ r) (hδ : δ ≤ r) (ht : 0 ≤ t)
    (hh : ‖H‖ ≤ β) (he : ‖E‖ ≤ δ) (hk : ‖K‖ ≤ β*δ)
    (hh' : ‖H'‖ ≤ β) (he' : ‖E'‖ ≤ δ) (hk' : ‖K'‖ ≤ β*δ)
    (dh : ‖H-H'‖ ≤ β*t ∨ E = 0 ∧ K = 0 ∨ E' = 0 ∧ K' = 0)
    (de : ‖E-E'‖ ≤ δ*t) (dk : ‖K-K'‖ ≤ β*δ*t) :
    |inc f 0 E - inc f 0 E'| ≤ 2*C*δ*min 1 t ∧
    |error f H E K - error f H' E' K'| ≤ 5*C*β*δ*min 1 t := by
  have hbt := mul_nonneg ((norm_nonneg _).trans hh) ht
  rcases dh with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact d.oscillation hb hδ ht hh he hk hh' he' hk' h de dk
  · simpa only [inactive] using d.oscillation hb hδ ht hh' he hk hh' he' hk'
      (by simpa using hbt) de dk
  · simpa only [inactive] using d.oscillation hb hδ ht hh he hk hh he' hk'
      (by simpa using hbt) de dk

end

variable {X : Type*} [MetricSpace X] {n : ℕ}
  {Ω : ℝ → ℝ} {R ε C L r : ℝ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- H is the old background error, E the frozen cutoff Hessian,
K the unfrozen remainder. No log-density modulus or global bound is
assumed. The radius function z may take any value ≥ R off the chart. -/
structure ScaledFields (i₀ : Fin n) (γ : Fin n → ℝ) (z : X → ℝ) (A : ℕ → X → ℝ)
    (Ω : ℝ → ℝ) (R ε L : ℝ) where
  H : ℕ → X → Mat
  E : ℕ → X → Mat
  K : ℕ → X → Mat
  initial : ∀ x, A 0 x = 0
  inside : ∀ j x, z x < radius R j →
    let W := rescaling i₀ (mass Ω R ε j)
    ∃ B B' : Mat, W * B * W = diagonalForm γ + H j x ∧
      W * B' * W = diagonalForm γ + H j x + E j x + K j x ∧
      A (j+1) x - A j x = Real.log B'.det.re - Real.log B.det.re
  frozen : ∀ j x, z x ≤ radius R j / 2 →
    let W := rescaling i₀ (mass Ω R ε j)
    E j x = W * (stretched i₀ (mass Ω R ε (j+1)) γ - stretched i₀ (mass Ω R ε j) γ) * W
  outside : ∀ j x, radius R j ≤ z x → A (j+1) x = A j x ∧ E j x = 0 ∧ K j x = 0
  size : ∀ j x, ‖H j x‖ ≤ L * weight Ω R ε j ∧
    ‖E j x‖ ≤ L * (ε * Ω (radius R j)) ∧
    ‖K j x‖ ≤ (L * weight Ω R ε j) * (L * (ε * Ω (radius R j)))
  varying : ∀ j x y, z x < radius R j → z y < radius R j →
    ‖H j x-H j y‖ ≤ L * weight Ω R ε j * (dist x y / radius R j)
  cutoff : ∀ j x y,
    ‖E j x-E j y‖ ≤ L * (ε * Ω (radius R j)) * (dist x y / radius R j) ∧
    ‖K j x-K j y‖ ≤ (L * weight Ω R ε j) * (L * (ε * Ω (radius R j))) *
      (dist x y / radius R j)

namespace ScaledFields

variable {i₀ : Fin n} {γ : Fin n → ℝ} {z : X → ℝ} {A : ℕ → X → ℝ}
  (p : ScaledFields i₀ γ z A Ω R ε L)

def g (j : ℕ) (x : X) := inc (logIncrementMap (diagonalForm γ)) 0 (p.E j x)
def e (j : ℕ) (x : X) :=
  error (logIncrementMap (diagonalForm γ)) (p.H j x) (p.E j x) (p.K j x)

theorem sparse (hn : 2 ≤ n) (hR : 0 < R) (hm : ∀ j, 0 < mass Ω R ε j) (x : X) :
    ∃ k, ∀ i, i ≠ k → p.g i x = 0 := by
  have ann (j : ℕ) (hg : p.g j x ≠ 0) :
      radius R j / 2 < z x ∧ z x < radius R j := by
    constructor
    · by_contra! h
      exact hg (frozen_zero i₀ hn (hm j) (hm (j+1)) γ (p.frozen j x h))
    · by_contra! h
      exact hg (by simp [g,inc,(p.outside j x h).2.1])
  have uniq (i j : ℕ) (hi : p.g i x ≠ 0) (hj : p.g j x ≠ 0) : i ≤ j := by
    by_contra! h
    have hr := radius_antitone hR (show j+1 ≤ i from h)
    rw [show radius R (j+1) = radius R j / 4 by unfold radius; rw [pow_succ]; ring] at hr
    linarith only [hr,(ann i hi).2,(ann j hj).1,radius_pos hR j]
  by_cases h : ∃ j, p.g j x ≠ 0
  · obtain ⟨j,hj⟩ := h
    exact ⟨j,fun i hij => by_contra fun hi => hij ((uniq i j hi hj).antisymm (uniq j i hj hi))⟩
  · push Not at h
    exact ⟨0,fun i _ => h i⟩

theorem increment (hn : 2 ≤ n) (hm : ∀ j, 0 < mass Ω R ε j) (j : ℕ) (x : X) :
    A (j+1) x - A j x = p.g j x + p.e j x := by
  rcases lt_or_ge (z x) (radius R j) with h|h
  · obtain ⟨B,B',hb,hb',hd⟩ := p.inside j x h
    exact hd.trans (log_increment_split (det_rescaling i₀ hn (hm j)) hb hb')
  · obtain ⟨ha,he,hk⟩ := p.outside j x h
    simp [g,e,he,hk,ha,inactive,inc]

theorem estimate (hR : 0 < R) (hL : 1 ≤ L)
    (d : DerivativeBounds (logIncrementMap (diagonalForm γ)) r C)
    (hb : ∀ j, L * weight Ω R ε j ≤ r)
    (hd : ∀ j, L * (ε * Ω (radius R j)) ≤ r)
    (j : ℕ) (x y : X) :
    |p.g j x - p.g j y| ≤ (5*C*L^2) * (ε * Ω (radius R j)) * min 1 (dist x y / radius R j) ∧
    |p.e j x - p.e j y| ≤ (5*C*L^2) * (ε * Ω (radius R j)) * min 1 (dist x y / radius R j) *
      weight Ω R ε j := by
  obtain ⟨hx,ex,kx⟩ := p.size j x
  obtain ⟨hy,ey,ky⟩ := p.size j y
  obtain ⟨he,hk⟩ := p.cutoff j x y
  have ht := div_nonneg (dist_nonneg (x:=x) (y:=y)) (radius_pos hR j).le
  have hh : ‖p.H j x-p.H j y‖ ≤ L*weight Ω R ε j * (dist x y / radius R j) ∨
      p.E j x = 0 ∧ p.K j x = 0 ∨ p.E j y = 0 ∧ p.K j y = 0 := by
    rcases lt_or_ge (z x) (radius R j) with h|h
    · rcases lt_or_ge (z y) (radius R j) with h'|h'
      · exact .inl (p.varying j x y h h')
      · exact .inr (.inr (p.outside j y h').2)
    · exact .inr (.inl (p.outside j x h).2)
  obtain ⟨h₁,h₂⟩ := d.localized_oscillation (hb j) (hd j) ht hx ex kx hy ey ky hh he hk
  have hc := d.bound
  have h0 : 0 ≤ ε * Ω (radius R j) := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hL)
    rw [mul_zero]
    exact (norm_nonneg _).trans ex
  have ht' := le_min zero_le_one ht
  refine ⟨h₁.trans ?_,h₂.trans (le_of_eq (by ring))⟩
  rw [← mul_assoc (2*C)]
  have h : 2*C*L ≤ 5*C*L^2 := by
    have hh : 2*L ≤ 5*L^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hh hc.le]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h h0) ht'


theorem logs (hn : 2 ≤ n) (hm : ∀ j, 0 < mass Ω R ε j)
    (hR : 0 < R) (hL : 1 ≤ L)
    (d : DerivativeBounds (logIncrementMap (diagonalForm γ)) r C)
    (hb : ∀ j, L * weight Ω R ε j ≤ r)
    (hd : ∀ j, L * (ε * Ω (radius R j)) ≤ r) :
    LogIncrements A p.g p.e Ω R ε (5*C*L^2) := by
  have both (j : ℕ) (x : X) :
      |p.g j x| ≤ 5*C*L^2 * (ε * Ω (radius R j)) ∧
      |p.e j x| ≤ 5*C*L^2 * (ε * Ω (radius R j)) * weight Ω R ε j := by
    obtain ⟨hx,ex,kx⟩ := p.size j x
    have hβ := (norm_nonneg _).trans hx
    have hδ := (norm_nonneg _).trans ex
    have hk := mul_nonneg hβ hδ
    have hc := d.bound
    have hh := d.localized_oscillation (H':=0) (E':=0) (K':=0) (hb j) (hd j) zero_le_one
      hx ex kx (by simpa using hβ) (by simpa using hδ) (by simpa using hk)
      (.inr (.inr ⟨rfl,rfl⟩)) (by simpa using ex) (by simpa using kx)
    simp only [inactive, show inc (logIncrementMap (diagonalForm γ)) 0 0 = 0 by simp [inc],
      sub_zero,min_self,mul_one] at hh
    have h0 : 0 ≤ ε * Ω (radius R j) := by
      apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hL)
      rw [mul_zero]
      exact hδ
    refine ⟨hh.1.trans ?_,hh.2.trans (le_of_eq (by ring))⟩
    rw [← mul_assoc (2*C)]
    have h : 2*C*L ≤ 5*C*L^2 := by
      have h' : 2*L ≤ 5*L^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left h' hc.le]
    exact mul_le_mul_of_nonneg_right h h0
  exact ⟨p.initial,p.increment hn hm,p.sparse hn hR hm,fun j x => (both j x).1,
    fun j x => (both j x).2⟩

end ScaledFields
end MAKH.ABSharp
