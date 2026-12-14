module

public import MAKH.PairedAbsorb

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Real InnerProductSpace
namespace MAKH.Profile

/-- The budget after the paired complex-linear correction. The factor four
is the uniform ratio between the profile's sup norm and its cost radius. -/
def absorptionConstant (B C N : ℝ) : ℝ :=
  let k := √(1+B)*(N/2*4)
  C + 24*k + 8*k^2

theorem absorption_nonneg {B C N : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hN : 0 ≤ N) :
    0 ≤ absorptionConstant B C N := by
  unfold absorptionConstant
  dsimp only
  have h : 0 < 1+B := by positivity
  positivity

/-- The two smallness conditions can be enforced after the weight has
been chosen. Neither threshold depends on the maximizing point. -/
theorem absorption_small {D w₀ : ℝ} (hD : 0 ≤ D) (hw₀ : 0 < w₀) (G : ℝ) :
    ∃ δ k : ℝ, 0 < δ ∧ 0 < k ∧ ∀ {K W L r t : ℝ}, k < K → w₀ ≤ W → K * W ≤ 4 * L →
      0 < r → r < δ → 0 ≤ t → t ≤ 2 * G → D * (r+L⁻¹) * t^2 ≤ 1 := by
  let A := 2*D*(2*G)^2+1
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A⁻¹,4*A/w₀,by positivity,by positivity,?_⟩
  intro K W L r t hK hW hL hr hr' ht ht'
  have hK' : 0 < K := lt_trans (by positivity) hK
  have h₁ := ((div_lt_iff₀ hw₀).mp hK).trans_le
    ((mul_le_mul_of_nonneg_left hW hK'.le).trans hL)
  have h₂ : A ≤ L := by linarith only [h₁]
  have h₃ : L⁻¹ ≤ A⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hA h₂
  have hL' : 0 < L := hA.trans_le h₂
  calc
    _ ≤ D * (A⁻¹+A⁻¹) * (2*G)^2 := by gcongr
    _ = (2*D*(2*G)^2) / A := by ring
    _ ≤ 1 := (div_le_one hA).mpr (by unfold A; linarith)

set_option maxHeartbeats 1000000 in
/-- The complex linear correction gives a constant and a term linear
in the weight slope. Absorb both into the endpoint error coefficient. -/
theorem absorption_cost {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {j : V →L[ℝ] V} {d : V →L[ℝ] V →L[ℝ] V}
    {B C N r p q : ℝ} {h : ℝ → V}
    (hB : 0 ≤ B) (hN : 0 ≤ N) (hn : ∀ v, ‖d v‖ ≤ N * ‖v‖)
    (hr : 0 < r) (hp : 1 ≤ p) (hp' : p ≤ 2) (hq : -1 ≤ q) (hq' : q ≤ 0)
    (hh : ContinuousOn h Paired.segment) (hsize : ∀ z ∈ Paired.segment, ‖h z‖ ≤ 4*r)
    (hc : cost intervalLaw id B h = r^2)
    (ho : ∀ X, ‖j X‖ = ‖X‖) (hsk : ∀ X, inner ℝ X (j X) = 0) (hj : ∀ X, j (j X) = -X)
    (ξ : V →L[ℝ] ℝ) (X : V) (hX : ‖X‖ = 1) :
    let H := Paired.chosen j d ξ p h
    let t := |ξ X| + |ξ (j X)|
    Paired.weightForm B r p q (ξ X) h (H X) + Paired.weightForm B r p q (ξ (j X)) h (H (j X)) ≤
      (absorptionConstant B C N - C) * (1+t) := by
  intro H t
  have he : |q+p^2-2*p| ≤ 2 := by
    rw [abs_le]
    constructor
    · nlinarith only [hq,sq_nonneg (p-1)]
    · nlinarith only [hq',mul_nonneg (zero_le_one.trans hp) (sub_nonneg.mpr hp')]
  have hw := Paired.chosen_cancel (d:=d) hh hB hr hc hp hp' hq' he (by norm_num : (0:ℝ) ≤ 4)
    hsize ho hsk hj ξ X hX
  let k := √(1+B)*(N/2*4)
  have hk : Paired.correctionSize B 4 d ≤ k := by
    unfold Paired.correctionSize k
    have hn' := d.opNorm_le_bound hN hn
    gcongr
  have hk₀ : 0 ≤ Paired.correctionSize B 4 d := by unfold Paired.correctionSize; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  refine hw.trans ?_
  calc
    _ ≤ 4*(4+2)*t*k + 2*(2+2)*k^2 := by
      unfold t
      gcongr
    _ ≤ (C + 24*k + 8*k^2 - C) * (1+t) := by
      linarith only [hk₀.trans hk,mul_nonneg (sq_nonneg k) ht]

set_option maxHeartbeats 1000000 in
/-- Scalar bookkeeping with the twice projected normalization.
The drift in the central Hessian is denoted by U, the weighted drift by V. -/
theorem absorb_twice {C D r L t l d x y A S U V u w z R : ℝ}
    (hC : 0 ≤ C) (hD : C ≤ D) (hr : 0 < r) (hL : 0 < L)
    (hl : 2*(D+1) ≤ l) (hd : 2*D^2 ≤ d)
    (ht : t = |l*x|+|l*y|) (hs : D*(r+L⁻¹)*t^2 ≤ 1)
    (hu : u = A-2-U) (hw : w+V = l*(A-2)-d*l*(x^2+y^2))
    (hz : z ≤ (D-C)*(1+t))
    (hR : S-2-U-L*r^2*V-C*L*r^2*(1+t+(r+L⁻¹)*t^2) ≤ R) :
    L*r^2*(w+z)+u-R ≤ (1+l*(L*r^2))*A-S := by
  rw [ht] at hs
  have h := Paired.absorb_errors hl (hC.trans hD) hd hs
  rw [← ht] at h
  have h₁ := mul_nonneg (sub_nonneg.mpr hD) (mul_nonneg
    (show 0 ≤ r+L⁻¹ by positivity) (sq_nonneg t))
  have h₂ : 0 ≤ L*r^2 := by positivity
  linear_combination hR + hu + L*r^2*hw + L*r^2*hz + L*r^2*h + L*r^2*h₁

end MAKH.Profile
