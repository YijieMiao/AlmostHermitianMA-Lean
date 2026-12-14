module
public import MAKH.OrbitDeficit
public import MAKH.MollifyModulus

@[expose] public section
noncomputable section
open Set MeasureTheory Matrix
open scoped Real ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace MAKH.Profile
open Paired Mollify

/-- Enlarging the common modulus is legitimate even if it is not doubling. -/
theorem four_modulus {M : Type*} [PseudoMetricSpace M] {F : M → ℝ} {Ω : ℝ → ℝ} {R : ℝ}
    (hf : IsDataModulus F Ω R) : IsDataModulus F (scaled 4 Ω) (R/4) := by
  apply scaled_modulus (by norm_num) hf
  intro x y hd
  obtain ⟨_,_,hn,hm,_,_,hh⟩ := hf
  have h0 := dist_nonneg (x:=x) (y:=y)
  have h1 : dist x y ≤ R := by linarith
  have h2 := hm ⟨h0,h1⟩ (show 4*dist x y ∈ Icc 0 R from ⟨by positivity,by linarith⟩)
    (by linarith)
  unfold scaled
  linarith only [hh x y h1,hn _ ⟨h0,h1⟩,h2,h0]

/-- Explicit coefficient after the loss of a factor four in the radius. -/
def lossConstant (n : ℕ) (Z C G D : ℝ) :=
  ((n:ℝ)*Z+1+4*C+8*(n:ℝ)*(8*G)^2) * (1+Z) * D

theorem loss_bound {n : ℕ} {Ω : ℝ → ℝ} {Z C G D L r s δ : ℝ}
    (hZ : 0 ≤ Z) (hC : 0 ≤ C) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hr : 0 < r) (hr' : r ≤ 1) (hΩ : 0 ≤ Ω (4*r)) (hs : 0 < s) (hz : s-1 ≤ Z*r)
    (hδ : δ ≤ (n:ℝ)*(s-1) + (Ω (4*r) + C*(4*r)) + 8*(n:ℝ)*(8*G*r)^2) :
    δ * s * (D*L) ≤ lossConstant n Z C G D * L * (scaled 4 Ω r + r) := by
  let A := (n:ℝ)*Z+1+4*C+8*(n:ℝ)*(8*G)^2
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 1 ≤ A := by
    unfold A
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hZ,hC,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (8*G))]
  have hr2 : r^2 ≤ r := by nlinarith
  have hδ' : δ ≤ A * (scaled 4 Ω r + r) := by
    have h1 : δ ≤ Ω (4*r) + A*r := by
      unfold A
      linarith only [hδ,hr,mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg n),
        mul_le_mul_of_nonneg_left hr2 (show 0 ≤ 8*(n:ℝ)*(8*G)^2 by positivity)]
    unfold scaled
    linarith only [h1,hΩ,mul_le_mul_of_nonneg_right hb hΩ,mul_nonneg ha hr.le]
  have hs' : s ≤ 1+Z := by linarith only [hz,mul_le_mul_of_nonneg_left hr' hZ]
  have hnn : 0 ≤ A * (scaled 4 Ω r + r) := by unfold scaled; positivity
  apply (mul_le_mul_of_nonneg_right (mul_le_mul hδ' hs' hs.le hnn) (mul_nonneg hD hL)).trans
  unfold lossConstant A
  exact le_of_eq (by ring)

end MAKH.Profile
