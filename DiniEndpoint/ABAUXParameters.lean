module
public import DiniEndpoint.ABAUXEndpoint
/-!
# Fixed weights and the high eigenvalue regime
-/
@[expose] public section
noncomputable section
open Filter Topology Set
namespace MAKH.AB.Auxiliary
set_option maxHeartbeats 1800000

structure Weights (p : ℕ) (κ ε₀ A B : ℝ) : Prop where
  positive : 0 < κ
  bounded : κ ≤ 1/64
  quadratic : B*κ^2 ≤ κ/4
  eps : 0 < ε₀
  epsSmall : ε₀ ≤ 1/10
  energy : B*ε₀ ≤ 1/2
  amplitude : 1 ≤ A
  mass : B/ε₀+B*κ ≤ A/2
  exponent : B ≤ (p:ℝ)
  power : 1 < p

variable {p : ℕ} {κ ε₀ A B C D R P K h l Y q : ℝ}

theorem weights (hB : 1 ≤ B) : ∃ (p : ℕ) (κ ε₀ A : ℝ), Weights p κ ε₀ A B := by
  obtain ⟨p,hp⟩ := exists_nat_gt B
  let k := min (1/64) (1/(4*B))
  have hk : 0 < k := by unfold k; positivity
  have hk' : B*k ≤ 1/4 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4*B)).mp (show k ≤ 1/(4*B) from min_le_right _ _)
    linarith only [hh]
  refine ⟨p,k,k,max 1 (2*(B/k+B*k)),hk,min_le_left _ _,?_,hk,?_,by linarith only [hk'],
    le_max_left _ _,?_,hp.le,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hk' hk.le]
  · exact (min_le_left _ _).trans (by norm_num)
  · linarith only [le_max_right (1:ℝ) (2*(B/k+B*k))]
  · exact_mod_cast hB.trans_lt hp

def phaseBound (A C : ℝ) := 4 + Real.exp (2*A*C)
def ratio (A C : ℝ) := Real.exp (-(phaseBound A C))/8

theorem ratio_pos (A C : ℝ) : 0 < ratio A C := by unfold ratio; positivity

theorem weight_lower (hp : 0 < p) (hK : 0 < K) (hq : q ≤ phaseBound A C)
    (hh : 1/8 ≤ weight p (l/K) q) : ratio A C*K ≤ l := by
  have hr : 1/8 ≤ weight p (l/K) q ^ (1/(p:ℝ)) := by
    have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp
    refine le_trans ?_ (Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/8) hh (by positivity))
    simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/8) (by norm_num)
      (one_div_le_one_div_of_le zero_lt_one h1)
  have h := mul_le_mul hr (Real.exp_le_exp.mpr (neg_le_neg hq)) (Real.exp_pos _).le
    (by positivity : 0 ≤ weight p (l/K) q ^ (1/(p:ℝ)))
  change 1/8*Real.exp (-phaseBound A C) ≤ cap p (weight p (l/K) q) q at h
  rw [cap_root hp,show 1/8*Real.exp (-phaseBound A C) = ratio A C by unfold ratio; ring] at h
  exact (le_div_iff₀ hK).mp ((le_max_iff.mp h).resolve_right (ratio_pos A C).not_ge)

/-- The ratio threshold can be fixed before choosing the temporary
bound on the Hessian. The drift and dimension are geometric data. -/
theorem high_threshold (n : ℕ) (D : ℝ) (hR : 0 ≤ R) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hw : Weights p κ ε₀ A B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (P K l h : ℝ), 1 ≤ P → P ≤ K → P/K ≤ δ →
      ratio A D*K ≤ l → 1 ≤ h → h ≤ Real.exp (2*A*D) →
      P ≤ l ∧ 3/2+√P*R ≤ ε₀/h*l ∧
      n*A*h+B*A^2*h^2*P/l ≤ κ*(l/(2*C))/P/2 := by
  let H := Real.exp (2*A*D)
  let Z := n*A*H+B*A^2*H^2
  have hA := hw.amplitude
  have hk := hw.positive
  have he := hw.eps
  have hH : 0 < H := Real.exp_pos _
  have hZ : 0 ≤ Z := by unfold Z; positivity
  let L := max 1 (max ((2+R)*H/ε₀) (4*C*Z/κ))
  have hL : 1 ≤ L := le_max_left _ _
  have hL' := zero_lt_one.trans_le hL
  refine ⟨ratio A D/L,div_pos (ratio_pos _ _) hL',?_⟩
  intro P K l h hP hK hr hl hh hH'
  have hp := zero_lt_one.trans_le hP
  have hp' := hp.trans_le hK
  have hPL := ((div_le_div_iff₀ hp' hL').mp hr).trans hl
  have hpl := (le_mul_of_one_le_right hp.le hL).trans hPL
  have hpos := hp.trans_le hpl
  refine ⟨hpl,?_,?_⟩
  · have hs : √P ≤ P := Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith only [hP]⟩
    have hz : (2+R)*H/ε₀ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    have h₁ : 3/2+√P*R ≤ P*(2+R) := by
      linarith only [hP,mul_le_mul_of_nonneg_right hs hR]
    rw [div_mul_eq_mul_div,le_div_iff₀ (zero_lt_one.trans_le hh)]
    refine (mul_le_mul h₁ hH' (by linarith) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hPL he.le,
      mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp hz) hp.le]
  · have hz : 4*C*Z/κ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
    have h₁ : B*A^2*h^2*P/l ≤ B*A^2*H^2 := (div_le_iff₀ hpos).mpr
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (zero_le_one.trans hh) hH' 2) (by positivity)) hpl hp.le (by positivity))
    refine (add_le_add (mul_le_mul_of_nonneg_left hH' (by positivity : 0 ≤ (n:ℝ)*A)) h₁).trans ?_
    change Z ≤ _
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),le_div_iff₀ hp,← mul_div_assoc,
      le_div_iff₀ (by positivity : 0 < 2*C)]
    linarith only [mul_le_mul_of_nonneg_right hPL hk.le,
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hk).mp hz) hp.le]

end MAKH.AB.Auxiliary
