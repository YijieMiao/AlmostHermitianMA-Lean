module
public import MAKH.QuotientScale

@[expose] public section
noncomputable section
open Filter Topology Set
open scoped ContDiff
namespace MAKH.TwoPoint

variable {X : Type*} [MetricSpace X] {n : ℕ}
  {ψ Ψ Z η : ℝ → ℝ} {K C R S d m a : ℝ}

set_option maxHeartbeats 1600000

/-- A numerical bound for every attained positive slope. For the two
costs one may take S at or below the regularity radius. The enlarged
constant in SmallScale absorbs the factor two in the exponential bound. -/
theorem quotient_ceiling (hK : 0 ≤ K) (hR : 0 < R) (hS : 0 < S)
    (hd : 0 < d) (hm : 0 < m) (ha : 0 ≤ a) (C : ℝ)
    (hΨ : MonotoneOn Ψ (Ici 0)) (hp : ∀ r, 0 < r → 0 < Ψ r) (h₀ : Ψ 0 = 0)
    (hlo : ∀ r ∈ Ioo 0 S, d*r ≤ Ψ r)
    (hsmall : SmallScale Z η (P ψ) (Q ψ) n (2*K+2) a) :
    ∃ L : ℝ, 0 < L ∧ ∀ (φ W : X → ℝ),
    (∀ x, m ≤ W x ∧ W x ≤ 1) → (∀ x y, φ y - φ x ≤ C) →
    (∀ x y, dist x y < R → φ y - φ x ≤ η (dist x y)) →
    let l := optimalSlope φ W Ψ
    0 < l → IsGreatest (quotients φ W Ψ) l →
    (∀ x y, x ≠ y → quotient φ W Ψ x y = l →
      let r := dist x y
      let D := φ y - φ x
      let p := P ψ r
      let q := Q ψ r
      r < R → r < S → 1/3 ≤ p → p ≤ 1 → p+q-p^2 ≤ 0 →
      r^2 ≤ D → (K^2+3*K)*r^2 ≤ -2*q →
      Z r+(n+2:ℝ)*(a*D) ≤ 1/2 →
      |q|/endpointCap K ≤ 2*(Z r+(n+2:ℝ)*(a*D))) →
    l ≤ L ∧ ∀ x y, |φ x - φ y| ≤ L * Ψ (dist x y) := by
  obtain ⟨δ,hδ,hgood⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  let ε := min δ (min R (min 1 S))
  have he : 0 < ε := lt_min hδ (lt_min hR (lt_min zero_lt_one hS))
  obtain ⟨L,hL⟩ := exists_gt (max (1/(m*d)) (C/(m*Ψ ε)))
  have hL' := lt_of_le_of_lt (le_max_left _ _) hL
  have hL₀ : 0 < L := lt_trans (by positivity : 0 < 1/(m*d)) hL'
  refine ⟨L,hL₀,?_⟩
  intro φ W hw hC hφ l hl hg hcrit
  suffices hle : l ≤ L by
    have bound (x y : X) : φ y - φ x ≤ L*Ψ (dist x y) := by
      by_cases h : x = y
      · simp [h,h₀]
      have hz := hp _ (dist_pos.mpr h)
      have hu := (div_le_iff₀ (mul_pos (hm.trans_le (hw x).1) hz)).mp
        (show quotient φ W Ψ x y ≤ l from hg.2 ⟨x,y,h,rfl⟩)
      rw [← mul_assoc] at hu
      exact hu.trans (mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right hl.le (hw x).2).trans hle) hz.le)
    refine ⟨hle,fun x y => abs_sub_le_iff.mpr ⟨?_,bound x y⟩⟩
    simpa only [dist_comm y x] using bound y x
  by_contra! h
  obtain ⟨x,y,hxy,hq⟩ := hg.1
  let r := dist x y
  have hr : 0 < r := dist_pos.mpr hxy
  have hD : φ y-φ x = l*(W x*Ψ r) :=
    (div_eq_iff (mul_pos (hm.trans_le (hw x).1) (hp _ hr)).ne').mp hq
  have hr' : r < ε := by
    by_contra! hε
    have h₂ := (div_lt_iff₀ (mul_pos hm (hp _ he))).mp
      (lt_of_le_of_lt (le_max_right _ _) (hL.trans h))
    have hb := mul_le_mul_of_nonneg_left (mul_le_mul (hw x).1
      (hΨ he.le hr.le hε) (hp _ he).le (hm.trans_le (hw x).1).le) hl.le
    exact h₂.not_ge (hb.trans (hD.symm.trans_le (hC x y)))
  obtain ⟨hrδ,hrR,hr₁,hrS⟩ : r < δ ∧ r < R ∧ r < 1 ∧ r < S := by
    simpa only [ε,lt_min_iff] using hr'
  have hD' : r^2 ≤ φ y-φ x := by
    have h₁ := (div_lt_iff₀ (mul_pos hm hd)).mp (hL'.trans h)
    rw [hD]
    refine (show r^2 ≤ r by nlinarith only [hr,hr₁]).trans
      ((le_mul_of_one_le_left hr.le h₁.le).trans ?_)
    rw [mul_assoc l, mul_assoc m]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hw x).1 (hlo _ ⟨hr,hrS⟩)
      (mul_nonneg hd.le hr.le) (hm.trans_le (hw x).1).le) hl.le
  obtain ⟨hp₀,hp₁,hp₂,hE,hE',hbad⟩ := hgood ⟨hr,hrδ⟩
  have hcap : 0 < endpointCap K := by unfold endpointCap; positivity
  have hcap' : 2*endpointCap K ≤ endpointCap (2*K+2) := by unfold endpointCap; nlinarith
  have hh : Z r+(n+2:ℝ)*(a*(φ y-φ x)) ≤ err Z η n a r :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hφ x y hrR) ha) (by positivity))
  have hsm : (K^2+3*K)*r^2 ≤ -2*Q ψ r := by
    have hu : 0 ≤ 4*endpointCap (2*K+2)*err Z η n a r :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hcap,hcap'])) hE
    have hv := mul_le_mul_of_nonneg_left (show r^2 ≤ r by nlinarith only [hr,hr₁])
      (show 0 ≤ K^2+3*K by positivity)
    linarith only [hu,hv,hbad,mul_nonneg hK hr.le,mul_nonneg (sq_nonneg K) hr.le,hr]
  have hlow := (div_le_iff₀ hcap).mp
    ((hcrit x y hxy hq hrR hrS hp₀ hp₁ hp₂ hD' hsm (hh.trans hE')).trans
      (mul_le_mul_of_nonneg_left hh (by norm_num)))
  have hpos : 0 ≤ (2*(2*K+2)^2+7*(2*K+2))*r := by positivity
  linarith only [hpos,hlow,hbad,mul_le_mul_of_nonneg_right hcap' hE,neg_le_abs (Q ψ r)]

end MAKH.TwoPoint
