module

public import MAKH.EKLipschitz
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

noncomputable section
namespace MAKH.ViscInterior
open MAKH.Frozen Matrix Set
open scoped Matrix.Norms.Elementwise MatrixOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A linear functional on symmetric matrices represented by a symmetric matrix. -/
theorem rep (f : Matrix d d ℝ →L[ℝ] ℝ) :
    ∃ A : Matrix d d ℝ, A.IsHermitian ∧ ∀ H : Matrix d d ℝ,
    H.IsHermitian → f H = (A * H).trace := by
  let g := f.toLinearMap.comp symmetricProjection
  let A := Matrix.of fun i j : d => g (single j i (1:ℝ))
  refine ⟨A,?_,?_⟩
  · ext i j
    rw [conjTranspose_apply,star_trivial]
    change f (symmetricProjection (single i j (1:ℝ))) =
        f (symmetricProjection (single j i (1:ℝ)))
    simp only [symmetricProjection,LinearMap.coe_mk,AddHom.coe_mk,conjTranspose_single,
      star_trivial,add_comm]
  · intro H hh
    have hf : f H = g H := by
      change f H = f (symmetricProjection H)
      rw [symmetricProjection_fixed hh]
    rw [hf,show g H = g (∑ i : d, ∑ j : d, single i j (H i j)) from
      congrArg g (matrix_eq_sum_single H)]
    simp only [map_sum,Matrix.trace,diag_apply,A]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change g (single j i (H j i)) = g (single j i (1:ℝ)) * H j i
    rw [mul_comm,←smul_eq_mul,←map_smul,smul_single,smul_eq_mul,mul_one]

omit [Fintype d] [DecidableEq d] in
private theorem nonneg_sep {G : Matrix d d ℝ → ℝ} {f : Matrix d d ℝ →L[ℝ] ℝ}
    {b : ℝ} (hs : ∀ H, 0 ≤ G H → b < f H)
    (A : Matrix d d ℝ) (ha : ∀ t : ℝ, 0 ≤ t → 0 ≤ G (t • A)) :
    0 ≤ f A := by
  by_contra! h
  let t := max 0 ((-b+1)/(-f A))
  have ht : 0 ≤ t := le_max_left _ _
  have he := (div_le_iff₀ (neg_pos.mpr h)).mp (le_max_right 0 ((-b+1)/(-f A)))
  have hh := hs _ (ha t ht)
  rw [map_smul,smul_eq_mul] at hh
  unfold t at hh
  linarith

variable [Nonempty d]

/-- A strict separator for a forbidden Hessian is positive definite.
The lower ellipticity bound is used to rule out a degenerate separator. -/
theorem separate {l L : ℝ} (hl : 0 < l) (hL : l ≤ L)
    {G : Matrix d d ℝ → ℝ} (hG : UnitOperator l L G)
    {Q : Matrix d d ℝ} (hQ : Q.IsHermitian) (hneg : G Q < 0) :
    ∃ (A : Matrix d d ℝ) (b : ℝ), A.PosDef ∧ (A * Q).trace < b ∧
      ∀ H : Matrix d d ℝ, H.IsHermitian → 0 ≤ G H → b < (A * H).trace := by
  have hc : Convex ℝ {H | 0 ≤ G H} := by
    intro X hx Y hy a b ha hb hab
    exact (add_nonneg (smul_nonneg ha (show 0 ≤ G X from hx))
      (smul_nonneg hb (show 0 ≤ G Y from hy))).trans
        (hG.2.2.1.2 (mem_univ X) (mem_univ Y) ha hb hab)
  let : LocallyConvexSpace ℝ (Matrix d d ℝ) := inferInstanceAs (LocallyConvexSpace ℝ (d → d → ℝ))
  obtain ⟨f,b,hq,hs⟩ := geometric_hahn_banach_point_closed hc
    (isClosed_le continuous_const hG.2.1) (show Q ∉ {H | 0 ≤ G H} from hneg.not_ge)
  have hs' : ∀ H, 0 ≤ G H → b < f H := hs
  let n := (Fintype.card d : ℝ)
  have hn : 0 < n := by unfold n; positivity
  have hLp : 0 < L := hl.trans_le hL
  have hp : 0 < f 1 := by
    let t := -G Q / (l*n)
    have ht : 0 < t := by exact div_pos (neg_pos.mpr hneg) (mul_pos hl hn)
    have h := (hG.2.2.2 Q _ (Matrix.PosSemidef.one.smul ht.le)).1
    rw [trace_smul,trace_one,smul_eq_mul] at h
    have he : l * (t*n) = -G Q := by unfold t; field_simp
    have hf := hs' (Q + t • 1) (by unfold n at he;linarith only [h,he])
    rw [map_add,map_smul,smul_eq_mul] at hf
    exact pos_of_mul_pos_right (show 0 < t * f 1 by linarith) ht.le
  obtain ⟨A,hA,hr⟩ := rep f
  refine ⟨A,b,?_,by rwa [← hr Q hQ],fun H hH h => by rw [← hr H hH];exact hs' H h⟩
  apply posDef_iff_dotProduct_mulVec.mpr
  refine ⟨hA,?_⟩
  intro x hx
  let R := vecMulVec x x
  have hR : R.PosSemidef := by simpa only [star_trivial] using posSemidef_vecMulVec_self_star x
  have ht : 0 < R.trace := by
    unfold R; rw [trace_vecMulVec]
    simpa only [star_trivial] using dotProduct_self_star_pos_iff.mpr hx
  let a := l * R.trace / (L*n)
  have ha : 0 < a := by unfold a;positivity
  have hv : 0 ≤ f (R - a • 1) := by
    apply nonneg_sep hs'
    intro t ht'
    have h₁ := (hG.2.2.2 0 _ (hR.smul ht')).1
    have h₂ := (hG.2.2.2 (t • (R - a • 1)) _ (Matrix.PosSemidef.one.smul
      (mul_nonneg ht' ha.le))).2
    rw [trace_smul,smul_eq_mul,zero_add,hG.1] at h₁
    rw [smul_sub,smul_smul,sub_add_cancel,trace_smul,trace_one,smul_eq_mul] at h₂
    have he : L * (t*a*n) = l * (t*R.trace) := by unfold a;field_simp
    unfold n at he
    rw [smul_sub,smul_smul]
    linarith only [h₁,h₂,he]
  rw [map_sub,map_smul,smul_eq_mul,hr R hR.isHermitian] at hv
  have he : 0 < (A * R).trace := (mul_pos ha hp).trans_le (sub_nonneg.mp hv)
  unfold R at he
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at he
  rw [star_trivial]
  exact he

end MAKH.ViscInterior
