module

public import MAKH.FrozenChainSpectrum
public import MAKH.PerronClassical
public import TauCeti.Analysis.PDE.Ellipticity.Basic

@[expose] public section

open Matrix Set Metric Filter Topology TauCeti.PDE
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace MAKH.Frozen

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

theorem sandwich_bilinear {l L : ℝ} (hl : 0 < l) (hL : l ≤ L)
    {A : Matrix d d ℝ} (ha : l • (1 : Matrix d d ℝ) ≤ A) (hb : A ≤ L • (1 : Matrix d d ℝ)) :
    (∀ ξ : E, l * ‖ξ‖^2 ≤ A.toQuadraticForm' ξ) ∧
    ∀ η ξ : E, |η ⬝ᵥ (A *ᵥ ξ)| ≤ L * ‖η‖ * ‖ξ‖ := by
  constructor
  · intro ξ
    have ht := (posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp ha)).2 ξ
    rw [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg] at ht
    rw [← toQuadraticForm'_smul_one, Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply]
    exact ht
  · intro η ξ
    have hnn : 0 ≤ A := (Matrix.PosSemidef.one.smul hl.le).nonneg.trans ha
    obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hnn
    let T := fun v : E => (EuclideanSpace.equiv d ℝ).symm (B *ᵥ v)
    have hpair (v w : E) : v ⬝ᵥ (A *ᵥ w) = T v ⬝ᵥ T w := by
      rw [hB, ← mulVec_mulVec, dotProduct_mulVec,Matrix.star_eq_conjTranspose,
        vecMul_conjTranspose,star_trivial,star_trivial]
      rfl
    have hbnd (v : E) : ‖T v‖^2 ≤ L * ‖v‖^2 := by
      have ht := (posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hb)).2 v
      rw [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg,hpair] at ht
      rw [← toQuadraticForm'_one,← toQuadraticForm'_smul_one,Matrix.toQuadraticForm'_apply,
        Matrix.toQuadraticForm'_apply,one_mulVec]
      exact ht
    rw [hpair]
    refine le_trans (b := ‖T η‖ * ‖T ξ‖) ?_ ?_
    · simpa [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] using
        abs_real_inner_le_norm (T η) (T ξ)
    have hL₀ := hl.trans_le hL
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (mul_le_mul (hbnd η) (hbnd ξ) (sq_nonneg _) (by positivity)).trans_eq (by ring)

/-- A classical upper Pucci inequality yields precisely the coefficient field
and the classical supersolution inequality for the negative function. No
regularity of the coefficient field is needed in classical weak Harnack. -/
theorem classical_pucci_field {l L : ℝ} (hl : 0 < l) (hL : l ≤ L)
    {W : Set E} {u : E → ℝ} (hu : ∀ x ∈ W, ContDiffAt ℝ 2 u x)
    (hp : ∀ x ∈ W, PucciUpper l L (-hessian e u x)) :
    ∃ a : E → Matrix d d ℝ, UniformlyEllipticOn W a l L ∧
      ∀ x ∈ W, ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ 0 := by
  have hh (x) (hx : x ∈ W) : (hessian e u x).IsHermitian := by
    ext i j
    rw [conjTranspose_apply,star_trivial]
    exact (hu x hx).isSymmSndFDerivAt (by simp) (e j) (e i)
  have hex (x) (hx : x ∈ W) :=
    (pucciUpper_iff hL (hh x hx).neg).mp (hp x hx)
  choose! a ha hb hc using hex
  refine ⟨a,uniformlyEllipticOn_iff.mpr ⟨hl,hL,fun x hx => sandwich_bilinear hl hL (ha x hx) (hb x hx)⟩,?_⟩
  intro x hx
  have he := hc x hx
  rw [mul_neg,trace_neg,neg_nonneg] at he
  change (∑ i, (a x * hessian e u x) i i) ≤ 0 at he
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) he
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsym := congrArg (fun H : Matrix d d ℝ => H i j) (hh x hx).eq
  simp only [conjTranspose_apply,star_trivial] at hsym
  rw [hsym]
  simp [hessian]

/-- In particular, the nonnegative deficit of the centred second difference
of a C² solution is a classical linear supersolution. There is no a priori
bound on the Hessian of u and no differentiation of G. -/
theorem classical_second_field {l L : ℝ} (hl : 0 < l) (hL : l ≤ L)
    {G : Matrix d d ℝ → ℝ} (hG : UnitOperator l L G)
    {u : E → ℝ} (hu : ∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0)
    (h : E) {b : ℝ} (hb : 0 < b) (M : ℝ) {x : E} {R : ℝ}
    (hi : ∀ y ∈ closedBall x R, y ∈ ball (0:E) 1 ∧ y+h ∈ ball (0:E) 1 ∧ y-h ∈ ball (0:E) 1)
    (hm : ∀ y ∈ closedBall x R, b*(u (y+h)+u (y-h)-2*u y) ≤ M) :
    let w := fun y => M - b*(u (y+h)+u (y-h)-2*u y)
    ContinuousOn w (closedBall x R) ∧ ContDiffOn ℝ 2 w (ball x R) ∧
    (∀ y ∈ closedBall x R, 0 ≤ w y) ∧
    ∃ a : E → Matrix d d ℝ, UniformlyEllipticOn (ball x R) a l L ∧
      ∀ y ∈ ball x R, ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ w) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ 0 := by
  intro w
  let q := fun y => b*(u (y+h)+u (y-h)-2*u y)
  have hq (y) (hy : y ∈ closedBall x R) : ContDiffAt ℝ 2 q y := by
    obtain ⟨h0,h1,h2⟩ := hi y hy
    have hp : ContDiffAt ℝ 2 (fun z => u (z+h)) y :=
      (hu _ h1).1.comp y (contDiffAt_id.add contDiffAt_const)
    have hn : ContDiffAt ℝ 2 (fun z => u (z-h)) y :=
      (hu _ h2).1.comp y (contDiffAt_id.sub contDiffAt_const)
    exact contDiffAt_const.mul ((hp.add hn).sub (contDiffAt_const.mul (hu _ h0).1))
  have hw (y) (hy : y ∈ closedBall x R) : ContDiffAt ℝ 2 w y :=
    contDiffAt_const.sub (hq y hy)
  refine ⟨fun y hy => (hw y hy).continuousAt.continuousWithinAt,
    fun y hy => (hw y (ball_subset_closedBall hy)).contDiffWithinAt,
    fun y hy => sub_nonneg.mpr (hm y hy),
    classical_pucci_field hl hL (fun y hy => hw y (ball_subset_closedBall hy)) ?_⟩
  obtain ⟨hc,_,ht⟩ := Perron.viscosity_of_classical hl hG hu
  have ha : SmoothApprox e G u := by
    intro K hk _ ε hε
    refine ⟨u,fun y hy => ⟨(hu y (hk hy)).1,(hu y (hk hy)).2.ge,?_⟩⟩
    simpa using hε
  intro y hy
  have hy' := ball_subset_closedBall hy
  obtain ⟨h0,h1,h2⟩ := hi y hy'
  have ht' : IsLocalMax (q-q) y := by
    rw [sub_self]
    exact Eventually.of_forall fun _ => le_rfl
  have hp := pucci_second_difference e hl hG hc ht ha h hb h0 h1 h2 q (hq y hy') ht'
  have he : w = fun y => (-q) y + M := by
    ext y
    simp [q,w,sub_eq_add_neg,add_comm]
  rw [he,Perron.hessian_translate,Perron.hessian_neg,neg_neg]
  exact hp

end MAKH.Frozen
