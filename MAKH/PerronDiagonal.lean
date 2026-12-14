module

public import MAKH.PerronOscillation

@[expose] public section

noncomputable section

namespace MAKH.Perron

open MAKH.Frozen Metric Filter Set Topology Matrix
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Matrix d d ℝ → ℝ} {u v q : V → ℝ} {x : V} {l L ν τ : ℝ}

namespace Oscillation

variable {δ : ℝ} {f : V → ℝ}


/-- One-sided control using four collinear equally spaced points only. -/
def Diagonal (u : V → ℝ) (τ δ : ℝ) :=
  ∀ z h : V, ‖z‖ ≤ 4*τ → ‖h‖ ≤ 2*τ → diff u (z+h) h - diff u z h ≤ δ

omit [InnerProductSpace ℝ V] in
theorem Diagonal.abs_diff (hu : Diagonal u τ δ) {z h : V} (hz : ‖z‖ ≤ 4*τ)
    (hz' : ‖z+h‖ ≤ 4*τ) (hh : ‖h‖ ≤ 2*τ) :
    |diff u (z+h) h - diff u z h| ≤ δ := by
  refine abs_le'.mpr ⟨hu z h hz hh,?_⟩
  have he (y : V) : diff u y (-h) = diff u y h := by
    simp only [diff,sub_neg_eq_add,← sub_eq_add_neg]
    ring
  rw [neg_sub]
  simpa only [add_neg_cancel_right, he] using hu (z+h) (-h) hz' (by simpa using hh)

/-- Polarization of the diagonal third difference. The first pair of
indices cancels at the second and third sample points respectively,
and the last index cancels at the fourth sample point. -/
def third (u : V → ℝ) (m p q k : V) :=
  u (m-p-p-p-p+q) - 3*u (m-p-p+k) + 3*u (m-q+k+k) - u (m+p+p-q-q+k+k+k)

omit [InnerProductSpace ℝ V] in
theorem third_identity (u : V → ℝ) (m p q k : V) :
    third u m p q k = diff u ((m-q+k+k)+(q-p-p-k)) (q-p-p-k) -
      diff u (m-q+k+k) (q-p-p-k) := by
  rw [third,diff,diff,add_sub_cancel_right,
    show (m-q+k+k)+(q-p-p-k)+(q-p-p-k) = m-p-p-p-p+q by abel,
    show (m-q+k+k)+(q-p-p-k) = m-p-p+k by abel,
    show m-q+k+k-(q-p-p-k) = m+p+p-q-q+k+k+k by abel]
  ring

omit [InnerProductSpace ℝ V] in
theorem Diagonal.third_bound (hu : Diagonal u τ δ) {m p q k : V} (hτ : 0 < τ)
    (hm : ‖m‖ ≤ 2*τ) (hp : ‖p‖ ≤ τ/4) (hq : ‖q‖ ≤ τ/4) (hk : ‖k‖ ≤ 2*τ/3) :
    |third u m p q k| ≤ δ := by
  rw [third_identity]
  apply hu.abs_diff
  · linarith only [hm,hq,hk,hτ,norm_sub_le m q,norm_add_le (m-q) k,norm_add_le (m-q+k) k]
  · rw [show (m-q+k+k)+(q-p-p-k) = m-p-p+k by abel]
    linarith only [hm,hp,hk,hτ,norm_sub_le m p,norm_sub_le (m-p) p,norm_add_le (m-p-p) k]
  · linarith only [hq,hp,hk,hτ,norm_sub_le q p,norm_sub_le (q-p) p,norm_sub_le (q-p-p) k]

omit [InnerProductSpace ℝ V] in
theorem polarize (u : V → ℝ) (m b a : V) :
    third u m b b a - third u m b (-b) a - third u m (-b) b a + third u m (-b) (-b) a -
    (third u m b b (-a) - third u m b (-b) (-a) - third u m (-b) b (-a) +
      third u m (-b) (-b) (-a)) =
    diff u (m+a+a+a) (b+b+b+b) - diff u (m-a-a-a) (b+b+b+b) := by
  have he (k : V) :
      third u m b b k - third u m b (-b) k - third u m (-b) b k + third u m (-b) (-b) k =
        u (m-b-b-b-b+b) - u (m-b-b-b-b+(-b)) - u (m-(-b)-(-b)-(-b)-(-b)+b) +
        u (m-(-b)-(-b)-(-b)-(-b)+(-b)) + diff u (m+k+k+k) (b+b+b+b) := by
    unfold third diff
    rw [show m+b+b-b-b+k+k+k = m+k+k+k by abel,
      show m+b+b-(-b)-(-b)+k+k+k = m+k+k+k+(b+b+b+b) by abel,
      show m+(-b)+(-b)-b-b+k+k+k = m+k+k+k-(b+b+b+b) by abel,
      show m+(-b)+(-b)-(-b)-(-b)+k+k+k = m+k+k+k by abel]
    ring
  rw [he,he,show m+(-a)+(-a)+(-a) = m-a-a-a by abel]
  ring

/-- A one-sided third difference bound along lines controls the full
oscillation of second differences for pairs of arbitrary centres. -/
theorem Diagonal.variation (hu : Diagonal u τ δ) (hτ : 0 < τ) : Variation u τ (8*δ) := by
  intro y z h hy hz hh
  let m := (1/2:ℝ) • (y+z)
  let b := (1/4:ℝ) • h
  let a := (1/6:ℝ) • (y-z)
  have hm : ‖m‖ ≤ 2*τ := by
    unfold m
    rw [norm_smul, Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith [norm_add_le y z]
  have hb : ‖b‖ ≤ τ/4 := by
    unfold b
    rw [norm_smul, Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
    linarith
  have ha : ‖a‖ ≤ 2*τ/3 := by
    unfold a
    rw [norm_smul, Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/6)]
    linarith [norm_sub_le y z]
  have hn : ‖-b‖ ≤ τ/4 := by simpa using hb
  have hp (k : V) (hk : ‖k‖ ≤ 2*τ/3) :
      |third u m b b k - third u m b (-b) k - third u m (-b) b k + third u m (-b) (-b) k| ≤
        4*δ := by
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp (hu.third_bound hτ hm hb hb hk),
      abs_le.mp (hu.third_bound hτ hm hb hn hk),abs_le.mp (hu.third_bound hτ hm hn hb hk),
      abs_le.mp (hu.third_bound hτ hm hn hn hk)]
  have he := polarize u m b a
  rw [show m+a+a+a = y by unfold m a; module,
    show m-a-a-a = z by unfold m a; module,show b+b+b+b = h by unfold b; module] at he
  rw [← he]
  exact (abs_sub _ _).trans ((add_le_add (hp a ha) (hp (-a) (by simpa using ha))).trans
    (by linarith))

/-- A single-radius, one-sided secant comparison without forcing the
Hessian of any polynomial. -/
def SmallDiagonal [Fintype d] (e : OrthonormalBasis d ℝ V) (l L τ ν : ℝ) : Prop :=
  ∀ G : Matrix d d ℝ → ℝ, Frozen.UnitOperator l L G →
  ∀ u : V → ℝ, ContinuousOn u (ball 0 1) →
    IsSubsolution e G u → IsSupersolution e G u → SmoothApprox e G u →
    (∀ y ∈ ball (0:V) 1, |u y| ≤ 1) →
    Diagonal u τ (τ^ν / 4 * τ^2 / factor (Fintype.card d) / 8)

theorem pde_of_diagonal [Fintype d] [FiniteDimensional ℝ V] [DecidableEq d] [Nonempty d]
    (e : OrthonormalBasis d ℝ V) (hl : 0 < l)
    (hτ : 0 < τ) (ht : τ < 1/4) (hν : 0 < ν) (h : SmallDiagonal e l L τ ν) :
    ∃ D : ℝ, 0 < D ∧ DirichletOnUnit e l L ∧ EKOnUnit e l L D ν := by
  apply pde_of_oscillation e hl hτ ht hν
  intro G hG u hc hs ht' ha hb
  have hh := (h G hG u hc hs ht' ha hb).variation hτ
  simpa only [mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0)] using hh

end Oscillation

end MAKH.Perron
