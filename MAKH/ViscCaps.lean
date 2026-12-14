module
public import MAKH.ViscPeak
public import MAKH.ViscShift

@[expose] public section
noncomputable section
open Function MeasureTheory Measure Metric Filter Topology Set Matrix TauCeti.PDE
open scoped MatrixOrder Matrix.Norms.L2Operator ENNReal RealInnerProductSpace
namespace MAKH.Regularize
open MAKH.Frozen MAKH.Perron
variable {d : Type*} [Fintype d] [DecidableEq d] {l L k R S M : ℝ}
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ
variable {x : EuclideanSpace ℝ d} {f : EuclideanSpace ℝ d → ℝ}

variable [Nonempty d] {N : ℕ} {v : Fin N → EuclideanSpace ℝ d}
  {G : Matrix d d ℝ → ℝ} {u : EuclideanSpace ℝ d → ℝ} {A K ε : ℝ}
  {U : ℕ → EuclideanSpace ℝ d → ℝ}

local notation "Hess" => E →L[ℝ] E →L[ℝ] ℝ


def DirectionBound (G : Matrix d d ℝ → ℝ) (v : Fin N → E) (A : ℝ) : Prop :=
  ∀ P Q : Hess, (∀ z w, P z w = P w z) → (∀ z w, Q z w = Q w z) →
    G (coeff e P) = 0 → 0 ≤ G (coeff e Q) →
    ∀ b : ℝ, 0 ≤ b → (∀ i, Q (v i) (v i) - P (v i) (v i) ≤ b) →
    ‖Q - P‖ ≤ A*b

def Semi (u : E → ℝ) (K : ℝ) : Prop :=
  ∀ y ∈ ball (0:E) (1/8), ∀ w : E, ‖w‖ = 1 → ∀ t : ℝ, |t| ≤ 1/8 →
    u (y+t • w) + u (y-t • w) - 2*u y ≤ K*t^2

def Transfers (x : E) (u : E → ℝ) (U : ℕ → E → ℝ) : Prop :=
  ∀ (w : E), ‖w‖ = 1 → ∀ (r m : ℝ), 0 < r → r ≤ 1/8 →
    (∀ y ∈ ball x r, ∀ t ∈ Ioo (0:ℝ) r, diff u w t y ≤ m) →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ y ∈ ball x (r/2), Jet.d2 (U n) y w w ≤ m

omit [DecidableEq d] [Nonempty d] in
theorem cap_K (hx : x ∈ ball (0:E) (1/8)) (h : Semi u K) {w : E} (hw : ‖w‖ = 1) :
    K ∈ caps u x w := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp isOpen_ball x hx
  refine ⟨min r (1/8),by positivity,?_⟩
  intro y hy t ht
  have hy' := hs (ball_subset_ball (min_le_left _ _) hy)
  have hd := h y hy' w hw t (by rw [abs_of_pos ht.1];exact ht.2.le.trans (min_le_right _ _))
  rw [diff,← div_eq_inv_mul]
  exact (div_le_iff₀ (sq_pos_of_pos ht.1)).mpr hd

omit [DecidableEq d] [Nonempty d] in
theorem eventually_d2 (ht : Transfers x u U) {w : E} (hw : ‖w‖ = 1)
    {b : ℝ} (hb : b ∈ caps u x w) :
    ∀ᶠ n in atTop, Jet.d2 (U n) x w w ≤ b := by
  obtain ⟨r,hr,h⟩ := hb
  let s := min r (1/8)
  have hs : 0 < s := by unfold s;positivity
  obtain ⟨N,hN⟩ := ht w hw s b hs (min_le_right _ _) (fun y hy t ht =>
    h y (ball_subset_ball (min_le_left _ _) hy) t ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩)
  exact (eventually_ge_atTop N).mono fun n hn => hN n hn x (mem_ball_self (half_pos hs))

omit [Nonempty d] in
theorem caps_lower (hG : UnitOperator l L G)
    (hv : ∀ i, ‖v i‖ = 1) (hD : DirectionBound G v A)
    (hx : x ∈ ball (0:E) (1/8)) (hk : 0 < K) (h : Semi u K)
    (ht : Transfers x u U) (hU : ∀ n, ContDiff ℝ 2 (U n))
    (hs : ∀ n, 0 ≤ G (hessian e (U n) x)) {w : E} (hw : ‖w‖ = 1) :
    BddBelow (caps u x w) := by
  refine ⟨-(A*K),?_⟩
  intro b hb
  have hall : ∀ᶠ n in atTop, ∀ i, Jet.d2 (U n) x (v i) (v i) ≤ K :=
    eventually_all.mpr (fun i => eventually_d2 ht (hv i) (cap_K hx h (hv i)))
  obtain ⟨n,hn,hn'⟩ := (hall.and (eventually_d2 ht hw hb)).exists
  have hz : G (coeff e (0 : Hess)) = 0 := by
    rw [show coeff e (0 : Hess) = 0 by ext;simp [coeff],hG.1]
  have he := hD 0 (Jet.d2 (U n) x) (by simp)
    ((hU n).contDiffAt.isSymmSndFDerivAt (by simp)) hz (hs n) K hk.le
    (fun i => by simpa using hn i)
  rw [sub_zero (Jet.d2 (U n) x)] at he
  have h' : |Jet.d2 (U n) x w w| ≤ A*K :=
    (show |Jet.d2 (U n) x w w| ≤ ‖Jet.d2 (U n) x‖ by
      simpa only [Real.norm_eq_abs,hw,mul_one] using (Jet.d2 (U n) x).le_opNorm₂ w w).trans he
  exact (abs_le.mp h').1.trans hn'

omit [Nonempty d] [DecidableEq d] in
theorem near_jet (hU : ∀ n, ContDiff ℝ 2 (U n)) (ht : Transfers x u U)
    (hs : ∀ n, ∀ y ∈ ball (0:E) (1/8), 0 ≤ G (hessian e (U n) y))
    (hx : x ∈ ball (0:E) (1/8)) (hv : ∀ i, ‖v i‖ = 1) (hD : DirectionBound G v A)
    {B : Hess} (hsym : ∀ z w, B z w = B w z) (he : G (coeff e B) = 0)
    {m : Fin N → ℝ} {r b : ℝ} (hr : 0 < r) (hr' : r ≤ 1/8) (hb : 0 ≤ b)
    (hm : ∀ i, ∀ y ∈ ball x r, ∀ t ∈ Ioo (0:ℝ) r, diff u (v i) t y ≤ m i)
    (hB : ∀ i, m i - B (v i) (v i) ≤ b) :
    ∃ s : ℝ, 0 < s ∧ ∃ n₀ : ℕ, ∀ y ∈ ball x s, ∀ n ≥ n₀, ‖Jet.d2 (U n) y - B‖ ≤ A*b := by
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp isOpen_ball x hx
  have H : ∀ᶠ n in atTop, ∀ i, ∀ y ∈ ball x (r/2), Jet.d2 (U n) y (v i) (v i) ≤ m i := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨n,hn⟩ := ht _ (hv i) r _ hr hr' (hm i)
    exact eventually_atTop.2 ⟨n,hn⟩
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 H
  refine ⟨min δ (r/2),by positivity,n₀,?_⟩
  intro y hy n hn
  refine hD _ _ hsym ((hU n).contDiffAt.isSymmSndFDerivAt (by simp))
    he (hs n y (hd (ball_subset_ball (min_le_left _ _) hy))) b hb ?_
  exact fun i => (sub_le_sub_right (h₀ n hn i y (ball_subset_ball (min_le_right _ _) hy))
    _).trans (hB i)
end MAKH.Regularize
