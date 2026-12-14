module

public import MAKH.EKNetBase

@[expose] public section

noncomputable section

namespace MAKH.Frozen

open MAKH.Perron Metric Filter Set Topology Matrix
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Matrix d d ℝ → ℝ} {u v q : V → ℝ} {x : V} {l L ν τ : ℝ}

variable {A : V →L[ℝ] V →L[ℝ] ℝ} {b : ℝ}


theorem net_of_unit [FiniteDimensional ℝ V] (w : V) (hw : ‖w‖ = 1)
    {r : ℝ} (hr : 0 < r) :
    ∃ (n : ℕ) (v : Fin n → V), 0 < n ∧ (∀ i, ‖v i‖ = 1) ∧
      ∀ x : V, ‖x‖ = 1 → ∃ i, ‖x - v i‖ ≤ r := by
  obtain ⟨s,hmem,hcov⟩ := (isCompact_sphere (0:V) 1).elim_nhds_subcover
    (fun y ↦ ball y r) (fun _ _ ↦ ball_mem_nhds _ hr)
  have hm (y : V) (hy : ‖y‖ = 1) : ∃ z : s, ‖y - z.val‖ ≤ r := by
    obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (hcov (by simpa using hy : y ∈ sphere (0:V) 1))
    exact ⟨⟨z,hz⟩,by simpa [dist_eq_norm] using (mem_ball.mp h).le⟩
  obtain ⟨z,_⟩ := hm w hw
  have : Nonempty s := ⟨z⟩
  let a := Fintype.equivFin s
  refine ⟨Fintype.card s,fun i ↦ (a.symm i).val,Fintype.card_pos,?_,?_⟩
  · intro i
    simpa using hmem _ (a.symm i).property
  · intro y hy
    obtain ⟨z,hz⟩ := hm y hy
    exact ⟨a z,by simpa using hz⟩

theorem quad_direction_error (A : V →L[ℝ] V →L[ℝ] ℝ)
    {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    A v v - A w w ≤ 2 * ‖A‖ * ‖v-w‖ := by
  have bound (x y : V) : A x y ≤ ‖A‖ * ‖x‖ * ‖y‖ := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact ((A x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg _))
  have h1 := bound (v-w) v
  have h2 := bound w (v-w)
  rw [map_sub,_root_.sub_apply,hv] at h1
  rw [map_sub,hw] at h2
  linarith only [h1,h2]

variable [Fintype d] [DecidableEq d] [Nonempty d]

/-- A fixed finite set of directions controls all differences of symmetric
forms on a common level of the frozen operator. The factor is exactly twice
the dimension times the ellipticity ratio. -/
theorem finite_level_directions [FiniteDimensional ℝ V] (e : OrthonormalBasis d ℝ V)
    (hl : 0 < l) (hL : l ≤ L) :
    ∃ (N : ℕ) (v : Fin N → V), 0 < N ∧ (∀ i, ‖v i‖ = 1) ∧
      ∀ {G : Matrix d d ℝ → ℝ}, UnitOperator l L G →
      ∀ {P : Matrix d d ℝ} {D : V →L[ℝ] V →L[ℝ] ℝ}, (∀ x y, D x y = D y x) →
      G (P + coeff e D) = G P →
      ∀ b : ℝ, 0 ≤ b → (∀ i, D (v i) (v i) ≤ b) →
      ‖D‖ ≤ 2 * (Fintype.card d * L / l) * b := by
  let a : ℝ := Fintype.card d * L / l
  have ha : 0 < a := by have := hl.trans_le hL; unfold a; positivity
  obtain ⟨i⟩ := ‹Nonempty d›
  obtain ⟨N,v,hN,hv,hcov⟩ := net_of_unit (e i) (e.orthonormal.norm_eq_one i)
    (by positivity : 0 < 1/(4*a))
  refine ⟨N,v,hN,hv,?_⟩
  intro G hG P D hsym hlev b hb h
  have hall (x : V) (hx : ‖x‖ = 1) : D x x ≤ b + ‖D‖/(2*a) := by
    obtain ⟨j,hj⟩ := hcov x hx
    have he := (quad_direction_error D hx (hv j)).trans
      (mul_le_mul_of_nonneg_left hj (by positivity))
    rw [show 2*‖D‖*(1/(4*a)) = ‖D‖/(2*a) by ring] at he
    linarith only [he,h j]
  have hh : ‖D‖ ≤ a * (b + ‖D‖/(2*a)) :=
    same_level_bound e hl hL hG hsym hlev (by positivity) hall
  rw [mul_add,show a*(‖D‖/(2*a)) = ‖D‖/2 by field_simp] at hh
  change ‖D‖ ≤ 2*a*b
  linarith only [hh]

local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

/-- Finite directions chosen before the operator, solution and points.
This form applies directly to classical solutions in the unit ball. -/
theorem finite_directions (hl : 0 < l) (hL : l ≤ L) :
    ∃ (N : ℕ) (v : Fin N → E) (A : ℝ), 0 < N ∧ 0 < A ∧ (∀ i, ‖v i‖ = 1) ∧
    ∀ {G : Matrix d d ℝ → ℝ}, UnitOperator l L G →
    ∀ {u : E → ℝ}, (∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0) →
    ∀ y ∈ ball (0:E) 1, ∀ z ∈ ball (0:E) 1, ∀ b : ℝ, 0 ≤ b →
      (∀ i, Jet.d2 u y (v i) (v i) - Jet.d2 u z (v i) (v i) ≤ b) →
      ‖Jet.d2 u y - Jet.d2 u z‖ ≤ A*b := by
  obtain ⟨N,v,hN,hv,h⟩ := finite_level_directions e hl hL
  refine ⟨N,v,2 * (Fintype.card d * L / l),hN,by have := hl.trans_le hL; positivity,hv,?_⟩
  intro G hG u hu y hy z hz b hb hdir
  apply h hG (P := hessian e u z) _ _ b hb hdir
  · intro v w
    exact congrArg₂ (fun a c : ℝ ↦ a-c)
      ((hu y hy).1.isSymmSndFDerivAt (by simp) v w)
      ((hu z hz).1.isSymmSndFDerivAt (by simp) v w)
  · change G (hessian e u z + (hessian e u y - hessian e u z)) = _
    rw [add_sub_cancel,(hu y hy).2,(hu z hz).2]

end MAKH.Frozen
