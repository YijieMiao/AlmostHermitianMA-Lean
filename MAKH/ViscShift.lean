module

public import MAKH.EKNet

@[expose] public section

noncomputable section

namespace MAKH.Regularize

open MAKH.Perron MAKH.Frozen Matrix
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype d] [DecidableEq d] [Nonempty d]
  {G : Matrix d d ℝ → ℝ} {l L : ℝ}
  {A : V →L[ℝ] V →L[ℝ] ℝ} {b : ℝ}

/-- Uniform ellipticity converts a one-sided bound for unit vectors into
an operator norm bound for increments which increase the operator. -/
theorem higher_level_bound (e : OrthonormalBasis d ℝ V) (hl : 0 < l) (hL : l ≤ L)
    (hG : UnitOperator l L G) {P : Matrix d d ℝ} (hs : ∀ v w, A v w = A w v)
    (hle : G P ≤ G (P + coeff e A)) (hb : 0 ≤ b)
    (h : ∀ v : V, ‖v‖ = 1 → A v v ≤ b) :
    ‖A‖ ≤ (Fintype.card d * L / l) * b := by
  let I : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  let Q := b • I - A
  have hq (v w) : Q v w = b * ⟪v,w⟫ - A v w := rfl
  have hq' (v) : Q v v = b * ‖v‖^2 - A v v := by rw [hq,real_inner_self_eq_norm_sq]
  have hpos (v) : 0 ≤ Q v v := by
    rw [hq']
    exact sub_nonneg.mpr (bilinear_unit_upper h v)
  have hsym (v w) : Q v w = Q w v := by rw [hq,hq,real_inner_comm,hs v w]
  have hid : P + coeff e A + coeff e Q = P + b • (1 : Matrix d d ℝ) := by
    rw [add_assoc]
    congr 1
    ext i j
    change A (e i) (e j) + Q (e i) (e j) = b * ((1 : Matrix d d ℝ) i j)
    rw [hq,orthonormal_iff_ite.mp e.orthonormal,Matrix.one_apply,add_sub_cancel]
  have h1 := (hG.2.2.2 (P + coeff e A) _ (coeff_pos e hsym hpos)).1
  have h2 := (hG.2.2.2 P _ (PosSemidef.one.smul hb)).2
  rw [hid] at h1
  rw [trace_smul,smul_eq_mul,trace_one] at h2
  have hf : (Fintype.card d : ℝ) ≥ 1 := by exact_mod_cast Fintype.card_pos
  have ha : 1 ≤ (Fintype.card d : ℝ) * L / l := by
    rw [le_div_iff₀ hl,one_mul]
    exact hL.trans (le_mul_of_one_le_left (hl.le.trans hL) hf)
  have ht : (coeff e Q).trace ≤ Fintype.card d * L / l * b := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    linarith only [h1,h2,hle]
  apply bilinear_norm_of_unit (mul_nonneg (zero_le_one.trans ha) hb) hs
  intro v hv
  have hi := (coeff_trace_bound e hpos v hv).trans ht
  rw [hq',hv,one_pow,mul_one] at hi
  exact abs_le.mpr ⟨by linarith only [hi,hb],(h v hv).trans (le_mul_of_one_le_left hb ha)⟩

/-- A finite family independent of the operator suffices for an increment
with nonnegative change of level. -/
theorem finite_higher_directions [FiniteDimensional ℝ V] (e : OrthonormalBasis d ℝ V)
    (hl : 0 < l) (hL : l ≤ L) :
    ∃ (N : ℕ) (v : Fin N → V), 0 < N ∧ (∀ i, ‖v i‖ = 1) ∧
      ∀ {G : Matrix d d ℝ → ℝ}, UnitOperator l L G →
      ∀ {P : Matrix d d ℝ} {D : V →L[ℝ] V →L[ℝ] ℝ}, (∀ x y, D x y = D y x) →
      G P ≤ G (P + coeff e D) →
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
    higher_level_bound e hl hL hG hsym hlev (by positivity) hall
  rw [mul_add,show a*(‖D‖/(2*a)) = ‖D‖/2 by field_simp] at hh
  change ‖D‖ ≤ 2*a*b
  linarith only [hh]

/-- Compare two symmetric forms when the first lies on the zero level and
the second belongs to the closed superlevel set. The family of directions
and the norm comparison constant are uniform in the two forms. -/
theorem higher_directions [FiniteDimensional ℝ V] (e : OrthonormalBasis d ℝ V)
    (hl : 0 < l) (hL : l ≤ L) :
    ∃ (N : ℕ) (v : Fin N → V) (A : ℝ), 0 < N ∧ 0 < A ∧ (∀ i, ‖v i‖ = 1) ∧
    ∀ {G : Matrix d d ℝ → ℝ}, UnitOperator l L G →
    ∀ P Q : V →L[ℝ] V →L[ℝ] ℝ, (∀ x y, P x y = P y x) → (∀ x y, Q x y = Q y x) →
      G (coeff e P) = 0 → 0 ≤ G (coeff e Q) →
      ∀ b : ℝ, 0 ≤ b → (∀ i, Q (v i) (v i) - P (v i) (v i) ≤ b) →
      ‖Q - P‖ ≤ A*b := by
  obtain ⟨N,v,hN,hv,h⟩ := finite_higher_directions e hl hL
  refine ⟨N,v,2 * (Fintype.card d * L / l),hN,by have := hl.trans_le hL; positivity,hv,?_⟩
  intro G hG P Q hP hQ hGP hGQ b hb hdir
  apply h hG (P:=coeff e P) _ _ b hb hdir
  · intro x y
    exact congrArg₂ (fun a c : ℝ ↦ a-c) (hQ x y) (hP x y)
  · change G (coeff e P) ≤ G (coeff e P + (coeff e Q - coeff e P))
    rw [add_sub_cancel, hGP]
    exact hGQ

end MAKH.Regularize
