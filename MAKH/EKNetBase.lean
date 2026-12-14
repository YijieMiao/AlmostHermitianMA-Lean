module

public import MAKH.PerronClassical

@[expose] public section

noncomputable section

namespace MAKH.Frozen

open MAKH.Perron Metric Filter Set Topology Matrix
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Matrix d d ℝ → ℝ} {u v q : V → ℝ} {x : V} {l L ν τ : ℝ}

variable {A : V →L[ℝ] V →L[ℝ] ℝ} {b : ℝ}


/-- Pass from a one-sided bound on the unit sphere to the homogeneous
bound. Multiplication by the squared norm avoids any singularity at zero. -/
theorem bilinear_unit_upper (h : ∀ v : V, ‖v‖ = 1 → A v v ≤ b) (w : V) :
    A w w ≤ b * ‖w‖^2 := by
  by_cases hw : w = 0
  · simp [hw]
  have hp := norm_pos_iff.mpr hw
  have he : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have hi := h _ he
  rw [map_smul,map_smul,_root_.smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,inv_pow] at hi
  exact (inv_mul_le_iff₀ (by positivity : 0 < ‖w‖^2)).mp hi |>.trans_eq (mul_comm _ _)

/-- For a symmetric bilinear form on a real inner product space the
quadratic numerical radius controls the operator norm without loss. -/
theorem bilinear_norm_of_unit (hb : 0 ≤ b) (hs : ∀ v w, A v w = A w v)
    (h : ∀ v : V, ‖v‖ = 1 → |A v v| ≤ b) : ‖A‖ ≤ b := by
  have h1 (v : V) := bilinear_unit_upper (A := A) (fun w hw ↦ (abs_le.mp (h w hw)).2) v
  have h2 (v : V) : -A v v ≤ b * ‖v‖^2 :=
    bilinear_unit_upper (A := -A) (fun w hw ↦ (abs_le'.mp (h w hw)).2) v
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hb
  intro x hx
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hb
  intro y hy
  have hp := congrArg (fun t : ℝ ↦ b*t) (parallelogram_law_with_norm ℝ x y)
  rw [hx,hy] at hp
  have ha := h1 (x+y)
  have hb' := h2 (x+y)
  have hc := h1 (x-y)
  have hd := h2 (x-y)
  simp only [map_add,map_sub,_root_.add_apply,_root_.sub_apply,hs y x] at ha hb' hc hd
  rw [Real.norm_eq_abs]
  exact abs_le.mpr (by constructor <;> linarith only [ha,hb',hc,hd,hp])

variable [Fintype d]

theorem coeff_pos (e : d → V) (hs : ∀ v w, A v w = A w v) (hp : ∀ v, 0 ≤ A v v) :
    (coeff e A).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · ext i j
    rw [conjTranspose_apply,star_trivial]
    exact hs (e j) (e i)
  · intro a
    have h := hp (∑ i, a i • e i)
    simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul] at h
    simp only [dotProduct,mulVec,star_trivial,coeff,Matrix.of_apply,Finset.mul_sum] at h ⊢
    rw [Finset.sum_comm] at h
    simpa only [mul_left_comm, mul_comm,mul_assoc] using h

/-- Subtract the projection onto v from every basis vector, then sum
nonnegative quadratic evaluations to obtain the trace bound. -/
theorem coeff_trace_bound (e : OrthonormalBasis d ℝ V) (hp : ∀ v, 0 ≤ A v v)
    (v : V) (hv : ‖v‖ = 1) : A v v ≤ (coeff e A).trace := by
  have he : (∑ i, ⟪e i,v⟫ • e i) = v := by
    simpa [e.repr_apply_apply] using e.sum_repr v
  have h1 := congrArg (fun w ↦ A v w) he
  have h2 := congrArg (fun w ↦ A w v) he
  simp only [map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul] at h1 h2
  have h3 : (∑ i, ⟪e i,v⟫ * ⟪e i,v⟫) = 1 := by
    simpa only [real_inner_comm v,real_inner_self_eq_norm_sq,hv,one_pow] using
      e.sum_inner_mul_inner v v
  have h4 := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hp (e i - ⟪e i,v⟫ • v)
  simp only [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,mul_sub,
    Finset.sum_sub_distrib,← mul_assoc,← Finset.sum_mul,h1,h2,h3,one_mul] at h4
  change A v v ≤ ∑ i, A (e i) (e i)
  linarith only [h4]

variable [DecidableEq d] [Nonempty d]

/-- Ellipticity converts one-sided control of the directional quadratic
increments into a two-sided operator norm bound at equal equation levels. -/
theorem same_level_bound (e : OrthonormalBasis d ℝ V) (hl : 0 < l) (hL : l ≤ L)
    (hG : UnitOperator l L G) {P : Matrix d d ℝ} (hs : ∀ v w, A v w = A w v)
    (hle : G (P + coeff e A) = G P) (hb : 0 ≤ b)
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
  rw [hid,hle] at h1
  rw [trace_smul,smul_eq_mul,trace_one] at h2
  have hf : (Fintype.card d : ℝ) ≥ 1 := by exact_mod_cast Fintype.card_pos
  have ha : 1 ≤ (Fintype.card d : ℝ) * L / l := by
    rw [le_div_iff₀ hl,one_mul]
    exact hL.trans (le_mul_of_one_le_left (hl.le.trans hL) hf)
  have ht : (coeff e Q).trace ≤ Fintype.card d * L / l * b := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    linarith only [h1,h2]
  apply bilinear_norm_of_unit (mul_nonneg (zero_le_one.trans ha) hb) hs
  intro v hv
  have hi := (coeff_trace_bound e hpos v hv).trans ht
  rw [hq',hv,one_pow,mul_one] at hi
  exact abs_le.mpr ⟨by linarith only [hi,hb],(h v hv).trans (le_mul_of_one_le_left hb ha)⟩

end MAKH.Frozen
