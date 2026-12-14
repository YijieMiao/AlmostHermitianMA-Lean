module

public import MAKH.PerronSmoothEK

@[expose] public section

noncomputable section

namespace MAKH.Perron

open MAKH.Frozen Metric Filter Set Topology Matrix
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Matrix d d ℝ → ℝ} {u v q : V → ℝ} {x : V} {l L ν τ : ℝ}

namespace Oscillation

variable {δ : ℝ} {f : V → ℝ}

def diff (u : V → ℝ) (x h : V) := u (x+h) + u (x-h) - 2 * u x

def AlmostLinear (f : V → ℝ) (τ δ : ℝ) :=
  (∀ x, f (-x) = -f x) ∧ ContinuousOn f (closedBall 0 τ) ∧
    ∀ x h : V, ‖x‖ ≤ τ → ‖h‖ ≤ τ → |diff f x h| ≤ δ


omit [InnerProductSpace ℝ V] in
theorem AlmostLinear.zero (h : AlmostLinear f τ δ) : f 0 = 0 := by
  have h0 := h.1 0
  rw [neg_zero] at h0
  linarith

/-- On a line the Jensen defect controls interpolation on the entire
segment. At a point of maximum error reflect either endpoint through it,
choosing the endpoint whose reflection lies on the segment. -/
theorem AlmostLinear.ray (h : AlmostLinear f τ δ) {v : V} (hv : ‖v‖ ≤ τ)
    {t : ℝ} (ht : |t| ≤ 1) : |f (t • v) - t * f v| ≤ δ := by
  let I := Icc (-1:ℝ) 1
  let g := fun s : ℝ ↦ f (s • v) - s * f v
  have hb (s : ℝ) (hs : s ∈ I) : ‖s • v‖ ≤ τ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr hs)).trans hv
  have hc : ContinuousOn g I :=
    (h.2.1.comp (show Continuous (fun s : ℝ ↦ s • v) by fun_prop).continuousOn
      (fun s hs ↦ mem_closedBall_zero_iff.mpr (hb s hs))).sub
      (continuous_id.mul continuous_const).continuousOn
  have ht' : t ∈ I := abs_le.mp ht
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht'⟩ hc.abs
  apply (show |g t| ≤ |g s| from hm ht').trans
  obtain ⟨a,ha,ha',hz⟩ : ∃ a : ℝ, a-s ∈ I ∧ 2*s-a ∈ I ∧ f (a • v) = a * f v := by
    obtain ⟨h1,h2⟩ := hs
    rcases le_total 0 s with hh|hh
    · exact ⟨1,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by simp⟩
    · exact ⟨-1,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by simp [h.1]⟩
  have hi := h.2.2 _ _ (hb _ hs) (hb _ ha)
  rw [diff, ← add_smul,← sub_smul, add_sub_cancel, show s-(a-s) = 2*s-a by ring,hz] at hi
  have hj : |g (2*s-a)| ≤ |g s| := hm ha'
  have hk : |g (2*s-a) - 2*g s| ≤ δ := by
    unfold g
    ring_nf at hi ⊢
    exact hi
  have hh := abs_sub_le (g (2*s-a) - 2*g s) 0 (g (2*s-a))
  rw [sub_sub_cancel_left, abs_neg,abs_mul,abs_of_pos (two_pos : (0:ℝ)<2),sub_zero,zero_sub,abs_neg] at hh
  linarith only [hh,hj,hk]

theorem AlmostLinear.sum_two (h : AlmostLinear f τ δ) {y : V} (hx : ‖x‖ ≤ τ)
    (hy : ‖y‖ ≤ τ) : |f (x+y) - (f x + f y)| ≤ 2*δ := by
  let a := (1/2 : ℝ) • (x+y)
  let b := (1/2 : ℝ) • (x-y)
  have ha : ‖a‖ ≤ τ := by
    unfold a
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith only [hx,hy,norm_add_le x y]
  have hb : ‖b‖ ≤ τ := by
    unfold b
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith only [hx,hy,norm_sub_le x y]
  have h1 := h.2.2 _ _ ha ha
  have h2 := h.2.2 _ _ ha hb
  rw [diff,show a+a = x+y by unfold a; module, sub_self,h.zero] at h1
  rw [diff,show a+b = x by unfold a b; module,show a-b = y by unfold a b; module] at h2
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp h1,abs_le.mp h2])

variable [Fintype d]

theorem partial_norm (e : OrthonormalBasis d ℝ V) (x : V) (s : Finset d) :
    ‖∑ i ∈ s, ⟪e i,x⟫ • e i‖ ≤ ‖x‖ := by
  classical
  let p := ∑ i ∈ s, ⟪e i,x⟫ • e i
  have he : ⟪p,p⟫ = ⟪p,x⟫ := by
    unfold p
    rw [sum_inner,sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [real_inner_smul_left,real_inner_smul_left,inner_sum]
    simp [real_inner_smul_right,orthonormal_iff_ite.mp e.orthonormal,hi]
  have h : ‖p‖^2 ≤ ‖p‖*‖x‖ := by
    rw [← real_inner_self_eq_norm_sq,he]
    exact (le_abs_self _).trans (abs_real_inner_le_norm p x)
  change ‖p‖ ≤ _
  nlinarith [norm_nonneg x]

def interp (e : OrthonormalBasis d ℝ V) (τ : ℝ) (f : V → ℝ) : V →L[ℝ] ℝ :=
  ∑ i, (f (τ • e i) / τ) • innerSL ℝ (e i)

theorem interp_apply (e : OrthonormalBasis d ℝ V) (τ : ℝ) (f : V → ℝ) (x : V) :
    interp e τ f x = ∑ i, (⟪e i,x⟫ / τ) * f (τ • e i) := by
  rw [interp, _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (f (τ • e i) / τ)*⟪e i,x⟫ = _
  ring

theorem coord_bound (e : OrthonormalBasis d ℝ V) (hτ : 0 < τ) (hx : ‖x‖ ≤ τ) (i : d) :
    |⟪e i,x⟫ / τ| ≤ 1 := by
  rw [abs_div,abs_of_pos hτ,div_le_iff₀ hτ,one_mul]
  exact (abs_real_inner_le_norm (e i) x).trans (by simpa [e.orthonormal.norm_eq_one i] using hx)

theorem axis_bound (e : OrthonormalBasis d ℝ V) (hτ : 0 < τ) (i : d) :
    ‖τ • e i‖ ≤ τ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hτ,e.orthonormal.norm_eq_one,mul_one]

theorem AlmostLinear.approx (e : OrthonormalBasis d ℝ V) (hτ : 0 < τ) (h : AlmostLinear f τ δ)
    (hx : ‖x‖ ≤ τ) :
    |f x - interp e τ f x| ≤ 3 * Fintype.card d * δ := by
  let a := fun i ↦ ⟪e i,x⟫ • e i
  let b := fun i ↦ (⟪e i,x⟫ / τ) * f (τ • e i)
  have hp (s : Finset d) : ‖∑ i ∈ s, a i‖ ≤ τ := (partial_norm e x s).trans hx
  have aux (s : Finset d) :
      |f (∑ i ∈ s, a i) - ∑ i ∈ s, b i| ≤ 3 * s.card * δ := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [h.zero]
    | @insert i s hi ih =>
      have h1 := h.ray (axis_bound e hτ i) (coord_bound e hτ hx i)
      rw [smul_smul,div_mul_cancel₀ _ hτ.ne'] at h1
      change |f (a i) - b i| ≤ δ at h1
      have h2 := h.sum_two (by simpa using hp {i} : ‖a i‖ ≤ τ) (hp s)
      rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,
        Nat.cast_one]
      exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp ih,abs_le.mp h1,abs_le.mp h2])
  have he : (∑ i, a i) = x := by
    simpa [a,e.repr_apply_apply] using e.sum_repr x
  rw [interp_apply]
  simpa only [he,Finset.card_univ] using aux Finset.univ

end Oscillation

end MAKH.Perron
