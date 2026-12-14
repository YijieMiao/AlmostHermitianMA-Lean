module

public import MAKH.TraceWindowCompact
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Estimates for the revised manuscript

These results supplement the geometric proofs. Each lemma states the scalar
or uniform bounds it uses. The family in the modulus lemma may be empty.
-/

@[expose] public section
open Filter Topology Set
namespace MAKH.Manuscript

/-- Lemma 2.1. The penalty is c times the squared radius and d is the
increase of w from the center to the point of contact. -/
theorem contact_radius {c r d : ℝ} (hc : 0 < c)
    (hl : c * r ^ 2 ≤ d) (hu : d ≤ c / 2 * r) : r ≤ 1 / 2 := by
  by_contra! hr
  have h : 0 < c * r * (r - 1/2) :=
    mul_pos (mul_pos hc (by linarith)) (by linarith)
  linarith

/-- Lemma 3.3. A loss of squared cost D cannot be positive with these
strictly separated slopes. The competitor may have zero cost. -/
theorem no_cost_loss {D E K m B C : ℝ} (hD : 0 ≤ D) (hK : 0 < K)
    (hm : K / 2 < m) (hB : 2*C < 1+B) (hC : 0 ≤ C)
    (hs : D / 2 ≤ E) (h : 2 * (1+B) * m * E ≤ C*K*D) : D = 0 := by
  by_contra hne
  have hd : 0 < D := lt_of_le_of_ne hD (Ne.symm hne)
  have hb : 0 < 1+B := by linarith
  have hm' : 0 < m := by linarith
  have ha := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * (1+B) * m by positivity)
  have hx := mul_lt_mul_of_pos_right hB (mul_pos hK hd)
  have hy := mul_lt_mul_of_pos_right hm (mul_pos hb hd)
  linarith

/-- Section 4.1. The radius must control the derivative on the cost
interval, including its endpoint at zero. -/
theorem flat_cost_slope {γ s : ℝ} (hg : 0 < γ)
    (hsmall : s ^ (γ/2) ≤ 1 / (2 + γ)) :
    HasDerivAt (fun t : ℝ => t - t ^ (1 + γ/2)) (1 - (1 + γ/2)*s^(γ/2)) s ∧
      1/2 ≤ 1 - (1 + γ/2)*s^(γ/2) ∧ 1/2 ≤ 1 - s^(γ/2) := by
  have hp : 0 < 2+γ := by linarith
  have hq := (le_div_iff₀ hp).mp hsmall
  refine ⟨?_, by linarith, ?_⟩
  · have h := Real.hasDerivAt_rpow_const
      (x := s) (p := 1 + γ/2) (Or.inr (by linarith))
    rw [show 1 + γ/2 - 1 = γ/2 by ring] at h
    exact (hasDerivAt_id' s).sub h
  · have : 1 / (2+γ) ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
    linarith

/-- The single choice of radius in the flat model controls every
admissible cost s, rather than just the maximizing cost. -/
theorem flat_radius {γ ρ B s : ℝ} (hg : 0 < γ) (hb : 0 ≤ B)
    (hr : 0 ≤ ρ) (hs : 0 ≤ s) (hu : s ≤ (1 + B)*ρ^2)
    (hsmall : (Real.sqrt (1+B)*ρ) ^ γ ≤ 1/(2+γ)) :
    HasDerivAt (fun t : ℝ => t - t ^ (1 + γ/2)) (1 - (1 + γ/2)*s^(γ/2)) s ∧
      1/2 ≤ 1 - (1 + γ/2)*s^(γ/2) ∧ 1/2 ≤ 1 - s^(γ/2) := by
  apply flat_cost_slope hg
  have hroot : Real.sqrt s ≤ Real.sqrt (1+B)*ρ := by
    refine (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1+B)]
    exact hu
  have ht := Real.rpow_le_rpow (Real.sqrt_nonneg s) hroot hg.le
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs, show 1 / 2 * γ = γ / 2 by ring] at ht
  exact ht.trans hsmall

/-- Section 4.5. Sum the mean square bounds for the 2n columns. -/
theorem column_sum {n : ℕ} (a : Fin (2*n) → ℝ) (c : ℝ)
    (h : ∀ i, a i ≤ c^2) : ∑ i, a i ≤ (2*n : ℝ) * c^2 := by
  calc
    ∑ i, a i ≤ ∑ _i : Fin (2*n), c^2 := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

/-- Section 5.3. Assemble a global, nondecreasing modulus of a uniformly
bounded equicontinuous family, including zero in the supremum. The conclusion
controls all pairs in K, without any convexity assumption or distance cutoff. -/
theorem common_modulus {ι X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    (K : Set X) (f : ι → X → Y) {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ i x, x ∈ K → ‖f i x‖ ≤ B)
    (he : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ i x, x ∈ K → ∀ y, y ∈ K → dist x y ≤ δ → ‖f i x - f i y‖ < ε) :
    ∃ m : ℝ → ℝ, Monotone m ∧ m 0 = 0 ∧ Tendsto m (𝓝[>] 0) (𝓝 0) ∧
      (∀ t, 0 ≤ m t ∧ m t ≤ 2 * B) ∧
      ∀ i x, x ∈ K → ∀ y, y ∈ K → ‖f i x - f i y‖ ≤ m (dist x y) := by
  let S := fun t : ℝ => insert (0 : ℝ)
    {z | ∃ i x y, x ∈ K ∧ y ∈ K ∧ dist x y ≤ t ∧ z = ‖f i x - f i y‖}
  have hmem (t) : (0 : ℝ) ∈ S t := Or.inl rfl
  have hne (t) : (S t).Nonempty := ⟨_, hmem t⟩
  have hbound (t) : 2 * B ∈ upperBounds (S t) := by
    rintro z (rfl | ⟨i,x,y,hx,hy,_,rfl⟩)
    · linarith
    · exact (norm_sub_le _ _).trans (by linarith [hu i x hx, hu i y hy])
  have hbd (t) : BddAbove (S t) := ⟨_, hbound t⟩
  let m := fun t => sSup (S t)
  have h0 (t) : 0 ≤ m t := le_csSup (hbd t) (hmem t)
  have hm : Monotone m := by
    intro u v huv
    apply csSup_le (hne u)
    intro z hz
    apply le_csSup (hbd v)
    rcases hz with heq | ⟨i,x,y,hx,hy,hxy,rfl⟩
    · exact Or.inl heq
    · exact Or.inr ⟨i,x,y,hx,hy,hxy.trans huv,rfl⟩
  refine ⟨m,hm,?_,?_,fun t => ⟨h0 t,csSup_le (hne t) (hbound t)⟩,?_⟩
  · apply le_antisymm _ (h0 0)
    apply csSup_le (hne 0)
    rintro z (rfl | ⟨i,x,y,hx,hy,hxy,rfl⟩)
    · exact le_rfl
    · have h : x = y := dist_le_zero.mp hxy
      simp [h]
  · refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := he (ε/2) (by linarith)
    have hδ' : m δ ≤ ε/2 := by
      apply csSup_le (hne δ)
      rintro z (rfl | ⟨i,x,y,hx,hy,hxy,rfl⟩)
      · linarith
      · exact (h i x hx y hy hxy).le
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 t)]
    exact (hm ht.2.le).trans_lt (by linarith)
  · intro i x hx y hy
    exact le_csSup (hbd _) (Or.inr ⟨i,x,y,hx,hy,le_rfl,rfl⟩)

/-- A finite cover supplies the common bound on the compact set. The
local input also carries a uniform radius for all members of the family. -/
theorem modulus_on_compact {ι X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    {K : Set X} (hK : IsCompact K) (f : ι → X → Y)
    (h : ∀ z ∈ K, ∃ U ∈ 𝓝 z, (∃ B : ℝ, ∀ i, ∀ x ∈ U, ‖f i x‖ ≤ B) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ i, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ δ → dist (f i x) (f i y) < ε) :
    ∃ m : ℝ → ℝ, Monotone m ∧ m 0 = 0 ∧ Tendsto m (𝓝[>] 0) (𝓝 0) ∧
      ∀ i, ∀ x ∈ K, ∀ y ∈ K, ‖f i x - f i y‖ ≤ m (dist x y) := by
  classical
  have hb (z : K) : ∃ U ∈ 𝓝 (z:X), ∃ B : ℝ, ∀ i, ∀ x ∈ U, ‖f i x‖ ≤ B := by
    obtain ⟨U,hU,H,_⟩ := h z z.2
    exact ⟨U,hU,H⟩
  choose U hU B hB using hb
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun z => interior (U z))
    (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hU ⟨x,hx⟩)⟩)
  obtain ⟨C,hC⟩ := (Set.finite_range (fun z : s => B z.val)).bddAbove
  have hu (i : ι) (x : X) (hx : x ∈ K) : ‖f i x‖ ≤ max 0 C := by
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hs hx)
    have : B z ≤ C := hC ⟨⟨z,hz⟩,rfl⟩
    exact (hB z i x (interior_subset hxz)).trans (this.trans (le_max_right _ _))
  have he := Frozen.uniform_on_compact K hK f (by
    intro z hz
    obtain ⟨U,hU,_,hv⟩ := h z hz
    exact ⟨U,hU,hv⟩)
  obtain ⟨m,hm,h0,ht,_,hp⟩ := common_modulus K f (le_max_left 0 C) hu (by
    intro ε hε
    obtain ⟨δ,hδ,hv⟩ := he ε hε
    refine ⟨δ,hδ,?_⟩
    intro i x hx y hy hxy
    exact (dist_eq_norm _ _).symm.trans_lt (hv i x hx y hy hxy))
  exact ⟨m,hm,h0,ht,hp⟩

/-- Corollary 6.3. For zero-mean u the potential v = u - sup u has mean
-sup u. The estimate on m uses that the reference measure has mass one. -/
theorem recover_mean {u v s m C : ℝ} (hv : v = u - s) (hm : m = -s)
    (hb : |v| ≤ C) (ha : |m| ≤ C) : u = v - m ∧ |u| ≤ 2*C := by
  have h : u = v - m := by linarith
  exact ⟨h, by rw [h]; exact (abs_sub _ _).trans (by linarith)⟩

end MAKH.Manuscript
