module

public import MAKH.BTApproxKernel
public import MAKH.ViscUpperTilt


@[expose] public section
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {J : E →L[ℝ] E} {x : E} {u f : E → ℝ} {t : ℝ}



attribute [local instance] jetNorm jetSpace

/-- The upward tilt compensates for any loss of semipositivity during
mollification, including at the boundary of the ball. -/
theorem tilt_compensation (z : E) (c : ℝ)
    (hf : ContDiffAt ℝ ∞ f x) (hp : ∀ X, 0 ≤ Jet.d2 u x X X + Jet.d2 u x (J X) (J X))
    (hd : ‖Jet.d2 f x - Jet.d2 u x‖ ≤ t) (X : E) :
    0 ≤ Jet.d2 (tilted f z t c) x X X + Jet.d2 (tilted f z t c) x (J X) (J X) := by
  have ht := (norm_nonneg (Jet.d2 f x - Jet.d2 u x)).trans hd
  have hh (Y : E) : Jet.d2 u x Y Y ≤ Jet.d2 (tilted f z t c) x Y Y := by
    have he : fderiv ℝ (tilted f z t c) = fderiv ℝ (f - Perron.quad z (-t)) :=
      funext fun _ => fderiv_add_const c
    have hq : Jet.d2 (tilted f z t c) x = Jet.d2 (f - Perron.quad z (-t)) x := by
      rw [Jet.d2,he]
      rfl
    have hh := (Jet.d2 f x - Jet.d2 u x).le_opNorm₂ Y Y
    have h' : |Jet.d2 f x Y Y - Jet.d2 u x Y Y| ≤ t*‖Y‖*‖Y‖ := by
      rw [← Real.norm_eq_abs]
      exact hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) (norm_nonneg _))
    rw [hq,ViscInterior.d2_sub (hf.of_le (by simp)) (Perron.quad_smooth z (-t)).contDiffAt,
      ViscInterior.d2_quad]
    linarith only [(abs_le.mp h').1,mul_nonneg ht (sq_nonneg ‖Y‖)]
  exact (hp X).trans (add_le_add (hh X) (hh (J X)))

/-- Full bilinear Hessian of the tilted approximation. -/
theorem tilted_d2 (z : E) (c : ℝ) (t : ℝ) (hf : ContDiffAt ℝ 2 f x) :
    Jet.d2 (tilted f z t c) x =
      Jet.d2 f x - (2 * (-t)) • (Strong.metricTensor (E:=E)) := by
  have he : fderiv ℝ (tilted f z t c) = fderiv ℝ (f - Perron.quad z (-t)) :=
    funext fun _ => fderiv_add_const c
  have h := Frozen.remainder_hessian (s:=1) one_pos f (Perron.quad z (-t)) x
    (by simpa using hf) (Perron.quad_smooth z (-t)).contDiffAt
  simp only [one_smul,one_pow,div_one] at h
  let A : E →L[ℝ] E →L[ℝ] ℝ := (2 * (-t)) • Strong.metricTensor
  have hs (V W) : A V W = A W V := by
    change (2 * (-t)) * inner ℝ V W = (2 * (-t)) * inner ℝ W V
    rw [real_inner_comm]
  have hq : Perron.quad z (-t) = Jet.poly z 0 0 A := by
    funext y
    simp only [Perron.quad,Jet.poly,zero_apply,zero_add]
    change _ = 2*(-t)*inner ℝ (y-z) (y-z) / 2
    rw [real_inner_self_eq_norm_sq]
    ring
  change Jet.d2 (f - Perron.quad z (-t)) x = _ at h
  have he' : Jet.d2 (tilted f z t c) x = Jet.d2 (f - Perron.quad z (-t)) x := by
    rw [Jet.d2,he]
    rfl
  rw [he',h,hq,Jet.poly_hessian _ _ _ _ hs]
  rfl

variable [FiniteDimensional ℝ E] {z : E} {R : ℝ}

/-- A dyadic choice of errors and vertical shifts gives an actual
decreasing sequence with uniform Hessian convergence, without requiring
strict plurisubharmonicity of the target. -/
theorem c2_sequence (hR : 0 < R)
    (hu : ∀ y ∈ closedBall z R, ContDiffAt ℝ 2 u y)
    (hp : ∀ y ∈ closedBall z R, ∀ X, 0 ≤ Jet.d2 u y X X + Jet.d2 u y (J X) (J X)) :
    ∃ w : ℕ → E → ℝ, DecreasesTo J z R u w ∧
      (∀ y ∈ closedBall z R, Tendsto (fun k => Jet.d2 (w k) y) atTop (𝓝 (Jet.d2 u y))) ∧
      ∃ C : ℝ, ∀ k, ∀ y ∈ closedBall z R, ‖Jet.d2 (w k) y‖ ≤ C := by
  borelize E
  let ε := fun k : ℕ => (1/2:ℝ)^k
  have he (k : ℕ) : 0 < ε k := by unfold ε; positivity
  have ht : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose f hf ha using fun k => approximate_hessian hR hu (he k)
  let w := fun k => tilted (f k) z (ε k) (3 * ε k)
  have hw (k) (y) : w k y = f k y + ε k * dist y z^2 + 3*ε k :=
    tilted_apply _ _ _ _ _
  let G : E →L[ℝ] E →L[ℝ] ℝ := Strong.metricTensor
  have hd (k) (y) : Jet.d2 (w k) y = Jet.d2 (f k) y - (2 * (-ε k)) • G :=
    tilted_d2 z _ _ ((hf k).contDiffAt.of_le (by simp))
  refine ⟨w,⟨?_,?_,?_⟩,?_,?_⟩
  · intro k y hy
    exact ⟨smooth_tilted z _ _ (hf k).contDiffAt,
      tilt_compensation z _ (hf k).contDiffAt (hp y hy) (ha k y hy).2⟩
  · intro y hy
    apply antitone_nat_of_succ_le
    intro k
    change w (k+1) y ≤ w k y
    rw [hw,hw]
    have h' := (abs_le.mp (ha (k+1) y hy).1).2
    have hs : ε (k+1) = ε k / 2 := by unfold ε; rw [pow_succ];ring
    rw [hs] at h' ⊢
    linarith only [h',(abs_le.mp (ha k y hy).1).1,mul_nonneg (he k).le (sq_nonneg (dist y z))]
  · intro y hy
    have ht' : Tendsto (fun k => f k y) atTop (𝓝 (u y)) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
        (fun k => by simpa only [Real.dist_eq] using (ha k y hy).1) ht)
    simp_rw [hw]
    simpa using (ht'.add (ht.mul_const (dist y z^2))).add (ht.const_mul 3)
  · intro y hy
    have ht' : Tendsto (fun k => Jet.d2 (f k) y) atTop (𝓝 (Jet.d2 u y)) := by
      refine (tendsto_iff_dist_tendsto_zero (a:=Jet.d2 u y) (f:=fun k => Jet.d2 (f k) y)).mpr ?_
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) ht
      rw [dist_eq_norm]
      exact (ha k y hy).2
    simp_rw [hd]
    have h₀ : Jet.d2 u y - (2 * (-(0:ℝ))) • G = Jet.d2 u y := by
      rw [neg_zero,mul_zero,zero_smul,sub_zero]
    exact h₀ ▸ ht'.sub ((ht.neg.const_mul 2).smul_const G)
  · have hc : ContinuousOn (Jet.d2 u) (closedBall z R) :=
      fun y hy => (((hu y hy).fderiv_right (m:=1) le_rfl).fderiv_right (m:=0) le_rfl
        ).continuousAt.continuousWithinAt
    obtain ⟨B,hB⟩ := (isCompact_closedBall z R).exists_bound_of_continuousOn (f:=Jet.d2 u) hc
    refine ⟨1+B+2*‖G‖,fun k y hy => ?_⟩
    have hl : ε k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [hd]
    refine (norm_sub_le (Jet.d2 (f k) y) ((2 * (-ε k)) • G)).trans (add_le_add ?_ ?_)
    · exact (norm_le_norm_sub_add (Jet.d2 (f k) y) (Jet.d2 u y)).trans (add_le_add ((ha k y hy).2.trans hl) (hB y hy))
    · rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (he k),abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_right (by linarith only [hl]) (norm_nonneg _)

end MAKH.BT
