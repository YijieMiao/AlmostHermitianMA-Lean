module

public import DiniEndpoint.ABDyadic
public import DiniEndpoint.ABEffective

@[expose] public section

/-! Further estimates at consecutive elliptic scales. The change of variables
uses monotonicity of the substitution, so jumps in the modulus are allowed. -/

open Filter Set Topology MeasureTheory Bundle Manifold
open scoped Manifold

noncomputable section

namespace MAKH.ABScaleFacts

open MAKH.ABDyadic MAKH.ABEffective

variable {ω : ℝ → ℝ} {R D T r t : ℝ}

/-- Change variables by t = s² on the full interval including zero. -/
theorem sqrt_integral (ω : ℝ → ℝ) (hT : 0 ≤ T) :
    (∫ t in Ioc 0 T, ω (√t) / t) = 2 * ∫ s in Ioc 0 (√T), ω s / s := by
  have hp := Real.sqrt_nonneg T
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := √T) (f := fun s => s^2) (f' := fun s => 2*s)
    (g := fun t => ω (√t) / t) (by fun_prop)
    (fun x _ => by simpa using hasDerivAt_pow 2 x)
    (fun x hx => mul_nonneg zero_le_two
      (by simpa [min_eq_left hp] using hx.1.le))
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),Real.sq_sqrt hT,intervalIntegral.integral_of_le hp,
    intervalIntegral.integral_of_le hT] at h
  rw [← h,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  simp only [Function.comp_apply,Real.sqrt_sq hs.1.le]
  have hs' := hs.1.ne'
  field_simp

/-- Exact integral of the cost in the bound for the scale sum. -/
theorem mu_integral (hR : 0 < R) (hT : T ∈ Ioc 0 (R^2))
    (hm : MonotoneOn ω (Ioc 0 R)) (hn : ∀ s ∈ Ioc 0 R, 0 ≤ ω s)
    (hd : DiniAt ω R 1) :
    (∫ t in Ioc 0 T, mu ω t / t) =
      2 * (∫ s in Ioc 0 (√T), ω s / s) + 4 * T^(1/4:ℝ) := by
  have hi := (dini_one.mp (mu_dini hR hm hn hd)).mono_set (Ioc_subset_Ioc_right hT.2)
  obtain ⟨ha,hb⟩ := power_dini zero_le_one hT.1 (by norm_num : (0:ℝ)<1/4) zero_lt_one
  simp only [one_mul,Real.rpow_one,mul_one] at ha hb
  have hc : IntegrableOn (fun t => ω (√t)/t) (Ioc 0 T) := by
    refine IntegrableOn.congr_fun (hi.sub ha) ?_ measurableSet_Ioc
    intro x _
    simp [mu,add_div]
  simp only [mu,add_div]
  rw [integral_add hc ha,sqrt_integral ω hT.1.le,hb]
  ring

/-- The square-root comparison cost and the endpoint smallness required
for the gradient estimate. Both bounds hold at every intermediate time. -/
theorem scale_small (hR : 0 < R) (hD : 0 < D) (hm : MonotoneOn ω (Ioc 0 R))
    (hn : ∀ s ∈ Ioc 0 R, 0 ≤ ω s) (hd : DiniAt ω R 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ Ioc 0 (D*r),
      √(t * mu ω t / r) < ε ∧
      √(t * mu ω t / r) ≤ mu ω t + (t * mu ω t / r)^(1/3:ℝ) := by
  have hscale : Tendsto (fun r : ℝ => D*r) (𝓝[>] 0) (𝓝[>] 0) := by
    have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.const_mul D,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos hD hr
  have hμ := dini_limit_zero (by positivity : 0 < R^2) (mu_mono hR hm)
    (fun _ h => (mu_pos hR hn h).le) (dini_one.mp (mu_dini hR hm hn hd))
  have hv : Tendsto (fun r : ℝ => D * mu ω (D*r)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using (hμ.comp hscale).const_mul D
  have ht := hv.eventually (gt_mem_nhds (by positivity : 0 < min 1 (ε^2)))
  filter_upwards [self_mem_nhdsWithin, hscale.eventually (Ioc_mem_nhdsGT
    (by positivity : 0 < R^2)), ht] with r hr hr' htop t ht
  have hp : 0 < r := hr
  have ht' : t ∈ Ioc 0 (R^2) := ⟨ht.1,ht.2.trans hr'.2⟩
  have hpos := mu_pos hR hn ht'
  have hsmall : t * mu ω t / r < min 1 (ε^2) := by
    refine lt_of_le_of_lt ((div_le_iff₀ hp).mpr ?_) htop
    rw [mul_right_comm D]
    exact mul_le_mul ht.2 (mu_mono hR hm ht' hr' ht.2) hpos.le hr'.1.le
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hsmall
  refine ⟨(Real.sqrt_lt (div_pos (mul_pos ht.1 hpos) hp).le hε.le).mpr hb,?_⟩
  rw [Real.sqrt_eq_rpow]
  exact (Real.rpow_le_rpow_of_exponent_ge (div_pos (mul_pos ht.1 hpos) hp)
    ha.le (by norm_num : (1/3:ℝ) ≤ 1/2)).trans (le_add_of_nonneg_left hpos.le)

section Oscillation

variable {X ι : Type*} [MetricSpace X] {f : ι → X → ℝ} {s A : ℝ}

private theorem osc_spec (ha : 0 ≤ A)
    (h : ∀ i x y, dist x y ≤ s → |f i x - f i y| ≤ A) :
    0 ≤ oscillation f s ∧ ∀ i x y, dist x y ≤ s → |f i x - f i y| ≤ oscillation f s := by
  have hb : BddAbove (insert 0 {z : ℝ | ∃ i x y, dist x y ≤ s ∧ z = |f i x - f i y|}) := by
    refine ⟨A, ?_⟩
    rintro z (rfl | ⟨i,x,y,hxy,rfl⟩)
    · exact ha
    · exact h i x y hxy
  exact ⟨le_csSup hb (Set.mem_insert _ _),
    fun i x y hxy => le_csSup hb (.inr ⟨i,x,y,hxy,rfl⟩)⟩

theorem osc_subadd (h : CanSplit X) (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : 0 ≤ A)
    (hb : ∀ i x y, dist x y ≤ max s t → |f i x - f i y| ≤ A) :
    oscillation f (s+t) ≤ oscillation f s + oscillation f t := by
  obtain ⟨hs₀,hs₁⟩ := osc_spec (s := s) ha
    (fun i x y hl => hb i x y (hl.trans (le_max_left _ _)))
  obtain ⟨ht₀,ht₁⟩ := osc_spec (s := t) ha
    (fun i x y hl => hb i x y (hl.trans (le_max_right _ _)))
  refine csSup_le ⟨0,Set.mem_insert _ _⟩ ?_
  rintro z (rfl | ⟨i,x,y,hxy,rfl⟩)
  · exact add_nonneg hs₀ ht₀
  obtain ⟨z,hxz,hzy⟩ := h x y s t hs ht hxy
  exact (abs_sub_le (f i x) (f i z) (f i y)).trans
    (add_le_add (hs₁ i x z hxz) (ht₁ i z y hzy))

/-- The radius inflation in charts only costs a fixed integer factor. -/
theorem osc_scale (h : CanSplit X) (hs : 0 ≤ s) (ha : 0 ≤ A)
    (hb : ∀ i x y, dist x y ≤ s → |f i x - f i y| ≤ A) (C : ℝ) :
    oscillation f (C*s) ≤ (⌈C⌉₊:ℝ) * oscillation f s := by
  obtain ⟨hs₀,hs₁⟩ := osc_spec ha hb
  have hbound (N : ℕ) (i : ι) (x y : X) (hxy : dist x y ≤ N*s) :
      |f i x - f i y| ≤ N * oscillation f s := by
    induction N generalizing x with
    | zero =>
      simp only [Nat.cast_zero,zero_mul] at hxy ⊢
      simp [dist_le_zero.mp hxy]
    | succ N ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm] at hxy ⊢
      obtain ⟨z,hxz,hzy⟩ := h x y s (N*s) hs (mul_nonneg (Nat.cast_nonneg _) hs) hxy
      exact (abs_sub_le (f i x) (f i z) (f i y)).trans (add_le_add (hs₁ i x z hxz) (ih z hzy))
  refine csSup_le ⟨0,Set.mem_insert _ _⟩ ?_
  rintro z (rfl | ⟨i,x,y,hxy,rfl⟩)
  · exact mul_nonneg (Nat.cast_nonneg _) hs₀
  exact hbound _ i x y (hxy.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hs))

end Oscillation

section Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {ι : Type*} {Ω : ℝ → ℝ} {F : ι → M → ℝ} {G : M → ℝ} {C : ℝ}

include I in
/-- All three oscillation estimates for the actual log densities on a
compact Riemannian manifold, with arbitrary member-dependent constants. -/
theorem log_scales (hC : 0 ≤ C) (hn : 0 ≤ Ω R) (hF : ∀ i, IsDataModulus (F i) Ω R)
    (hG : ∀ x y, |G x - G y| ≤ C * dist x y) (b : ι → ℝ)
    {s : ℝ} (hs : s ∈ Icc 0 R) :
    let w := oscillation (logs F b G)
    (∀ t ∈ Icc 0 R, w (s+t) ≤ w s + w t) ∧
    (∀ L : ℝ, w (L*s) ≤ (⌈L⌉₊:ℝ) * w s) ∧
    (∀ t ∈ Icc 0 (R^2), mu w (2*t) ≤ 2 * mu w t) := by
  have hR := hs.1.trans hs.2
  have ha := add_nonneg hn (mul_nonneg hC hR)
  have hb (i : ι) (x y : M) (h : dist x y ≤ R) :
      |logs F b G i x - logs F b G i y| ≤ Ω R + C*R := by
    obtain ⟨_,_,_,hm,_,_,hf⟩ := hF i
    dsimp only [logs]
    rw [sub_sub_sub_comm,add_sub_add_right_eq_sub]
    exact (abs_sub _ _).trans
      (add_le_add ((hf x y h).trans (hm ⟨dist_nonneg,h⟩ ⟨hR,le_rfl⟩ h))
        ((hG x y).trans (mul_le_mul_of_nonneg_left h hC)))
  exact ⟨fun _ ht => osc_subadd (riemannian_split I) hs.1 ht.1 ha
      (fun i x y h => hb i x y (h.trans (max_le hs.2 ht.2))),
    osc_scale (riemannian_split I) hs.1 ha (fun i x y h => hb i x y (h.trans hs.2)),
    fun _ ht => mu_double ht.1 ha
      (fun i x y h => hb i x y (h.trans (Real.sqrt_le_iff.mpr ⟨hR,ht.2⟩)))
      (fun x y _ => riemannian_midpoint I x y)⟩

end Riemannian

section Resolvent

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {u v w R₀ f ℓ : X → ℝ} {A B : ℝ}

/-- The maximum principle step for a resolvent. The inputs on the operator
are only its order at extrema of v-u, and the resolvent equation itself. -/
theorem one_step (ht : 0 < t) (hc : Continuous (fun x => v x - u x))
    (hmax : ∀ x, IsMaxOn (fun y => v y - u y) univ x → ℓ x ≤ R₀ x)
    (hmin : ∀ x, IsMinOn (fun y => v y - u y) univ x → R₀ x ≤ ℓ x)
    (heq : ∀ x, ℓ x = f x + (v x - w x) / t)
    (hf : ∀ x, |f x - R₀ x| ≤ B) (hw : ∀ x, |w x - u x| ≤ A) (x : X) :
    |v x - u x| ≤ A + t*B := by
  have hne : (univ : Set X).Nonempty := ⟨x,mem_univ _⟩
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn hne hc.continuousOn
  obtain ⟨q,_,hq⟩ := isCompact_univ.exists_isMinOn hne hc.continuousOn
  have ha := hmax p hp
  have hb := hmin q hq
  rw [heq] at ha hb
  have h1 := (div_le_iff₀ ht).mp
    (show (v p-w p)/t ≤ B by linarith [(abs_le.mp (hf p)).1])
  have h2 := (le_div_iff₀ ht).mp
    (show -B ≤ (v q-w q)/t by linarith [(abs_le.mp (hf q)).2])
  apply abs_le.mpr
  exact ⟨le_trans (by linarith [(abs_le.mp (hw q)).1] : -(A+t*B) ≤ v q - u q)
    (hq (mem_univ x)),le_trans (hp (mem_univ x))
    (by linarith [(abs_le.mp (hw p)).2] : v p-u p ≤ A+t*B)⟩

theorem density_error (ht : 0 < t) (hc : Continuous (fun x => v x - u x))
    (hmax : ∀ x, IsMaxOn (fun y => v y - u y) univ x → ℓ x ≤ R₀ x)
    (hmin : ∀ x, IsMinOn (fun y => v y - u y) univ x → R₀ x ≤ ℓ x)
    (heq : ∀ x, ℓ x = f x + (v x - w x) / t)
    (hf : ∀ x, |f x - R₀ x| ≤ B) (hw : ∀ x, |w x - u x| ≤ 2*t*B) (x : X) :
    |v x - u x| ≤ 3*t*B ∧ |v x - w x| ≤ 5*t*B ∧ |ℓ x - R₀ x| ≤ 6*B := by
  have ha := one_step ht hc hmax hmin heq hf hw x
  have hb : |v x - w x| ≤ 5*t*B := by
    have hi := abs_sub_le (v x) (u x) (w x)
    rw [abs_sub_comm (u x)] at hi
    linarith [hw x]
  refine ⟨by linarith,hb,?_⟩
  have hdiv : |(v x - w x) / t| ≤ 5*B := by
    rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]
    linarith
  rw [heq,add_sub_right_comm]
  exact (abs_add_le _ _).trans ((add_le_add (hf x) hdiv).trans_eq (by ring))

/-- Uniform endpoint estimate along the dyadic elliptic sequence. The first
time is arbitrary and no upper bound on the length N is used. -/
theorem endpoint_bound {N : ℕ} {τ : ℕ → ℝ} {V L g : ℕ → X → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hR : 0 < R) (hm : MonotoneOn ω (Ioc 0 R))
    (hn : ∀ t ∈ Ioc 0 R, 0 ≤ ω t)
    (hr : ∀ j ≤ N, τ j ∈ Ioc 0 (R^2)) (hτ : ∀ j < N, τ (j+1) = 2 * τ j)
    (hc : ∀ j ≤ N, Continuous (V j))
    (hmax : ∀ j < N, ∀ x,
      IsMaxOn (fun y => V (j+1) y - V 0 y) univ x → L j x ≤ R₀ x)
    (hmin : ∀ j < N, ∀ x,
      IsMinOn (fun y => V (j+1) y - V 0 y) univ x → R₀ x ≤ L j x)
    (heq : ∀ j < N, ∀ x, L j x = g j x + (V (j+1) x - V j x) / τ (j+1))
    (hf : ∀ j < N, ∀ x, |g j x - R₀ x| ≤ C * mu ω (τ (j+1))) :
    ∀ j ≤ N, ∀ x, |V j x - V 0 x| ≤ 2*C*τ j*mu ω (τ j) := by
  intro j
  induction j with
  | zero =>
    intro hj x
    rw [sub_self,abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC) (hr _ hj).1.le)
      (mu_pos hR hn (hr _ hj)).le
  | succ j ih =>
    intro hj x
    have hlt : j < N := hj
    have ht := hr j hlt.le
    have ht' := hr _ hj
    have hle : τ j ≤ τ (j+1) := by rw [hτ j hlt]; linarith [ht.1]
    have hμ := mu_mono hR hm ht ht' hle
    have hprev (y : X) : |V j y - V 0 y| ≤ τ (j+1) * (C * mu ω (τ (j+1))) := by
      refine (ih hlt.le y).trans ?_
      refine (mul_le_mul_of_nonneg_left hμ
        (mul_nonneg (mul_nonneg zero_le_two hC) ht.1.le)).trans_eq ?_
      rw [hτ j hlt]
      ring
    have hv := one_step ht'.1 ((hc _ hj).sub (hc 0 (Nat.zero_le _)))
      (hmax j hlt) (hmin j hlt) (heq j hlt) (hf j hlt) hprev x
    exact hv.trans_eq (by ring)

end Resolvent

section Interpolation

/-- The scale r = (1+G²)/K vanishes if K diverges. Here G is the gradient
bound of the individual potential and ν the common modulus of the potentials.
We use only the interpolation inequality and the trace lower bound combined
in the last hypothesis. In particular, no uniform gradient bound is assumed. -/
theorem scale_vanish {K G : ℕ → ℝ} {ν : ℝ → ℝ} {C S : ℝ}
    (hC : 0 < C) (hS : 0 < S) (hν : Tendsto ν (𝓝[>] 0) (𝓝 0))
    (hK : Tendsto K atTop atTop) (hG : ∀ j, 0 ≤ G j)
    (hi : ∀ j, ∀ s ∈ Ioc 0 S, G j ≤ ν s / s + C * s * (K j + G j)) :
    Tendsto (fun j => (1 + G j ^ 2) / K j) atTop (𝓝 0) := by
  let z := fun j => (√(K j))⁻¹
  have hz : Tendsto z atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hK)
  have hp := hK.eventually (eventually_gt_atTop 0)
  have hm : Tendsto (fun j => G j * z j) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro a ha
      exact Eventually.of_forall fun j => ha.trans_le (mul_nonneg (hG j)
        (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    intro ε hε
    let d := ε / (4*C)
    have hd : 0 < d := by unfold d; positivity
    have hdc : C*d = ε/4 := by unfold d; field_simp
    have hs : Tendsto (fun j => d*z j) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hz.const_mul d,?_⟩
      filter_upwards [hp] with j hj
      exact mul_pos hd (inv_pos.mpr (Real.sqrt_pos.mpr hj))
    have hsmall : Tendsto (fun j => ν (d*z j) / d) atTop (𝓝 0) := by
      simpa only [Function.comp_def,zero_div] using (hν.comp hs).div_const d
    have hcoef : Tendsto (fun j => C*d*z j) atTop (𝓝 0) := by
      simpa using hz.const_mul (C*d)
    filter_upwards [hp,hs.eventually (Ioc_mem_nhdsGT hS),
      hsmall.eventually (gt_mem_nhds (by positivity : 0 < ε/4)),
      hcoef.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with j hj hs' h1 h2
    have hz' : 0 < z j := inv_pos.mpr (Real.sqrt_pos.mpr hj)
    have hnorm : (z j)^2 * K j = 1 := by
      unfold z
      rw [inv_pow,Real.sq_sqrt hj.le,inv_mul_cancel₀ hj.ne']
    have hbound : G j * z j ≤ ν (d*z j) / d + C*d + C*d*z j * (G j*z j) := by
      refine (mul_le_mul_of_nonneg_right (hi j _ hs') hz'.le).trans_eq ?_
      rw [add_mul,show ν (d*z j) / (d*z j) * z j = ν (d*z j) / d by field_simp]
      linear_combination C*d*hnorm
    have h3 := mul_le_mul_of_nonneg_right h2.le (mul_nonneg (hG j) hz'.le)
    linarith
  have hlim : Tendsto (fun j => (K j)⁻¹ + G j*z j * (G j*z j)) atTop (𝓝 0) := by
    simpa using hK.inv_tendsto_atTop.add (hm.mul hm)
  refine hlim.congr' ?_
  filter_upwards [hp] with j hj
  dsimp only [z]
  rw [← sq,mul_pow,inv_pow,Real.sq_sqrt hj.le,div_eq_mul_inv]
  ring

end Interpolation

/-- For a blowing-up sequence, the dyadic error sums tend to zero uniformly
in the number of steps. The data modulus only enters through ordinary Dini.
The constants b and the length of each elliptic chain may vary freely. -/
theorem vanishing_sums {X : Type*} [MetricSpace X] {F : ℕ → X → ℝ}
    {b : ℕ → ℝ} {G₀ : X → ℝ} {Ω ν : ℝ → ℝ} {K G : ℕ → ℝ} {C S L : ℝ}
    (hD : 0 < D) (hd : DiniAt Ω R 1) (hF : ∀ i, IsDataModulus (F i) Ω R)
    (hL : 0 ≤ L) (hG₀ : ∀ x y, |G₀ x - G₀ y| ≤ L * dist x y)
    (hC : 0 < C) (hS : 0 < S) (hν : Tendsto ν (𝓝[>] 0) (𝓝 0))
    (hK : Tendsto K atTop atTop) (hG : ∀ j, 0 ≤ G j)
    (hi : ∀ j, ∀ s ∈ Ioc 0 S, G j ≤ ν s / s + C * s * (K j + G j))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ N : ℕ,
      (∑ i ∈ Finset.range N, beta (oscillation (logs F b G₀)) D ((1+G j^2)/K j) N i) < ε := by
  have ht : Tendsto (fun j => (1 + G j ^ 2) / K j) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨scale_vanish hC hS hν hK hG hi, ?_⟩
    filter_upwards [hK.eventually (eventually_gt_atTop 0)] with j hj
    exact div_pos (by positivity) hj
  obtain ⟨hR,_,hn,hm,_⟩ := hF 0
  exact ht.eventually (family_sum_small hR hD hL hm hn hd hF hG₀ b hε)


end MAKH.ABScaleFacts
