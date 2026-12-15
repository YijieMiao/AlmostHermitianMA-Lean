module

public import DiniEndpoint.ABTheorems

/-! Section 8.1. Sharp scale factors for the increments and their derivatives. -/
@[expose] public section
noncomputable section
open Set Metric
open scoped ContDiff

namespace MAKH.ABSharp
set_option maxHeartbeats 1200000
variable {s δ : ℝ} {n : ℕ} {R ε : ℝ} {Ω : ℝ → ℝ}

private theorem rpow_step (hs : 0 < s) (hd : 0 ≤ δ) {a : ℝ} (ha : a ≤ 1) :
    |(s+δ)^a - s^a| ≤ |a| * δ * s^(a-1) := by
  rcases hd.eq_or_lt with h | h
  · subst δ
    simp
  have hp : s < s+δ := lt_add_of_pos_right _ h
  have hder (x : ℝ) (hx : s ≤ x) :=
    Real.hasDerivAt_rpow_const (p:=a) (.inl (hs.trans_le hx).ne')
  obtain ⟨x,hx,hq⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y^a)
    (fun y => a * y^(a-1)) hp
    (fun y hy => (hder y hy.1).continuousAt.continuousWithinAt)
    (fun y hy => hder y hy.1.le)
  rw [add_sub_cancel_left] at hq
  have he := (eq_div_iff h.ne').mp hq
  rw [← he,abs_mul,abs_mul,abs_of_pos h,abs_of_nonneg
    (Real.rpow_nonneg (hs.trans hx.1).le _),mul_right_comm]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hs hx.1.le (sub_nonpos.mpr ha)) (by positivity)

theorem sharp_dilation_steps (hn : 0 < n) (hs : 1 ≤ s) (hd : 0 ≤ δ) :
    |(s+δ)^(1-1/(n:ℝ)) - s^(1-1/(n:ℝ))| ≤ (1-1/(n:ℝ))*δ*s^(-1/(n:ℝ)) ∧
    |(s+δ)^(-1/(n:ℝ)) - s^(-1/(n:ℝ))| ≤ (1/(n:ℝ))*δ*s^(-1-1/(n:ℝ)) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 ≤ 1/(n:ℝ) := by positivity
  have hu := (div_le_one (show (0:ℝ) < n by positivity)).mpr hn'
  have ha := rpow_step (zero_lt_one.trans_le hs) hd (sub_le_self 1 ht)
  have hb := rpow_step (zero_lt_one.trans_le hs) hd
    (show -1/(n:ℝ) ≤ 1 by rw [neg_div]; linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hu),show 1-1/(n:ℝ)-1 = -1/(n:ℝ) by ring] at ha
  rw [abs_of_nonpos (show -1/(n:ℝ) ≤ 0 by rw [neg_div]; linarith),
    show -(-1/(n:ℝ)) = 1/(n:ℝ) by ring,
    show -1/(n:ℝ)-1 = -1-1/(n:ℝ) by ring] at hb
  exact ⟨ha,hb⟩

theorem mass_increment_bounds (hn : 0 < n)
    (hd : ∀ i, ε * Ω (radius R i) ∈ Icc 0 1) (i : ℕ) :
    let a := ε * Ω (radius R i) * (mass Ω R ε i)^(-1/(n:ℝ))
    |stretch n Ω R ε (i+1) - stretch n Ω R ε i| ≤ a ∧
    |shrink n Ω R ε (i+1) - shrink n Ω R ε i| ≤ a := by
  intro a
  have h := (mass_interval hd i).1
  have hm : mass Ω R ε (i+1) = mass Ω R ε i + ε * Ω (radius R i) := by
    simp only [mass,Finset.sum_range_succ,mul_add,add_assoc]
  have hu := (div_le_one (show (0:ℝ) < n by positivity)).mpr
    (show (1:ℝ) ≤ n by exact_mod_cast hn)
  obtain ⟨hl,ht⟩ := sharp_dilation_steps hn h (hd i).1
  unfold stretch shrink
  rw [hm]
  have hs := (hd i).1
  have h0 := zero_lt_one.trans_le h
  constructor
  · exact hl.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left hs (sub_le_self _ (by positivity))) (by positivity))
  · exact ht.trans (mul_le_mul (mul_le_of_le_one_left hs hu)
      (Real.rpow_le_rpow_of_exponent_le h (by rw [neg_div]; linarith)) (by positivity) hs)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E} {A : E →L[ℝ] E →L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] in
private theorem scaled_profile (f : E → ℝ) (k : ℕ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ), 0 < r → ∀ (a : ℝ) (x : E),
      ‖iteratedFDeriv ℝ k ((r^2*a) • (fun z => f (r⁻¹ • z))) x‖ ≤
        C * (r^2 * (r⁻¹)^k) * |a| := by
  have h : ContDiff ℝ k f := hf.of_le (by simp)
  obtain ⟨C,hC⟩ := (hc.iteratedFDeriv (𝕜:=ℝ) k).exists_bound_of_continuous
    (h.continuous_iteratedFDeriv le_rfl)
  refine ⟨C,(norm_nonneg _).trans (hC 0),?_⟩
  intro r hr a x
  have hg : ContDiff ℝ k (fun z => f (r⁻¹ • z)) := by fun_prop
  rw [iteratedFDeriv_const_smul_apply (hg.contDiffAt),iteratedFDeriv_comp_const_smul _ h,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (sq_nonneg _),abs_of_pos (by positivity : 0 < (r⁻¹)^k)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC _) (by positivity))
    (by positivity)).trans_eq ?_
  ring

/-- For every fixed k, in particular k=0,1,2,3, the constant is chosen
before the modulus, the cutoff radius and the summation index. -/
theorem Plane.sharp_cutoff_jets (d : Plane J A) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 0 < n → ∀ {R ε : ℝ} {Ω : ℝ → ℝ}, 0 < R →
      (∀ i, ε * Ω (radius R i) ∈ Icc 0 1) → ∀ (i : ℕ) (x : E),
      let Q := d.model (stretch n Ω R ε) (shrink n Ω R ε)
      let r := radius R i
      ‖iteratedFDeriv ℝ k (bumpTerm R Q i) x‖ ≤
        C * (r^2 * (r⁻¹)^k) * (ε*Ω r * (mass Ω R ε i)^(-1/(n:ℝ))) := by
  have hu : ContDiff ℝ ∞ (unitBump E : E → ℝ) := (unitBump E).contDiff
  have h1 : ContDiff ℝ ∞ d.mainProfile := by unfold Plane.mainProfile Plane.proj; fun_prop
  have h2 : ContDiff ℝ ∞ d.restProfile := by unfold Plane.restProfile Plane.proj; fun_prop
  obtain ⟨C,hC,hb⟩ := scaled_profile _ k h1
    ((unitBump E).hasCompactSupport.mul_right (f':=fun X => d.γ * d.proj X))
  obtain ⟨D,hD,he⟩ := scaled_profile _ k h2
    ((unitBump E).hasCompactSupport.mul_right
      (f':=fun X => A X (J X) / 2 - d.γ * d.proj X))
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro n hn R ε Ω hR hd i x Q r
  have hr : 0 < r := radius_pos hR i
  let L := stretch n Ω R ε
  let T := shrink n Ω R ε
  let a := L (i+1) - L i
  let b := T (i+1) - T i
  let f : E → ℝ := (r^2*a) • (fun z => d.mainProfile (r⁻¹ • z))
  let g : E → ℝ := (r^2*b) • (fun z => d.restProfile (r⁻¹ • z))
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hid : bumpTerm R Q i = f + g := by
    funext z
    change unitBump E (r⁻¹ • z) * (d.model L T (i+1) z - d.model L T i z) = _
    have h (l : ℕ) : d.model L T l z = r^2 * d.model L T l (r⁻¹ • z) := by
      rw [d.homogeneous]
      field_simp
    rw [h (i+1),h i]
    simp only [f,g,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Plane.model,
      Plane.mainProfile, Plane.restProfile,a,b]
    ring
  obtain ⟨hl,ht⟩ := mass_increment_bounds hn hd i
  rw [hid,iteratedFDeriv_add_apply ((hf.of_le (by simp)).contDiffAt) ((hg.of_le (by simp)).contDiffAt)]
  refine (norm_add_le _ _).trans ((add_le_add (hb r hr a x) (he r hr b x)).trans ?_)
  rw [add_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hl (by positivity))
    (mul_le_mul_of_nonneg_left ht (by positivity))

/-- The summable first-order majorant, including its factor 4/3. -/
theorem Plane.first_jet_series (d : Plane J A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 0 < n → ∀ {R ε : ℝ} {Ω : ℝ → ℝ}, R ∈ Ioc 0 1 →
      (∀ i, ε * Ω (radius R i) ∈ Icc 0 1) →
      let Q := d.model (stretch n Ω R ε) (shrink n Ω R ε)
      let b := fun i => radius R i * (ε*Ω (radius R i) * (mass Ω R ε i)^(-1/(n:ℝ)))
      (∀ i x, ‖iteratedFDeriv ℝ 0 (bumpTerm R Q i) x‖ +
        ‖iteratedFDeriv ℝ 1 (bumpTerm R Q i) x‖ ≤ C*b i) ∧
      Summable b ∧ (∑' i, b i) ≤ 4*R/3 := by
  obtain ⟨C,hC,h0⟩ := d.sharp_cutoff_jets 0
  obtain ⟨D,hD,h1⟩ := d.sharp_cutoff_jets 1
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro n hn R ε Ω hR hd Q b
  have hs (i : ℕ) : 0 ≤ ε * Ω (radius R i) * (mass Ω R ε i)^(-1/(n:ℝ)) :=
    mul_nonneg (hd i).1 (Real.rpow_nonneg (zero_le_one.trans (mass_interval hd i).1) _)
  have hb (i : ℕ) : 0 ≤ b i := mul_nonneg (radius_pos hR.1 i).le (hs i)
  have ht (i : ℕ) : b i ≤ radius R i := by
    have he := (Real.rpow_le_rpow_of_nonpos zero_lt_one (mass_interval hd i).1
      (show -1/(n:ℝ) ≤ 0 by rw [neg_div]; exact neg_nonpos.mpr (by positivity))).trans
        (Real.one_rpow _).le
    exact mul_le_of_le_one_right (radius_pos hR.1 i).le
      ((mul_le_of_le_one_right (hd i).1 he).trans (hd i).2)
  have hsum (N : ℕ) : ∑ i ∈ Finset.range N, b i ≤ 4*R/3 := by
    let v (i : ℕ) := 4*radius R i / 3
    have hv (i : ℕ) : v (i+1) - v i = -radius R i := by
      simp only [v,radius,pow_succ]
      ring
    have h := Finset.sum_range_sub v N
    simp_rw [hv] at h
    rw [Finset.sum_neg_distrib] at h
    have hv0 : v 0 = 4*R/3 := by simp [v,radius]
    have hp : 0 ≤ v N := div_nonneg (mul_nonneg (by norm_num) (radius_pos hR.1 N).le)
      (by norm_num)
    refine (Finset.sum_le_sum fun i _ => ht i).trans ?_
    linarith only [h,hv0,hp]
  have ha := summable_of_sum_range_le hb hsum
  refine ⟨?_,ha,le_of_tendsto ha.hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall hsum)⟩
  intro i x
  have hi := radius_pos hR.1 i
  have hir : radius R i ≤ 1 := (radius_mem hR.1 i).2.trans hR.2
  refine (add_le_add (h0 hn hR.1 hd i x) (h1 hn hR.1 hd i x)).trans ?_
  simp only [pow_zero,mul_one,pow_one,show (radius R i)^2 * (radius R i)⁻¹ =
    radius R i by field_simp]
  unfold b
  rw [add_mul,← mul_assoc C,← mul_assoc D]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by nlinarith only [hi,hir]) hC) (hs i)) le_rfl

end MAKH.ABSharp
