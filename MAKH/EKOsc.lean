module

public import MAKH.FrozenChainScales

@[expose] public section

open Set Metric Filter Topology
namespace MAKH.Frozen

variable {E Z ι : Type*} [NormedAddCommGroup E] [ProperSpace E]
  [NormedAddCommGroup Z] [Fintype ι]

private theorem real_extrema {x : E} {R : ℝ} (hR : 0 < R)
    {f : E → ℝ} (hc : ContinuousOn f (closedBall x R)) :
    ∃ (M m : ℝ), (∀ y ∈ closedBall x R, m ≤ f y ∧ f y ≤ M) ∧
      (∃ y ∈ closedBall x R, f y = M) ∧ (∃ y ∈ closedBall x R, f y = m) := by
  have hp : (closedBall x R).Nonempty := nonempty_closedBall.mpr hR.le
  obtain ⟨y,hy,hm⟩ := (isCompact_closedBall x R).exists_isMaxOn hp hc
  obtain ⟨z,hz,hn⟩ := (isCompact_closedBall x R).exists_isMinOn hp hc
  exact ⟨f y,f z, fun _ hi => ⟨hn hi,hm hi⟩,⟨y,hy,rfl⟩,⟨z,hz,rfl⟩⟩

private theorem power_choice {D : ℝ} (hd : 0 ≤ D) :
    ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧ D/(1+D) ≤ (1/8:ℝ)^ν := by
  have hz : D/(1+D) < (1/8:ℝ)^(0:ℝ) := by
    rw [Real.rpow_zero,div_lt_iff₀ (by positivity)]
    linarith
  have hc : Continuous (fun ν : ℝ => (1/8:ℝ)^ν) := by fun_prop
  have hpos : ∀ᶠ ν in 𝓝[>] (0:ℝ), 0 < ν := self_mem_nhdsWithin
  have hlt : ∀ᶠ ν in 𝓝[>] (0:ℝ), ν < 1 := (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have he : ∀ᶠ ν in 𝓝[>] (0:ℝ), D/(1+D) < (1/8:ℝ)^ν :=
    (hc.continuousAt.eventually (lt_mem_nhds hz)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ν,hν,hν',he'⟩ := (hpos.and (hlt.and he)).exists
  exact ⟨ν,hν,hν',he'.le⟩

omit [ProperSpace E] in
private theorem powers_to_radius {K R ν : ℝ} (hk : 0 ≤ K) (hr : 0 < R) (hν : 0 < ν)
    {x y : E} (hy : y ∈ closedBall x R) {H : E → Z}
    (hh : ∀ i : ℕ, dist y x ≤ R*(1/8:ℝ)^i → ‖H y - H x‖ ≤ K*((1/8:ℝ)^ν)^i) :
    ‖H y - H x‖ ≤ K * (8:ℝ)^ν * (‖y-x‖/R)^ν := by
  by_cases h : y = x
  · simp [h,Real.zero_rpow hν.ne']
  have ht : (0:ℝ) < 1/8 := by norm_num
  obtain ⟨i,_,hi,hlo⟩ := adjacent_radius (show 0 < 2*R by positivity) ht
    (by norm_num) (dist_pos.mpr h) 0 (by simpa using mem_closedBall.mp hy)
  have hi' : dist y x ≤ R*(1/8:ℝ)^i := by linarith only [hi]
  have hbase : (1/8:ℝ)^i ≤ 8*(‖y-x‖/R) := by
    rw [← mul_div_assoc,le_div_iff₀ hr,← dist_eq_norm]
    linarith only [hlo]
  have hp := Real.rpow_le_rpow (by positivity) hbase hν.le
  rw [← Real.rpow_natCast_mul ht.le,mul_comm (i:ℝ),Real.rpow_mul_natCast ht.le,
    Real.mul_rpow (by positivity) (by positivity)] at hp
  exact (hh i hi').trans ((mul_le_mul_of_nonneg_left hp hk).trans_eq (by ring))

set_option maxHeartbeats 1200000 in
/-- Quantitative oscillation decay at every radius, using simultaneous good
points and a finite list of scalar observables. Constants are chosen before
the scalar functions, their common target, the ball, or the amplitude. -/
theorem oscillation_power (E Z ι : Type*) [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup Z] [Fintype ι] {A C : ℝ} (ha : 0 < A) (hc : 0 < C) :
    ∃ D ν : ℝ, 0 < D ∧ 0 < ν ∧ ∀ (g : ι → E → ℝ) (H : E → Z),
    (∀ i, ContinuousOn (g i) (ball (0:E) 1)) →
    (∀ i y, y ∈ ball (0:E) 1 → ∀ z ∈ ball (0:E) 1, g i y - g i z ≤ ‖H y-H z‖) →
    (∀ y ∈ ball (0:E) 1, ∀ z ∈ ball (0:E) 1, ∀ b : ℝ, 0 ≤ b →
      (∀ i, g i y - g i z ≤ b) → ‖H y-H z‖ ≤ A*b) →
    (∀ (x : E) (R : ℝ), 0 < R → closedBall x (2*R) ⊆ ball (0:E) 1 →
      ∀ (m : ι → ℝ) (B : ℝ), 0 ≤ B →
      (∀ i y, y ∈ closedBall x R → g i y ≤ m i) →
      (∀ i, ∃ y ∈ closedBall x (R/8), m i - g i y ≤ B) →
      ∃ z ∈ closedBall x R, ∀ i, m i - g i z ≤ C*B) →
    ∀ (x : E) (R M : ℝ), 0 < R → 0 ≤ M → closedBall x (2*R) ⊆ ball 0 1 →
    (∀ y ∈ closedBall x R, ‖H y‖ ≤ M) →
    (∀ i y, y ∈ closedBall x R → |g i y| ≤ M) →
    ∀ y ∈ closedBall x R, ‖H y - H x‖ ≤ D*M*(‖y-x‖/R)^ν := by
  let N : ℝ := Fintype.card ι
  have hn : 0 ≤ N := Nat.cast_nonneg _
  let D := N*(2*A*C)
  have hd : 0 ≤ D := by unfold D; positivity
  obtain ⟨ν,hν,_,hθ⟩ := power_choice hd
  let K := 2+2*N*A
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K*(8:ℝ)^ν,ν,by positivity,hν,?_⟩
  intro g H hcont hdiff hdir hgood x R M hr hm hi _hb hg
  let r : ℕ → ℝ := fun j => R*(1/8:ℝ)^j
  have hpos (j) : 0 < r j := by unfold r; positivity
  have hle (j) : r j ≤ R := mul_le_of_le_one_right hr.le
    (pow_le_one₀ (by norm_num) (by norm_num))
  have hsucc (j) : r (j+1) = r j/8 := by unfold r; rw [pow_succ]; ring
  have hsub (j) : closedBall x (2*r j) ⊆ ball (0:E) 1 :=
    (closedBall_subset_closedBall (mul_le_mul_of_nonneg_left (hle j) zero_le_two)).trans hi
  have hdom (j) : closedBall x (r j) ⊆ ball (0:E) 1 :=
    (closedBall_subset_closedBall (show r j ≤ 2*r j by linarith only [hpos j])).trans (hsub j)
  have hnest (j) : closedBall x (r (j+1)) ⊆ closedBall x (r j) :=
    closedBall_subset_closedBall (by rw [hsucc]; linarith only [hpos j])
  have hex (j : ℕ) (i : ι) := real_extrema (hpos j) ((hcont i).mono (hdom j))
  choose U V hu hv hw using hex
  let w := fun j i => U j i - V j i
  let W := fun j => ∑ i, w j i
  have hw₀ (j i) : 0 ≤ w j i := by
    obtain ⟨hy,hz⟩ := hu j i x (mem_closedBall_self (hpos j).le)
    exact sub_nonneg.mpr (hy.trans hz)
  have hw' (j i) : U (j+1) i ≤ U j i ∧ V j i ≤ V (j+1) i := by
    obtain ⟨z,hz,he⟩ := hv (j+1) i
    obtain ⟨z',hz',he'⟩ := hw (j+1) i
    exact ⟨he.ge.trans (hu j i z (hnest j hz)).2,
      (hu j i z' (hnest j hz')).1.trans he'.le⟩
  have hstep (j i) : 0 ≤ w j i - w (j+1) i :=
    sub_nonneg.mpr (sub_le_sub (hw' j i).1 (hw' j i).2)
  have hdif (j i) : U j i - U (j+1) i ≤ W j - W (j+1) := by
    unfold W
    rw [← Finset.sum_sub_distrib]
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => w j a - w (j+1) a)
      (fun a _ => hstep j a) (Finset.mem_univ i))
    unfold w
    linarith only [(hw' j i).2]
  have hreduce (j : ℕ) : W (j+1) ≤ W j * ((1/8:ℝ)^ν) := by
    let B := W j - W (j+1)
    have hb : 0 ≤ B := by
      unfold B W
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_nonneg fun i _ => hstep j i
    have hnear (i : ι) : ∃ y ∈ closedBall x (r j/8), U j i - g i y ≤ B := by
      obtain ⟨y,hy,he⟩ := hv (j+1) i
      rw [hsucc] at hy
      exact ⟨y,hy,by rw [he]; exact hdif j i⟩
    obtain ⟨z,hz,hgood'⟩ := hgood x (r j) (hpos j) (hsub j) (U j) B hb
      (fun i y hy => (hu j i y hy).2) hnear
    have hclose (y) (hy : y ∈ closedBall x (r j)) : ‖H y - H z‖ ≤ A*(C*B) :=
      hdir y (hdom j hy) z (hdom j hz) (C*B) (by positivity) (fun i =>
        (sub_le_sub (hu j i y hy).2 (le_refl (g i z))).trans (hgood' i))
    have hlen (i) : w (j+1) i ≤ (2*A*C)*B := by
      obtain ⟨y,hy,he⟩ := hv (j+1) i
      obtain ⟨t,ht,he'⟩ := hw (j+1) i
      have ht' := hclose t (hnest j ht)
      rw [norm_sub_rev] at ht'
      unfold w
      linarith only [he,he',hdiff i y (hdom (j+1) hy) z (hdom j hz),
        hdiff i z (hdom j hz) t (hdom (j+1) ht),hclose y (hnest j hy),ht']
    have hrec : W (j+1) ≤ D*B := by
      refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlen i)).trans_eq ?_
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      unfold D N
      ring
    have hnw : 0 ≤ W j := Finset.sum_nonneg fun i _ => hw₀ j i
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hθ hnw)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    unfold B at hrec
    linarith only [hrec]
  have hstart : W 0 ≤ 2*N*M := by
    have hlen (i) : w 0 i ≤ 2*M := by
      obtain ⟨y,hy,he⟩ := hv 0 i
      obtain ⟨z,hz,he'⟩ := hw 0 i
      have h₁ := (abs_le.mp (hg i y (closedBall_subset_closedBall (hle 0) hy))).2
      have h₂ := (abs_le.mp (hg i z (closedBall_subset_closedBall (hle 0) hz))).1
      unfold w
      linarith only [h₁,h₂,he,he']
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlen i)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold N
    ring
  have hbound (j : ℕ) : W j ≤ 2*N*M*((1/8:ℝ)^ν)^j := by
    induction j with
    | zero => simpa using hstart
    | succ j ih =>
      rw [pow_succ,← mul_assoc]
      exact (hreduce j).trans (mul_le_mul_of_nonneg_right ih (by positivity))
  intro y hy
  rw [show K*(8:ℝ)^ν*M = K*M*(8:ℝ)^ν by ring]
  apply powers_to_radius (by positivity) hr hν hy
  intro j hj
  have hy' : y ∈ closedBall x (r j) := mem_closedBall.mpr hj
  have hx : x ∈ closedBall x (r j) := mem_closedBall_self (hpos j).le
  have hwy (i) : g i y - g i x ≤ W j := by
    refine (sub_le_sub (hu j i y hy').2 (hu j i x hx).1).trans ?_
    exact Finset.single_le_sum (f := w j) (fun a _ => hw₀ j a) (Finset.mem_univ i)
  refine (hdir y (hdom j hy') x (hdom j hx) (W j)
    (Finset.sum_nonneg fun i _ => hw₀ j i) hwy).trans ?_
  refine (mul_le_mul_of_nonneg_left (hbound j) ha.le).trans ?_
  unfold K
  linarith only [show 0 ≤ M*((1/8:ℝ)^ν)^j by positivity]

end MAKH.Frozen
