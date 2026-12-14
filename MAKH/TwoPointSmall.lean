module

public import MAKH.TwoPointGauge
public import MAKH.RawGauge

@[expose] public section
noncomputable section
open Filter Topology Set MeasureTheory Asymptotics
namespace MAKH.TwoPoint

variable {K a R C L : ℝ} {Ω η θ : ℝ → ℝ}

def densityError (Ω : ℝ → ℝ) (C r : ℝ) := Ω r + C*r

def normHalf (L r : ℝ) := L * √r

theorem err_limit (n : ℕ) (a C : ℝ) (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0))
    (hη : Tendsto η (𝓝[>] 0) (𝓝 0)) :
    Tendsto (err (densityError Ω C) η n a) (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  change Tendsto (fun r => Ω r + C*r + (n+2:ℝ)*(a*η r)) _ _
  simpa using (hΩ.add (hi.const_mul C)).add ((hη.const_mul a).const_mul (n+2:ℝ))

private theorem err_pos (n : ℕ) (ha : 0 ≤ a) (hc : 0 ≤ C)
    {r : ℝ} (hr : 0 < r) (hΩ : 0 ≤ Ω r) (hη : 0 ≤ η r) :
    0 ≤ err (densityError Ω C) η n a r := by
  unfold err densityError
  positivity

theorem sqrt_small (n : ℕ) (K : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ C)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hη : Tendsto η (𝓝[>] 0) (𝓝 0))
    (hΩn : ∀ᶠ r in 𝓝[>] 0, 0 ≤ Ω r) (hηn : ∀ᶠ r in 𝓝[>] 0, 0 ≤ η r) :
    SmallScale (densityError Ω C) η (P Real.sqrt) (Q Real.sqrt) n K a := by
  have he := err_limit n a C hΩ hη
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hf := (he.const_mul (4*endpointCap K)).add (hi.const_mul (2*K^2+7*K))
  unfold SmallScale
  filter_upwards [self_mem_nhdsWithin,he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hf.eventually (gt_mem_nhds (show 4*endpointCap K*0+(2*K^2+7*K)*0 < 1 by ring_nf; norm_num)),
    hΩn,hηn] with r hr he' hf' hΩr hηr
  obtain ⟨hp,hq⟩ := sqrt_pq hr
  rw [hp,hq]
  exact ⟨by norm_num,by norm_num,by norm_num,err_pos n ha hc hr hΩr hηr,he'.le,
    by rw [show -4*(-1/4:ℝ) = 1 by norm_num]; exact hf'⟩

set_option maxHeartbeats 800000 in
theorem dini_small (n : ℕ) (hK : 0 ≤ K) (ha : 0 ≤ a) (hc : 0 ≤ C) (hL : 0 ≤ L)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hΩn : ∀ᶠ r in 𝓝[>] 0, 0 ≤ Ω r)
    (hR : 0 < R) (hs : DifferentiableOn ℝ θ (Ioi 0)) (hm : Monotone θ)
    (hp : ∀ r, 0 < r → 0 < θ r) (hi : IntegrableOn (fun t => θ t / t) (Ioc 0 R))
    (ho : (fun t => Ω t + √t) =o[𝓝[>] 0] θ) :
    SmallScale (densityError Ω C) (normHalf L) (P (gaugePsi θ 1)) (Q (gaugePsi θ 1)) n K a := by
  have ht := dini_limit_zero hR (hm.monotoneOn _) (fun t h => (hp t h.1).le) hi
  have hs' : Tendsto (normHalf L) (𝓝[>] 0) (𝓝 0) := by
    change Tendsto (fun r => L*√r) _ _
    simpa using
      (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ))
        (Real.continuous_sqrt.tendsto 0)).const_mul L
  have he := err_limit n a C hΩ hs'
  let B := 1 + C + (n+2:ℝ)*(a*L)
  let D := 4*endpointCap K*B + (2*K^2+7*K)
  have hc' : 0 < endpointCap K := by unfold endpointCap; positivity
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  have hbnd := (ho.const_mul_left D).bound (show 0 < (1:ℝ) by norm_num)
  unfold SmallScale
  filter_upwards [Ioo_mem_nhdsGT hR,Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1),hΩn,hbnd,
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with r hr hr' hΩr hb hθ hE
  have hr0 := hr.1
  have hp' := hp r hr0
  have hη : 0 ≤ normHalf L r := by unfold normHalf; positivity
  have hδ : D*(Ω r + √r) ≤ θ r := by
    simpa only [Real.norm_of_nonneg (show 0 ≤ D*(Ω r+√r) by positivity),
      Real.norm_of_nonneg hp'.le,one_mul] using hb
  have hr'' : r ≤ √r := (Real.le_sqrt hr0.le hr0.le).mpr (by nlinarith [hr'.2])
  have hr₁ : r ≤ Ω r + √r := by linarith
  have her : err (densityError Ω C) (normHalf L) n a r ≤ B*(Ω r + √r) := by
    unfold err densityError normHalf B
    linarith only [mul_le_mul_of_nonneg_left hr₁ hc,Real.sqrt_nonneg r,
      mul_nonneg (show 0 ≤ (n+2:ℝ)*(a*L) by positivity) hΩr]
  obtain ⟨hpq,hq,hd⟩ := gauge_pq hs hm hi 1 hr
  change P (gaugePsi θ 1) r = _ at hpq
  change Q (gaugePsi θ 1) r =
    r * deriv (P (gaugePsi θ 1)) r + P (gaugePsi θ 1) r ^ 2 - P (gaugePsi θ 1) r at hq
  change r * deriv (P (gaugePsi θ 1)) r ≤ 0 at hd
  rw [Nat.cast_one] at hpq
  change θ r < 1/2 at hθ
  refine ⟨by linarith,by linarith,by linarith only [hq,hd],err_pos n ha hc hr0 hΩr hη,hE.le,?_⟩
  have hh : θ r < -4*Q (gaugePsi θ 1) r := by
    rw [hq,hpq]
    nlinarith only [hp',hθ,hd]
  apply lt_of_le_of_lt _ hh
  apply le_trans _ hδ
  unfold D
  linarith only [mul_le_mul_of_nonneg_left her hc'.le,
    mul_le_mul_of_nonneg_left hr₁ (show 0 ≤ 2*K^2+7*K by positivity)]

end MAKH.TwoPoint


