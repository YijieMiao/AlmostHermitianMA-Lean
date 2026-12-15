module

public import DiniEndpoint.ABLocalLip

/-! Global first derivative control of the normalized chart sequence. -/

@[expose] public section

noncomputable section
open Bundle Module Filter Topology Set Metric
open scoped Manifold ContDiff

namespace MAKH.ABSharp
open MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.Mollify

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M]
  {o : M} {R ε : ℝ} {Ω : ℝ → ℝ} {n : ℕ} {j : E →L[ℝ] E} {A : E →L[ℝ] E →L[ℝ] ℝ}
local notation "I₀" => 𝓘(ℝ,E)

def Plane.mainProfile (d : Plane j A) (X : E) := unitBump E X * (d.γ * d.proj X)
def Plane.restProfile (d : Plane j A) (X : E) := unitBump E X * (A X (j X) / 2 - d.γ * d.proj X)

omit [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M] in
theorem Plane.scaled_formula (d : Plane j A) (L T : ℕ → ℝ) (hR : 0 < R) (i : ℕ) (x : M) :
    correction o R (d.model L T) i x =
      (L (i+1) - L i) * profile o d.mainProfile (radius R i) x +
      (T (i+1) - T i) * profile o d.restProfile (radius R i) x := by
  by_cases hx : x ∈ (chartAt E o).source
  · rw [correction,ite_eq_left hx,bumpTerm,profile,ite_eq_left hx,profile,ite_eq_left hx]
    let X := chartAt E o x - chartAt E o o
    let r := radius R i
    have hr : 0 < r := radius_pos hR i
    change unitBump E (r⁻¹ • X) * (d.model L T (i+1) X - d.model L T i X) =
      _ * (r^2 * d.mainProfile (r⁻¹ • X)) + _ * (r^2 * d.restProfile (r⁻¹ • X))
    have h (k : ℕ) : d.model L T k X = r^2 * d.model L T k (r⁻¹ • X) := by
      rw [d.homogeneous]
      field_simp
    rw [h (i+1),h i]
    unfold Plane.mainProfile Plane.restProfile Plane.model
    ring
  · rw [correction,ite_eq_right hx,profile,ite_eq_right hx,profile,ite_eq_right hx]
    ring

theorem Plane.correction_lip (d : Plane j A) (hc : ChartDistance E M)
    (hR : 0 < R) (hf : Fits E o R) (n : ℕ)
    (hd : ∀ i, ε * Ω (radius R i) ∈ Icc 0 1) :
    let Q := d.model (stretch n Ω R ε) (shrink n Ω R ε)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ℕ) (x y : M),
      |correction o R Q i x - correction o R Q i y| ≤ C * ((1+(i:ℝ))*radius R i) * dist x y := by
  have hu : ContDiff ℝ ∞ (unitBump E : E → ℝ) := (unitBump E).contDiff
  have h1 : ContDiff ℝ ∞ d.mainProfile := by unfold Plane.mainProfile Plane.proj; fun_prop
  have h2 : ContDiff ℝ ∞ d.restProfile := by unfold Plane.restProfile Plane.proj; fun_prop
  have hz (X : E) (h : 1 ≤ ‖X‖) : unitBump E X = 0 := by
    apply (unitBump E).zero_of_le_dist
    rw [dist_zero_right]
    exact le_trans (by change (3:ℝ)/4 ≤ 1; norm_num) h
  obtain ⟨D,hD,hD'⟩ := profile_lipschitz hc hf h1
    (fun X hx => by simp only [Plane.mainProfile,hz X hx,zero_mul])
  obtain ⟨G,hG,hG'⟩ := profile_lipschitz hc hf h2
    (fun X hx => by simp only [Plane.restProfile,hz X hx,zero_mul])
  refine ⟨2*(D+G),by positivity,?_⟩
  intro i x y
  have he (r : ℝ) (hr : r ≤ 1) : |mass Ω R ε (i+1) ^ r - mass Ω R ε i ^ r| ≤ 2 * (1+i) := by
    have h (k : ℕ) : mass Ω R ε k ^ r ∈ Icc 0 (1+(k:ℝ)) := by
      obtain ⟨hm,hM⟩ := mass_interval hd k
      exact ⟨Real.rpow_nonneg (zero_le_one.trans hm) _,(Real.rpow_le_rpow_of_exponent_le hm hr).trans
        ((Real.rpow_one _).le.trans hM)⟩
    have h0 := h i
    have h1' := h (i+1)
    rw [Nat.cast_succ] at h1'
    exact abs_le.mpr ⟨by linarith only [h1'.1,h0.2,Nat.cast_nonneg (α:=ℝ) i],
      by linarith only [h1'.2,h0.1,Nat.cast_nonneg (α:=ℝ) i]⟩
  have hl := he (1-1/(n:ℝ)) (sub_le_self _ (by positivity))
  have ht := he (-1/(n:ℝ)) ((div_nonpos_of_nonpos_of_nonneg (by norm_num)
    (by positivity)).trans zero_le_one)
  have hr := radius_mem hR i
  rw [d.scaled_formula _ _ hR i x,d.scaled_formula _ _ hR i y,
    add_sub_add_comm,← mul_sub,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hl (hD' _ hr x y) (abs_nonneg _) (by positivity))
    (mul_le_mul ht (hG' _ hr x y) (abs_nonneg _) (by positivity))).trans_eq (by ring)

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

theorem Plane.uniform_C1 (d : Plane j A) (hc : ChartDistance E M)
    (hR : 0 < R) (hf : Fits E o R) (n : ℕ)
    (hd : ∀ i, ε * Ω (radius R i) ∈ Icc 0 1) {u : M → ℝ} (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) :
    let U := normalized u o R (d.model (stretch n Ω R ε) (shrink n Ω R ε))
    ∃ H : ℝ, ∀ i p, |U i p| + ‖mfderiv I₀ 𝓘(ℝ) (U i) p‖ ≤ H := by
  intro U
  obtain ⟨C,hC,hC'⟩ := d.correction_lip hc hR hf n hd
  obtain ⟨L,hL,hL'⟩ := smooth_lipschitz hc hu
  obtain ⟨G,hG,hG'⟩ := TwoPoint.Local.gradient_from_lipschitz hc
  let B := L + C * (16 * R / 9)
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨B * diam (univ (α:=M)) + B*G,?_⟩
  intro i p
  have hs : ∑ k ∈ Finset.range i, ((1+(k:ℝ))*radius R k) ≤ 16*R/9 := by
    have ht := total_weight (Ω:=fun _ => 1) (ε:=1) hR
      (fun _ => ⟨by norm_num,by norm_num⟩) i
    simpa [weight,mass,mul_comm] using ht
  have he (x y : M) : |U i x - U i y| ≤ B * dist x y := by
    simp only [U,normalized,raw,sub_sub_sub_cancel_right,add_sub_add_comm,
      ← Finset.sum_sub_distrib]
    refine (abs_add_le _ _).trans ((add_le_add (hL' x y)
      ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun k _ => hC' k x y)))).trans ?_)
    rw [← Finset.sum_mul,← Finset.mul_sum,← add_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hC))
      dist_nonneg
  obtain ⟨q,hq⟩ := (normalized_max hR hf hu (d.smooth (stretch n Ω R ε) (shrink n Ω R ε)) i).1
  have hq' : U i q = 0 := hq
  have h := he p q
  rw [hq',sub_zero] at h
  have hu' : ContMDiff I₀ 𝓘(ℝ) ∞ (U i) := normalized_smooth hR hf hu (d.smooth _ _) i
  exact add_le_add (h.trans (mul_le_mul_of_nonneg_left
    (dist_le_diam_of_mem isBounded_of_compactSpace (mem_univ p) (mem_univ q)) hb))
    (hG' (U i) B hb (hu'.mdifferentiable (by simp)) he p)

end MAKH.ABSharp
