module
public import MAKH.QuotientTaylor

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter Topology MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace Real
namespace MAKH.TwoPoint
open MAKH.Profile MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
local notation "I₀" => 𝓘(ℝ,E)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2800000

variable {φ W : M → ℝ}

private theorem improve {A C c δ : ℝ} {I : ℝ → ℝ}
    (hA : 0 < A) (hC : 0 < C) (hc : 0 < c) (hδ : 0 < δ)
    (hi : ∀ᶠ r in 𝓝[>] (0:ℝ), c*√r ≤ I r) :
    ∃ r ∈ Ioo 0 δ, A < (A-C*r)*Real.exp (I r) := by
  have ht : Tendsto (fun r : ℝ => √r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x:=(0:ℝ))).continuousWithinAt
      (s:=Ioi 0) |>.tendsto
  obtain ⟨r,⟨hr,hI⟩,hr'⟩ := ((Eventually.and (Ioo_mem_nhdsGT (lt_min hδ (show 0 < A/(2*C) by positivity)))
    hi).and
    (ht.eventually (gt_mem_nhds (show 0 < A*c/(2*C) by positivity)))).exists
  have hr₀ := hr.1
  have hs := Real.sqrt_pos.mpr hr₀
  have h₁ := (lt_div_iff₀ (show 0 < 2*C by positivity)).mp (lt_min_iff.mp hr.2).2
  have h₂ := (lt_div_iff₀ (show 0 < 2*C by positivity)).mp hr'
  have h₃ : A/2 ≤ A-C*r := by linarith only [h₁]
  have h₄ : C*r < A/2*(c*√r) := by
    have ha := mul_lt_mul_of_pos_right h₂ hs
    rw [show √r * (2*C) * √r = 2*C*r by
      rw [mul_comm (√r),mul_assoc,← pow_two,Real.sq_sqrt hr₀.le]] at ha
    linarith only [ha]
  refine ⟨r,⟨hr₀,(lt_min_iff.mp hr.2).1⟩,?_⟩
  have h₅ : C*r < (A-C*r)*I r := h₄.trans_le (mul_le_mul h₃ hI
    (by positivity) ((half_pos hA).le.trans h₃))
  linarith only [h₅,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (I r))
    ((half_pos hA).le.trans h₃)]

private theorem positive_pair {X : Type*} [MetricSpace X] {φ W : X → ℝ} {ψ : ℝ → ℝ}
    (hw : ∀ x, 0 < W x) (hp : ∀ r, 0 < r → 0 < ψ r) (hn : ∃ x y, φ x ≠ φ y) :
    ∃ a b, a ≠ b ∧ 0 < quotient φ W ψ a b := by
  obtain ⟨a,b,h⟩ := hn
  have hn' : a ≠ b := fun e => h (congrArg _ e)
  rcases h.lt_or_gt with h|h
  · exact ⟨a,b,hn',div_pos (sub_pos.mpr h) (mul_pos (hw _) (hp _ (dist_pos.mpr hn')))⟩
  · exact ⟨b,a,hn'.symm,div_pos (sub_pos.mpr h) (mul_pos (hw _) (hp _ (dist_pos.mpr hn'.symm)))⟩

theorem sqrt_maximum (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ)
    (hW : ContMDiff I₀ 𝓘(ℝ) ∞ W) (hw : ∀ x, 0 < W x) (hn : ∃ x y, φ x ≠ φ y) :
    let L := optimalSlope φ W Real.sqrt
    0 < L ∧ IsGreatest (quotients φ W Real.sqrt) L ∧
    ∃ x y, x ≠ y ∧ quotient φ W Real.sqrt x y = L := by
  let : Nonempty M := ⟨hn.choose⟩
  obtain ⟨A,C,δ,_,_,hδ,_,hu,_⟩ := diagonal_bound hφ hW hw
  have hlim : Tendsto (fun r : ℝ => (A+C*r)*√r) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun r : ℝ => (A+C*r)*√r) := by fun_prop
    simpa using (h.continuousAt (x:=(0:ℝ))).continuousWithinAt (s:=Ioi 0) |>.tendsto
  suffices h : ∀ t, 0 < t → ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a b, dist a b = r →
      quotient φ W Real.sqrt a b ≤ t by
    obtain ⟨h₀,_,hm,hxy⟩ := off_diagonal hφ.continuous hW.continuous hw
      Real.continuous_sqrt.continuousOn (fun _ h => Real.sqrt_pos.mpr h)
      le_rfl h (positive_pair hw (fun _ h => Real.sqrt_pos.mpr h) hn)
    exact ⟨h₀,hm,hxy⟩
  intro t ht
  filter_upwards [Ioo_mem_nhdsGT hδ,hlim.eventually (ge_mem_nhds ht)] with r hr ht'
  rintro x y rfl
  rw [quotient,← div_div]
  refine le_trans ?_ ht'
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hr.1)).mpr (by
    rw [mul_assoc,← pow_two,Real.sq_sqrt hr.1.le];exact hu x y hr.2)

theorem gauge_maximum {Ψ θ : ℝ → ℝ} {S c : ℝ}
    (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ)
    (hW : ContMDiff I₀ 𝓘(ℝ) ∞ W) (hw : ∀ x, 0 < W x) (hn : ∃ x y, φ x ≠ φ y)
    (hS : 0 < S) (hc : 0 < c) (hi : IntegrableOn (fun t => θ t/t) (Ioc 0 S))
    (hgain : ∀ᶠ t in 𝓝[>] 0, c * √t ≤ gaugeI θ t)
    (hΨ : ContinuousOn Ψ (Ioi 0)) (hp : ∀ r, 0 < r → 0 < Ψ r)
    (he : ∀ r ∈ Ioo 0 S, Ψ r = gaugePsi θ 1 r) :
    let L := optimalSlope φ W Ψ
    0 < L ∧ IsGreatest (quotients φ W Ψ) L ∧
    (∃ x y, x ≠ y ∧ quotient φ W Ψ x y = L) ∧
    ∃ A : ℝ, IsGreatest (Set.range (fun x => ‖mvfderiv I₀ φ x‖ / W x)) A ∧ A < L ∧
      ∀ t, A < t → ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a b, dist a b = r → quotient φ W Ψ a b ≤ t := by
  let : Nonempty M := ⟨hn.choose⟩
  obtain ⟨A,C,δ,hA,hC,hδ,ha,hu,hl⟩ := diagonal_bound hφ hW hw
  have hlim : Tendsto (fun r : ℝ => (A+C*r)*Real.exp (gaugeI θ r)) (𝓝[>] 0) (𝓝 A) := by
    have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x:=A) |>.add (hr.const_mul C)).mul
      (gaugeI_zero_limit hS hi).rexp
  have he' (x y) (h : dist x y ∈ Ioo 0 S) :
      quotient φ W Ψ x y = (φ y-φ x)/W x/dist x y*Real.exp (gaugeI θ (dist x y)) := by
    rw [quotient,he _ h,gaugePsi,pow_one,Real.exp_neg,← div_div,← div_div,div_inv_eq_mul]
  have hlim' : ∀ t, A < t → ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a b, dist a b = r →
      quotient φ W Ψ a b ≤ t := by
    intro t ht
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hS),hlim.eventually (ge_mem_nhds ht)] with r hr ht'
    rintro x y rfl
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hr.2
    rw [he' _ _ ⟨hr.1,h₂⟩]
    exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ hr.1).mpr (hu x y h₁))
      (Real.exp_pos _).le).trans ht'
  have htest : ∃ x y, x ≠ y ∧ A < quotient φ W Ψ x y := by
    rcases hA.eq_or_lt with h|h
    · rw [← h]; exact positive_pair hw hp hn
    obtain ⟨r,hr,hg⟩ := improve h hC hc (lt_min hδ hS) hgain
    obtain ⟨x,y,hxy,hl'⟩ := hl h r ⟨hr.1,(lt_min_iff.mp hr.2).1⟩
    have hxy' : dist x y ∈ Ioo 0 S := hxy.symm ▸ (show r ∈ Ioo 0 S from ⟨hr.1,(lt_min_iff.mp hr.2).2⟩)
    refine ⟨x,y,dist_pos.mp hxy'.1,?_⟩
    rw [he' x y hxy',hxy]
    exact hg.trans_le (mul_le_mul_of_nonneg_right ((le_div_iff₀ hr.1).mpr hl') (Real.exp_pos _).le)
  obtain ⟨h₀,h₁,hm,hxy⟩ := off_diagonal hφ.continuous hW.continuous hw hΨ hp hA hlim' htest
  exact ⟨h₀,hm,hxy,A,ha,h₁,hlim'⟩

end MAKH.TwoPoint
