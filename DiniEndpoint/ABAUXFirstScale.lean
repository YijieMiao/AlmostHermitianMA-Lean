module
public import DiniEndpoint.ABAUXScaleData
/-!
# The initial smooth datum at the first dyadic scale
-/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath Intrinsic CTW Chart
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {u v f g : M → ℝ} {a b : ℝ}
  {hw : IsPositiveForm J ωg}
local notation "I₀" => 𝓘(ℝ,E)

variable {p N j : ℕ} {o F w l : M → ℝ} {Ω : ℝ → ℝ} {V : ℕ → M → ℝ}
  {P K κ A C R T H D G B L U Q S W c Z δ D₀ c₁ C₁ t μ β : ℝ}

theorem first_scale (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F) (hΩ : CommonModulus Ω R)
    (hB : 1 ≤ B) (hT : 0 < T) (hR : T ≤ R^2) (h₁ : T ≤ 1) :
    ∀ᶠ N in atTop, ScaleData E F F (2*B) (time T N 1) (mu Ω (time T N 1)) := by
  obtain ⟨A,hA,h⟩ := smooth_bounds hF
  have hs : Tendsto (fun N => time T N 1 ^ (1/4:ℝ)*A) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),zero_mul] using
      (((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/4)).tendsto 0).comp
        (time_first T)).mul_const A
  filter_upwards [hs.eventually (gt_mem_nhds zero_lt_one)] with N hN
  let t := time T N 1
  have ht : 0 < t := time_pos hT N 1
  have ht' := (time_le hT N 1).trans h₁
  have hh : t ≤ √t := (Real.le_sqrt ht.le ht.le).mpr (by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht')])
  have hμ : 0 < mu Ω t :=
    mu_pos hΩ.positive hΩ.nonnegative ⟨ht,(time_le hT N 1).trans hR⟩
  have hq : √t*A ≤ 2*B*mu Ω t := by
    have he : √t = t^(1/4:ℝ)*t^(1/4:ℝ) := by
      rw [← Real.rpow_add ht,Real.sqrt_eq_rpow]
      norm_num
    rw [he,mul_assoc]
    refine (mul_le_of_le_one_right (Real.rpow_nonneg ht.le _) hN.le).trans ?_
    have h₀ := hΩ.nonnegative (√t) ⟨Real.sqrt_pos.mpr ht,
      Real.sqrt_le_iff.mpr ⟨hΩ.positive.le,(time_le hT N 1).trans hR⟩⟩
    exact (le_add_of_nonneg_left h₀).trans (le_mul_of_one_le_left hμ.le (by linarith))
  refine ⟨hF,fun y => by rw [sub_self,abs_zero]; positivity,?_,?_⟩
  · intro y X hX
    exact (mul_le_mul_of_nonneg_left ((h y).2 X hX).1 (Real.sqrt_nonneg t)).trans hq
  · intro y X hX
    exact (mul_le_mul hh ((h y).2 X hX).2 (abs_nonneg _) (Real.sqrt_nonneg t)).trans hq

theorem inverse_path {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (ht : t ≤ 2*a)
    (s : UnitSeg) :
    ∃ (r : ℝ) (θ : UnitSeg), r ∈ Icc (t/2) t ∧
      ∀ (x y u v w : ℝ), mix (x-u/a) (y-v/t) s+mix a⁻¹ t⁻¹ s*w =
        mix x y s+(w-mix u v θ)/r := by
  have ht₀ := ha.trans_le hat
  let b := mix a⁻¹ t⁻¹ s
  have hb : 0 < b := mix_pos s (by positivity) (by positivity)
  have hb₁ : t⁻¹ ≤ b := le_mix s (inv_anti₀ ha hat) le_rfl
  have hb₂ : b ≤ (t/2)⁻¹ := mix_le s (inv_anti₀ (half_pos ht₀) (by linarith))
    (inv_anti₀ (half_pos ht₀) (half_le_self ht₀.le))
  have h₀ : t/2 ≤ b⁻¹ := by simpa using (inv_anti₀ hb hb₂)
  have h₁ : b⁻¹ ≤ t := by simpa using (inv_anti₀ (inv_pos.mpr ht₀) hb₁)
  have hθ : s.val*b⁻¹/t ≤ 1 := (div_le_iff₀ ht₀).mpr (by
    rw [one_mul]
    exact (mul_le_of_le_one_left (inv_nonneg.mpr hb.le) s.property.2).trans h₁)
  have hs := s.property.1
  refine ⟨b⁻¹,⟨s.val*b⁻¹/t,by positivity,hθ⟩,⟨h₀,h₁⟩,?_⟩
  intro x y u v w
  change mix _ _ _ + b*w = _
  simp only [mix,div_inv_eq_mul]
  have he : b*b⁻¹ = 1 := mul_inv_cancel₀ hb.ne'
  have he' := congrArg (fun y => y*(s.val*u/t-s.val*v/t)) he
  rw [show b = (1-s.val)*a⁻¹+s.val*t⁻¹ from rfl] at he' ⊢
  simp only [div_eq_mul_inv] at he' ⊢
  linarith only [he']

end MAKH.AB.Auxiliary
