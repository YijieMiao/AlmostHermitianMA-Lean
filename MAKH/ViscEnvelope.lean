module
public import MAKH.ViscAlex
public import Mathlib.Analysis.Convex.Continuous
@[expose] public section
noncomputable section
open Function MeasureTheory Measure Metric Filter Topology Set Matrix
open scoped RealInnerProductSpace
namespace MAKH.Regularize
open MAKH.Frozen MAKH.Perron
variable {E d : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E → ℝ} {x : E} {K : Set E} {t l L : ℝ}

def envelope (K : Set E) (f : E → ℝ) (t : ℝ) (x : E) :=
  sSup ((fun z => f z - t⁻¹ * ‖x-z‖^2) '' K)

omit [InnerProductSpace ℝ E] in
theorem below (hK : IsCompact K) (hf : ContinuousOn f K)
    (x : E) {z : E} (hz : z ∈ K) (t : ℝ) :
    f z - t⁻¹ * ‖x-z‖^2 ≤ envelope K f t x := by
  have hc : ContinuousOn (fun w => f w - t⁻¹ * ‖x-w‖^2) K := by fun_prop
  exact le_csSup (hK.image_of_continuousOn hc).bddAbove ⟨z,hz,rfl⟩

omit [InnerProductSpace ℝ E] in
theorem touches (hK : IsCompact K) (h0 : K.Nonempty) (hf : ContinuousOn f K)
    (x : E) (t : ℝ) :
    ∃ z ∈ K, envelope K f t x = f z - t⁻¹ * ‖x-z‖^2 := by
  have hc : ContinuousOn (fun w => f w - t⁻¹ * ‖x-w‖^2) K := by fun_prop
  obtain ⟨z,hz,h⟩ := hK.exists_isMaxOn h0 hc
  refine ⟨z,hz,le_antisymm (csSup_le ⟨_,z,hz,rfl⟩ ?_) (below hK hf x hz _)⟩
  rintro _ ⟨w,hw,rfl⟩
  exact h hw

theorem envelope_convex (hK : IsCompact K) (h0 : K.Nonempty) (hf : ContinuousOn f K)
    (t : ℝ) : ConvexOn ℝ univ (fun y => envelope K f t y + t⁻¹ * ‖y‖^2) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  obtain ⟨z,hz,he⟩ := touches hK h0 hf (a • x + b • y) t
  simp only [he,smul_eq_mul]
  refine le_trans (b:=a*(f z - t⁻¹*‖x-z‖^2+t⁻¹*‖x‖^2)+b*(f z-t⁻¹*‖y-z‖^2+t⁻¹*‖y‖^2))
    ?_ (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left (below hK hf x hz _) _) ha)
      (mul_le_mul_of_nonneg_left (add_le_add_left (below hK hf y hz _) _) hb))
  rw [norm_sub_sq_real,norm_sub_sq_real,norm_sub_sq_real,inner_add_left,
    real_inner_smul_left,real_inner_smul_left]
  apply le_of_eq
  linear_combination -(f z - t⁻¹ * ‖z‖^2) * hab

theorem envelope_continuous [FiniteDimensional ℝ E]
    (hK : IsCompact K) (h0 : K.Nonempty) (hf : ContinuousOn f K) (t : ℝ) :
    Continuous (envelope K f t) := by
  have hc := continuousOn_univ.mp ((envelope_convex hK h0 hf t).continuousOn isOpen_univ)
  have H := hc.sub
    (show Continuous (fun y : E => t⁻¹*‖y‖^2) by fun_prop)
  convert H using 1
  ext y
  simp

omit [InnerProductSpace ℝ E] in
theorem envelope_le (hK : IsCompact K) (h0 : K.Nonempty) (hf : ContinuousOn f K)
    {M : ℝ} (hu : ∀ z ∈ K, f z ≤ M) (ht : 0 < t) (x : E) : envelope K f t x ≤ M := by
  obtain ⟨z,hz,he⟩ := touches hK h0 hf x t
  rw [he]
  exact (sub_le_self _ (by positivity)).trans (hu z hz)

omit [InnerProductSpace ℝ E] in
theorem touch_near (hK : IsCompact K) (hf : ContinuousOn f K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ K, ∀ z ∈ K, envelope K f t x =
      f z - t⁻¹*‖x-z‖^2 → dist z x < δ := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hf
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < δ^2/(2*|B|+1) by positivity)]
    with t ht
  intro x hx z hz he
  have h := below hK hf x hx t
  rw [he,sub_self,norm_zero] at h
  have h₁ : t⁻¹*‖x-z‖^2 ≤ 2*|B|+1 := by
    have hb (y) (hy : y ∈ K) : |f y| ≤ |B| := by
      rw [← Real.norm_eq_abs]
      exact (hB y hy).trans (le_abs_self _)
    linarith [(abs_le.mp (hb x hx)).1,(abs_le.mp (hb z hz)).2]
  rw [← div_eq_inv_mul] at h₁
  rw [dist_comm,dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le (((div_le_iff₀ ht.1).mp h₁).trans_lt
    (by rw [mul_comm];exact (lt_div_iff₀ (by positivity)).mp ht.2))

omit [InnerProductSpace ℝ E] in
theorem envelope_limit (hK : IsCompact K) (hf : ContinuousOn f K) (hx : x ∈ K) :
    Tendsto (fun t => envelope K f t x) (𝓝[>] 0) (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp (hf x hx) ε hε
  filter_upwards [touch_near hK hf hδ,self_mem_nhdsWithin] with t ht ht'
  obtain ⟨z,hz,he⟩ := touches hK ⟨x,hx⟩ hf x t
  have h0 : 0 < t := ht'
  have h := below hK hf x hx t
  rw [sub_self,norm_zero] at h
  have hd' := hd hz (ht x hx z hz he)
  rw [Real.dist_eq,abs_lt] at hd' ⊢
  constructor <;> linarith [show 0 ≤ t⁻¹*‖x-z‖^2 by positivity]

theorem envelope_upper [Fintype d] [DecidableEq d] (e : d → E)
    (hK : IsCompact K) (hf : ContinuousOn f K) {z : E} (hz : z ∈ interior K)
    (hz' : UpperAt e l L f z) (he : envelope K f t x = f z - t⁻¹*‖x-z‖^2) :
    UpperAt e l L (envelope K f t) x := by
  intro q hq hm
  let T := fun y => y - (z-x)
  have hT : T z = x := by unfold T;abel
  have hc : ContDiffAt ℝ 2 (q ∘ T) z :=
    (show ContDiffAt ℝ 2 q (T z) by rwa [hT]).comp z (by unfold T;fun_prop)
  have hu : IsLocalMax (f - q ∘ T) z := by
    have hlim : Tendsto T (𝓝 z) (𝓝 x) :=
      hT ▸ (show Continuous T by unfold T;fun_prop).continuousAt (x:=z)
    filter_upwards [mem_interior_iff_mem_nhds.mp hz,hlim.eventually hm] with y hy h
    have h' := below hK hf (T y) hy t
    rw [show T y-y = x-z by unfold T;abel] at h'
    change envelope K f t (T y) - q (T y) ≤ envelope K f t x - q x at h
    change f y - q (T y) ≤ f z - q (T z)
    rw [hT]
    linarith
  have h := hz' _ hc hu
  have heq : hessian e (q ∘ T) z = hessian e q x := by
    simpa [T,Function.comp_def] using hessian_zoom e q z (z-x) 1
  rwa [heq] at h
end MAKH.Regularize
