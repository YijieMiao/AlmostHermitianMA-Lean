module
public import DiniEndpoint.ABAUXTopLimit
/-!
# Positive-shift segments

Interpolating the inverse times and the shifted right hand sides gives
a continuous family of signed upper Hessian maxima. The compactness
argument is confined to a single segment of positive times.
-/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath Intrinsic CTW Chart
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000

abbrev UnitSeg := Icc (0:ℝ) 1

def mix (a b : ℝ) (s : UnitSeg) := (1-s.val)*a+s.val*b

theorem mix_le {a b c : ℝ} (s : UnitSeg) (ha : a ≤ c) (hb : b ≤ c) : mix a b s ≤ c := by
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr s.property.2),
    mul_le_mul_of_nonneg_left hb s.property.1]

theorem le_mix {a b c : ℝ} (s : UnitSeg) (ha : c ≤ a) (hb : c ≤ b) : c ≤ mix a b s := by
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr s.property.2),
    mul_le_mul_of_nonneg_left hb s.property.1]

theorem mix_pos {a b : ℝ} (s : UnitSeg) (ha : 0 < a) (hb : 0 < b) : 0 < mix a b s :=
  (lt_min ha hb).trans_le (le_mix s (min_le_left _ _) (min_le_right _ _))

theorem mix_abs {a b c : ℝ} (s : UnitSeg) (ha : |a| ≤ c) (hb : |b| ≤ c) : |mix a b s| ≤ c :=
  abs_le.mpr ⟨le_mix s (abs_le.mp ha).1 (abs_le.mp hb).1,
    mix_le s (abs_le.mp ha).2 (abs_le.mp hb).2⟩

theorem mix_cont (a b : ℝ) : Continuous (mix a b) := by unfold mix; fun_prop

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {u v f g : M → ℝ} {a b : ℝ}
  {hw : IsPositiveForm J ωg}
local notation "I₀" => 𝓘(ℝ,E)

theorem segment_continuity (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (ha : 0 < a) (hb : 0 < b) (hf : ContMDiff I₀ 𝓘(ℝ) ∞ f) (hg' : ContMDiff I₀ 𝓘(ℝ) ∞ g)
    (V : UnitSeg → M → ℝ)
    (hV : ∀ s, LogVolume n hw (V s) (fun x => mix (f x) (g x) s+mix a b s*V s x)) :
    Continuous (fun s => topScale E (V s)) := by
  have : NeZero (finrank ℝ E) := ⟨by omega⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=E)
      (V:=fun x : M ↦ TangentSpace I₀ x)
  let F := fun s x => mix (f x) (g x) s
  let τ := mix a b
  have hF (s) : ContMDiff I₀ 𝓘(ℝ) ∞ (F s) :=
    ((contMDiff_const (c:=1-s.val)).mul hf).add ((contMDiff_const (c:=s.val)).mul hg')
  have hτ (s) : 0 < τ s := mix_pos s ha hb
  obtain ⟨_,_,_,hK⟩ := exists_coordinateCover (E := E) (M := M)
  obtain ⟨Lf,hLf,hLf'⟩ := Mollify.smooth_lipschitz Mollify.riemannian_chart_distance hf
  obtain ⟨Lg,_,hLg'⟩ := Mollify.smooth_lipschitz Mollify.riemannian_chart_distance hg'
  obtain ⟨Af,hAf⟩ := (isCompact_range hf.continuous.abs).bddAbove
  obtain ⟨Ag,hAg⟩ := (isCompact_range hg'.continuous.abs).bddAbove
  have hA (s x) : |F s x| ≤ max (max Af Ag) 0 :=
    mix_abs s (le_max_of_le_left (le_max_of_le_left (hAf (mem_range_self x))))
      (le_max_of_le_left (le_max_of_le_right (hAg (mem_range_self x))))
  have hL (s x y) : |F s x-F s y| ≤ max Lf Lg * dist x y := by
    rw [show F s x-F s y = mix (f x-f y) (g x-g y) s by unfold F mix; ring]
    exact mix_abs s ((hLf' _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg))
      ((hLg' _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))
  choose c hnorm using fun s => normalize hd hJ (hV s)
  let W := fun s x => V s x-c s
  have hsol (s) : solution n hw hw (W s) (fun x => F s x+τ s*W s x) (τ s*c s) := by
    refine ⟨(hnorm s).1,(hnorm s).2.1,(hnorm s).2.2.1,fun x => ?_⟩
    rw [show F s x+τ s*W s x+τ s*c s = F s x+τ s*V s x+0 by unfold W; ring]
    exact (hnorm s).2.2.2 x
  have hW (s) : ContMDiff I₀ 𝓘(ℝ) ∞ (W s) := (hV s).1.sub contMDiff_const
  apply SeqContinuous.continuous
  intro y s hy
  apply tendsto_of_subseq_tendsto
  intro ns hns
  let z := y ∘ ns
  have hz : Tendsto z atTop (𝓝 s) := hy.comp hns
  obtain ⟨σ,hσ,u,d,_,hc,hu,hs⟩ := compact_shift hd hn hJ hw hg hK
    (le_max_right (max Af Ag) 0) (hLf.trans (le_max_left _ _)) (ha.le.trans (le_max_left a b))
    (φ:=W ∘ z) (τ:=τ ∘ z) (f:=F ∘ z) (β:=fun i => τ (z i)*c (z i))
    (fun i => hτ (z i)) (fun i => mix_le (z i) (le_max_left _ _) (le_max_right _ _))
    (((mix_cont a b).tendsto s).comp hz) (fun i => hF (z i)) (hF s)
    (fun i => hA (z i)) (fun i => hL (z i))
    (fun x => ((mix_cont (f x) (g x)).tendsto s).comp hz)
    (fun i => hW (z i)) (fun i => hsol (z i))
  let v := fun x => u x-(-d/τ s)
  have hv : LogVolume n hw v (fun x => F s x+τ s*v x) := by
    refine ⟨hu.sub contMDiff_const,fun p => ?_,fun p => ?_⟩
    · unfold v
      rw [translate_form]
      exact hs.2.2.1 p
    · have hne := (hτ s).ne'
      have heq : F s p+τ s*v p = F s p+τ s*u p+d := by unfold v; field_simp; ring
      dsimp only
      rw [heq]
      simpa only [v,translate_form,Subtype.coe_mk,one_mul] using hs.2.2.2 p
  have heq : V s = v := (solve hd hn hJ hw hg (hτ s) (hF s)).unique (hV s) hv
  have ht := top_limit hK hu (fun i => hW (z (σ i))) hc
  refine ⟨σ,?_⟩
  change Tendsto (fun i => topScale E (V (z (σ i)))) atTop (𝓝 (topScale E (V s)))
  rw [heq,top_translate hu]
  exact ht.congr' (Eventually.of_forall fun i => top_translate (hV (z (σ i))).1 _)

end MAKH.AB.Auxiliary
