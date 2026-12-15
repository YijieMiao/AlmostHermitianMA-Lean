module
public import DiniEndpoint.ABAUXOpen
public import DiniEndpoint.ABAUXBoot

/-!
# A fixed shift path

Normalize the potential at each parameter. The balancing constant then
records the unique translation solving the equation without normalization.
-/

@[expose] public section
noncomputable section
open Bundle Set Module Filter Topology
open scoped Manifold ContDiff NNReal
namespace MAKH.AB.Auxiliary
open AH CTW Chart Intrinsic TwoPoint

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M} {s : ℝ} {F : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 170000

def parameters (n : ℕ) (hw : IsPositiveForm J ωg) (s : ℝ) (F : M → ℝ) : Set (Icc (0:ℝ) 1) :=
  {t | ∃ (u : M → ℝ) (b : ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ u ∧
    solution n hw hw u (fun x => (t:ℝ)*F x + s*u x) b}

omit [CompactSpace M] in
theorem origin (hw : IsPositiveForm J ωg) (s : ℝ) (F : M → ℝ) :
    (⟨0,by simp⟩ : Icc (0:ℝ) 1) ∈ parameters n hw s F := by
  refine ⟨0,0,contMDiff_const,contMDiff_const,?_,?_,?_⟩
  · simp [Pi.zero_def]
  · intro x X hX
    rw [Abp.zero_potentialForm]
    exact center_positive hw x X hX
  · intro x
    simp [Abp.zero_potentialForm]

theorem shifted_comparison (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) {u v G : M → ℝ} {b c A : ℝ}
    (hs : 0 < s) (hu : solution n hw hw u (fun x => F x + s*u x) b)
    (hv : solution n hw hw v (fun x => G x + s*v x) c)
    (ha : ∀ x, |F x - G x| ≤ A) (x : M) :
    |(s*u x+b)-(s*v x+c)| ≤ A := by
  obtain ⟨_,_,_,_,h⟩ := common_frames hd hJ hw hw
  obtain ⟨_,hA⟩ := h u _ b hu
  obtain ⟨_,hB⟩ := h v _ c hv
  obtain ⟨y,hy,_,hy'⟩ := density_comparison (frame_differentiable hJ)
    (fun p => frame_square hJ p (mem_extChartAt_target p)) hA hB
  obtain ⟨z,hz,_,hz'⟩ := density_comparison (frame_differentiable hJ)
    (fun p => frame_square hJ p (mem_extChartAt_target p)) hB hA
  exact abs_le.mpr
    ⟨by linarith only [hz', (abs_le.mp (ha z)).2,mul_le_mul_of_nonneg_left (hz x) hs.le],
     by linarith only [hy', (abs_le.mp (ha y)).1,mul_le_mul_of_nonneg_left (hy x) hs.le]⟩

theorem path_data_bound (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) {u : M → ℝ} {b A : ℝ}
    (hs : 0 < s) (hu : solution n hw hw u (fun x => F x + s*u x) b)
    (ha : ∀ x, |F x| ≤ A) (x : M) : |F x + s*u x| ≤ 3*A := by
  have hv : solution n hw hw 0 (fun p => 0 + s*(0 : M → ℝ) p) 0 := by
    refine ⟨contMDiff_const,?_,?_,?_⟩
    · simp [Pi.zero_def]
    · intro p X hX
      rw [Abp.zero_potentialForm]
      exact center_positive hw p X hX
    · intro p
      simp [Abp.zero_potentialForm]
  have hh (y : M) : |s*u y+b| ≤ A := by
    simpa using shifted_comparison hd hJ hw (G:=fun _ => 0) hs hu hv
      (fun z => by simpa using ha z) y
  obtain ⟨q,_,hq⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hu.1.continuous.continuousOn
  have hq' : u q = 0 := by
    have hmax : IsGreatest (range u) (u q) := ⟨mem_range_self q,by
      rintro _ ⟨z,rfl⟩
      exact hq (mem_univ z)⟩
    exact hmax.csSup_eq.symm.trans hu.2.1
  have hb := hh q
  rw [hq',mul_zero,zero_add] at hb
  refine (abs_add_le _ _).trans ?_
  have hux : |s*u x| ≤ A+A := by
    simpa using (abs_sub (s*u x+b) b).trans (add_le_add (hh x) hb)
  linarith only [ha x,hux]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]

/-- Openness along tF with s>0 fixed. The potential returned by the
Banach-space argument initially has only two continuous derivatives. -/
theorem path_open (hd : finrank ℝ E = 2*n) (hn : 0 < n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hs : 0 < s) (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F) :
    IsOpen (parameters n hw s F) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨φ,b,hφ,hsol⟩
  have hΩ := solution_background hJ hw hw hφ hsol
  have ho := Auxiliary.relative_open hd hn hJ hΩ hs F hF
  have hlim : Tendsto (fun r : Icc (0:ℝ) 1 ↦ (r:ℝ)-t) (𝓝 t) (𝓝 0) := by
    simpa using ((continuous_subtype_val.tendsto t).sub_const (t:ℝ))
  filter_upwards [hlim.eventually ho] with r hr
  obtain ⟨ψ,hψ,hvol⟩ := hr
  have hh : ContMDiff I₀ 𝓘(ℝ) 2 (φ+ψ) := hsol.1.add hψ
  have hev (p : M) : realWedge (potentialForm (φ+ψ) (inFrame J) (atCenter ωg) p)
      (potentialForm_skew _ _ _ p (center_skew hw p)) ^ n =
      Real.exp ((r:ℝ)*F p+s*(φ+ψ) p+b) • realWedge (atCenter ωg p) (center_skew hw p) ^ n := by
    simpa only [combined_form hJ ωg hsol.1 hψ p,liftForms_center,hsol.2.2.2 p,
      smul_smul,← Real.exp_add,
      show ((r:ℝ)-t)*F p+s*ψ p+((t:ℝ)*F p+s*φ p+b) =
        (r:ℝ)*F p+s*(φ+ψ) p+b by rw [Pi.add_apply]; ring] using hvol p
  obtain ⟨d,_,hnew⟩ := normalize_equation_two hd hJ hw hw hh
    (F:=fun p => (r:ℝ)*F p+s*(φ+ψ) p) (b:=b) hev
  let u := fun p => (φ+ψ) p-d
  have hv : solution n hw hw u (fun p => (r:ℝ)*F p+s*u p) (b+s*d) := by
    refine ⟨hnew.1,hnew.2.1,hnew.2.2.1,fun p => ?_⟩
    simpa only [u,show (r:ℝ)*F p+s*((φ+ψ) p-d)+(b+s*d) = (r:ℝ)*F p+s*(φ+ψ) p+b
      by ring] using hnew.2.2.2 p
  exact ⟨u,b+s*d,smooth_solution s hd hn hJ hw hw (contMDiff_const.mul hF) hv,hv⟩

end MAKH.AB.Auxiliary
