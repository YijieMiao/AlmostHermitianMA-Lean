module

public import MAKH.KahlerMassBalance
public import MAKH.CTWRealSolve
public import MAKH.AlmostComparison
public import Mathlib.Geometry.Manifold.SmoothApprox

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti TauCeti.Manifold Set Filter
open MAKH.Riemannian MAKH.AH MAKH.Intrinsic
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace MAKH.KahlerMass

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {J : EndField E M} {ωg : TwoField E M} {φ : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 400000


variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
variable [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E
  (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] [IsRiemannianManifold 𝓘(ℝ,E) M]
  [CompactSpace M] [ConnectedSpace M] {n : ℕ} {F : M → ℝ} {b : ℝ}


/-- Comparison at extrema for the two solutions bounds the error in
their additive constants by the uniform error in their log data. -/
theorem mass_sandwich (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hi : NijenhuisZero J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hcl : Closed ωg) (hf : Continuous F) (hs : solution n hw hw φ F b)
    {r : ℝ} (hr : 0 < r) :
    Real.exp (-r) * mass hd hj hw (fun x => F x + b) <
      integralTopForm (orientation hd hj hw) ((back hw).wedgePow n).1 ∧
    integralTopForm (orientation hd hj hw) ((back hw).wedgePow n).1 <
      Real.exp r * mass hd hj hw (fun x => F x + b) := by
  obtain ⟨G,hG,_⟩ := hf.exists_contMDiff_approx I₀ ⊤ (ε:=fun _ => r/3)
    continuous_const (fun _ => div_pos hr (by norm_num))
  have hclose (x) : -(r/3) < G x - F x ∧ G x - F x < r/3 :=
    abs_lt.mp (by simpa only [Real.dist_eq] using hG x)
  obtain ⟨u,c,hu,hsu⟩ := CTW.smooth_exists hd hn hj hw hw hg G G.contMDiff
  obtain ⟨_,_,_,_,hcoord⟩ := common_frames hd hj hw hw
  obtain ⟨_,ha⟩ := hcoord _ _ _ hs
  obtain ⟨_,hd'⟩ := hcoord _ _ _ hsu
  have hmass := mass_smooth_solution hd hj hi hw hcl hu hsu hn
  have hJJ := fun p => frame_square hj p (mem_extChartAt_target p)
  have hgc : Continuous (fun x => G x + c) := G.contMDiff.continuous.add continuous_const
  have hfb : Continuous (fun x => F x + b) := hf.add continuous_const
  rw [← hmass,← mass_shift,← mass_shift]
  constructor
  · obtain ⟨x,_,_,hx⟩ := density_comparison (frame_differentiable hj) hJJ ha hd'
    apply mass_strict_mono hd hn hj hw (hfb.add continuous_const) hgc
    intro y
    change F y + b + -r < G y + c
    linarith only [hr,hx,(hclose x).2,(hclose y).1]
  · obtain ⟨x,_,_,hx⟩ := density_comparison (frame_differentiable hj) hJJ hd' ha
    apply mass_strict_mono hd hn hj hw hgc (hfb.add continuous_const)
    intro y
    change G y + c < F y + b + r
    linarith only [hr,hx,(hclose x).1,(hclose y).2]

/-- Equality of total masses for every classical solution, before imposing any
normalization condition on the prescribed density. -/
theorem mass_classical (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hi : NijenhuisZero J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hcl : Closed ωg) (hf : Continuous F) (hs : solution n hw hw φ F b) :
    mass hd hj hw (fun x => F x + b) =
      integralTopForm (orientation hd hj hw) ((back hw).wedgePow n).1 := by
  let m := mass hd hj hw (fun x => F x + b)
  have h := fun (r : ℝ) (hr : 0 < r) => mass_sandwich hd hn hj hi hw hg hcl hf hs hr
  have hu : Tendsto (fun r : ℝ => Real.exp r * m) (𝓝[>] 0) (𝓝 m) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun r : ℝ => Real.exp r * m) from
      Real.continuous_exp.mul continuous_const).continuousWithinAt (x:=0) (s:=Ioi 0)
  have hl : Tendsto (fun r : ℝ => Real.exp (-r) * m) (𝓝[>] 0) (𝓝 m) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun r : ℝ => Real.exp (-r) * m) from
      (Real.continuous_exp.comp continuous_neg).mul continuous_const).continuousWithinAt
        (x:=0) (s:=Ioi 0)
  apply le_antisymm
  · apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (h r hr).1.le
  · apply ge_of_tendsto hu
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (h r hr).2.le

/-- Real differential-form version of the classical mass identity. -/
theorem top_power_classical (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hi : NijenhuisZero J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hcl : Closed ωg) (hf : Continuous F) (hs : solution n hw hw φ F b) :
    integralTopForm (orientation hd hj hw) (fun x => (deformed ωg J φ x).wedgePow n) =
      integralTopForm (orientation hd hj hw) ((back hw).wedgePow n).1 := by
  rw [← mass_classical hd hn hj hi hw hg hcl hf hs, mass]
  congr 1
  funext x
  rw [SmoothForm.wedgePow_apply]
  exact wedgePow_of_realWedge (deformed_apply hj hi hw hs.1 x)
    (background_at_center hw x) (hs.2.2.2 x)

/-- Corollary 4.3, normalization step. -/
theorem b_eq_zero (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hi : NijenhuisZero J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hcl : Closed ωg) (hf : Continuous F) (hs : solution n hw hw φ F b)
    (hm : Balanced hd hj hw F) : b = 0 := by
  have he := (mass_classical hd hn hj hi hw hg hcl hf hs).trans hm.symm
  have hfb : Continuous (fun x => F x + b) := hf.add continuous_const
  rcases lt_trichotomy b 0 with hl | hl | hl
  · exact ((mass_strict_mono hd hn hj hw hfb hf (fun _ => add_lt_of_neg_right _ hl)).ne he).elim
  · exact hl
  · exact ((mass_strict_mono hd hn hj hw hf hfb (fun _ => lt_add_of_pos_right _ hl)).ne he.symm).elim

end MAKH.KahlerMass
