module

public import DiniEndpoint.ABRescaleResponse
public import DiniEndpoint.ABLocalProfile

/-! Unscaled chart identities for the two successive potentials. -/

@[expose] public section
noncomputable section
open Matrix Set Module Bundle Metric Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff Manifold
namespace MAKH.ABSharp
open MAKH.Frozen MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.Strong MAKH.CTW
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

section Profiles
variable {j : E →L[ℝ] E} {A : E →L[ℝ] E →L[ℝ] ℝ}

def Plane.firstPart (d : Plane j A) (y : E) := d.γ*d.proj y
def Plane.lastPart (d : Plane j A) (y : E) := A y (j y)/2-d.γ*d.proj y

theorem Plane.first_smooth (d : Plane j A) : ContDiff ℝ ∞ d.firstPart := by
  unfold Plane.firstPart Plane.proj
  fun_prop

theorem Plane.last_smooth (d : Plane j A) : ContDiff ℝ ∞ d.lastPart := by
  unfold Plane.lastPart Plane.proj
  fun_prop

theorem Plane.first_homogeneous (d : Plane j A) (s : ℝ) (y : E) :
    d.firstPart (s • y) = d.firstPart y * s^2 := by
  simp only [Plane.firstPart,Plane.proj,map_smul,smul_eq_mul]
  ring

theorem Plane.last_homogeneous (d : Plane j A) (s : ℝ) (y : E) :
    d.lastPart (s • y) = d.lastPart y * s^2 := by
  simp only [Plane.lastPart,Plane.proj,map_smul,_root_.smul_apply,smul_eq_mul]
  ring

end Profiles

section Manifold
variable [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {i₀ : Fin n}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {o : M} {R ε : ℝ} {Ω : ℝ → ℝ} {u F : M → ℝ} {b : ℝ}
  (d : chartDiagonal J ωg u o i₀)

def baseAt (q : ℝ × E) :=
  chartMatrix J ωg o d.v u (chartAt E o o + q.1 • q.2)

def act (f : E → ℝ) := response (inFrame J o) (chartAt E o o) d.v f
def actCut (f : E → ℝ) := act d (fun y => unitBump E y * f y)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] in
theorem on_scale {x y : E} {s : ℝ} (hs : 0 ≤ s) (hy : ‖y‖ ≤ 1) :
    x + s • y ∈ closedBall x s := by
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs]
  exact mul_le_of_le_one_right hs hy

theorem base_smooth (hJ : IsComplexField J) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ u)
    (hs : solution n hw hχ u F b) (hf : Fits E o R)
    (s : ℝ) (hr : s ∈ Icc 0 R) (y : E) (hy : ‖y‖ ≤ 1) :
    ContDiffAt ℝ ∞ (baseAt d) (s,y) := by
  have hz := hf (closedBall_subset_closedBall hr.2 (on_scale hr.1 hy))
  exact (chartMatrix_smooth hJ hu hs d.v hz).comp (s,y)
    (contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_snd))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem act_smooth (hJ : IsComplexField J) (hf : Fits E o R)
    {f : E → ℝ} (hf' : ContDiff ℝ ∞ f)
    (s : ℝ) (hr : s ∈ Icc 0 R) (y : E) (hy : ‖y‖ ≤ 1) :
    ContDiffAt ℝ ∞ (act d f) (s,y) := by
  have hz := hf (closedBall_subset_closedBall hr.2 (on_scale hr.1 hy))
  have hz' : chartAt E o o+s • y ∈ (extChartAt 𝓘(ℝ,E) o).target := by simpa [mfld_simps] using hz
  have ho : IsOpen (extChartAt 𝓘(ℝ,E) o).target := by simpa [mfld_simps] using (chartAt E o).open_target
  exact smooth_response d.v (ho.contDiffOn_iff.mp (hJ.1 o) hz') hf'

theorem pair_formula (hJ : IsComplexField J) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ u)
    (hR : 0 < R) (hf : Fits E o R) (L T : ℕ → ℝ) (k : ℕ) {y : E} (hy : ‖y‖ ≤ 1) :
    let U := normalized u o R (d.model L T)
    let s := radius R k
    let z := chartAt E o o + s • y
    let f := d.firstPart
    let g := d.lastPart
    chartMatrix J ωg o d.v (U k) z =
      baseAt d (s,y) + ((L k - L 0) • act d f (s,y) + (T k - T 0) • act d g (s,y)) ∧
    chartMatrix J ωg o d.v (U (k+1)) z = chartMatrix J ωg o d.v (U k) z +
      ((L (k+1)-L k) • actCut d f (s,y) + (T (k+1)-T k) • actCut d g (s,y)) := by
  intro U s z f g
  have hr := radius_pos hR k
  have hz : z ∈ closedBall (chartAt E o o) s := on_scale hr.le hy
  have hz' := hf (closedBall_subset_closedBall (radius_mem hR k).2 hz)
  have hz'' : z ∈ (extChartAt 𝓘(ℝ,E) o).target := by simpa [mfld_simps] using hz'
  have ho : IsOpen (extChartAt 𝓘(ℝ,E) o).target := by simpa [mfld_simps] using (chartAt E o).open_target
  have hj := (ho.contDiffOn_iff.mp (hJ.1 o) hz'').differentiableAt (by simp)
  have hj' := frame_square hJ o hz''
  have h (p : M → ℝ) (hp : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ p) :
      ContDiffAt ℝ 2 (localPotential E p o) z :=
    (chartAt E o).open_target.contDiffOn_iff.mp
      (potential_smoothOn (hp.of_le (by simp)) o (Subset.refl _)) hz'
  have hs (i : ℕ) := h (U i) (normalized_smooth hR hf hu (d.smooth L T) i)
  obtain ⟨c,c',ha,hb⟩ := normalized_rescaled_germ hR hf u d.toPlane L T k hz
  refine ⟨response_chart hr y d.v hj hj' d.first_smooth d.last_smooth
    (inFrameForm ωg o) (h u hu) (hs k) ha,?_⟩
  exact response_chart hr y d.v hj hj' ((unitBump E).contDiff.mul d.first_smooth)
    ((unitBump E).contDiff.mul d.last_smooth) (inFrameForm ωg o) (hs k) (hs (k+1)) hb


theorem frozen_base (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ u) (hR : 0 < R) (hf : Fits E o R)
    (Ω : ℝ → ℝ) (ε : ℝ) (k : ℕ) (y : E) :
    let L := stretch n Ω R ε
    let T := shrink n Ω R ε
    baseAt d (0,y) + ((L k - L 0) • act d d.firstPart (0,y) +
      (T k - T 0) • act d d.lastPart (0,y)) =
      stretched i₀ (mass Ω R ε k) (fun _ => 1) := by
  intro L T
  have hc := (pair_formula d hJ hu hR hf L T k (y:=0) (by simp)).1
  have hm : chartMatrix J ωg o d.v (normalized u o R (d.model L T) k) (chartAt E o o) =
      stretched i₀ (mass Ω R ε k) (fun _ => 1) :=
    center_matrix hJ hw hR hf hu d Ω ε k
  simp only [smul_zero,add_zero] at hc
  rw [← hm,hc]
  have ha : act d d.firstPart (0,y) = act d d.firstPart (radius R k,0) :=
    response_frozen _ _ _ d.first_smooth d.first_homogeneous _ _
  have hb : act d d.lastPart (0,y) = act d d.lastPart (radius R k,0) :=
    response_frozen _ _ _ d.last_smooth d.last_homogeneous _ _
  rw [ha,hb]
  simp only [baseAt,zero_smul,smul_zero,add_zero]

theorem frozen_step (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ u) (hR : 0 < R) (hf : Fits E o R)
    (Ω : ℝ → ℝ) (ε : ℝ) (k : ℕ) {y : E} (hy : ‖y‖ ≤ 1/2) :
    let L := stretch n Ω R ε
    let T := shrink n Ω R ε
    (L (k+1)-L k) • actCut d d.firstPart (0,y) +
      (T (k+1)-T k) • actCut d d.lastPart (0,y) =
      stretched i₀ (mass Ω R ε (k+1)) (fun _ => 1) -
      stretched i₀ (mass Ω R ε k) (fun _ => 1) := by
  intro L T
  have ha : actCut d d.firstPart (0,y) = act d d.firstPart (0,y) :=
    response_cut_inner _ _ _ d.first_smooth _ hy
  have hb : actCut d d.lastPart (0,y) = act d d.lastPart (0,y) :=
    response_cut_inner _ _ _ d.last_smooth _ hy
  rw [ha,hb,← frozen_base d hJ hw hu hR hf Ω ε (k+1) y,← frozen_base d hJ hw hu hR hf Ω ε k y]
  simp only [L,T,sub_smul]
  abel

end Manifold
end MAKH.ABSharp
