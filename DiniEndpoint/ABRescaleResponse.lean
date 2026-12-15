module

public import DiniEndpoint.ABRescaleJet
public import DiniEndpoint.ABLocalGerm

/-! The two consecutive chart matrices in terms of four fixed unit profiles. -/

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
variable {J : E → E →L[ℝ] E} {o : E} {f g : E → ℝ}

theorem response_linear (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (a b : ℝ) (v : Fin n → E) (q : ℝ × E) :
    response J o v (a • f + b • g) q = a • response J o v f q + b • response J o v g q := by
  have hh (a : ℝ) (f : E → ℝ) :
      fderiv ℝ (a • f) = a • fderiv ℝ f := fderiv_const_smul_field a
  have h : fderiv ℝ (a • f + b • g) = a • fderiv ℝ f + b • fderiv ℝ g := by
    funext x
    rw [fderiv_add (f:=a • f) (g:=b • g) (((hf.const_smul a).differentiable (by simp)) x)
      (((hg.const_smul b).differentiable (by simp)) x),hh,hh]
    rfl
  have hd (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (a : ℝ) :
      DifferentiableAt ℝ (a • fderiv ℝ f) q.2 :=
    (hf.contDiffAt.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp) |>.const_smul a
  ext i k
  apply Complex.ext <;> simp only [response,of_apply,profileValue,h,fderiv_add (hd f hf a) (hd g hg b),
    fderiv_const_smul_field (𝕜:=ℝ) (f:=fderiv ℝ f) a,fderiv_const_smul_field (𝕜:=ℝ) (f:=fderiv ℝ g) b,
    Pi.add_apply,Pi.smul_apply,_root_.add_apply,_root_.smul_apply,Matrix.smul_apply,Matrix.add_apply,
    Complex.smul_re,Complex.smul_im,Complex.add_re,Complex.add_im,smul_eq_mul] <;> ring

theorem response_chart {s a b c : ℝ} (hs : 0 < s) (y : E) (v : Fin n → E)
    (hj : DifferentiableAt ℝ J (o+s • y)) (hj' : ∀ X, J (o+s • y) (J (o+s • y) X) = -X)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (bg : E → Tensor E) {u w : E → ℝ} (hu : ContDiffAt ℝ 2 u (o+s • y))
    (hw : ContDiffAt ℝ 2 w (o+s • y))
    (he : w =ᶠ[𝓝 (o+s • y)] fun x => u x +
      s^2*(a*f (s⁻¹ • (x-o)) + b*g (s⁻¹ • (x-o))) + c) :
    entries (J (o+s • y)) (localForm J bg w (o+s • y)) v =
      entries (J (o+s • y)) (localForm J bg u (o+s • y)) v +
      (a • response J o v f (s,y) + b • response J o v g (s,y)) := by
  let p := scaledProfile o s (a • f + b • g)
  let z := o+s • y
  have hx : (fun x => w x-u x) =ᶠ[𝓝 z] (fun x => p x + c) := by
    filter_upwards [he] with x hx
    rw [hx]
    simp only [p,scaledProfile,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hl : dc J (fun x => w x-u x) =ᶠ[𝓝 z] dc J p := by
    filter_upwards [hx.fderiv (𝕜:=ℝ)] with x h
    unfold dc
    rw [h, fderiv_add_const]
  have hm (X Y : E) : complexHessian J w z X Y =
      complexHessian J u z X Y + complexHessian J p z X Y := by
    have h : complexHessian J (fun x => w x-u x) z X Y = complexHessian J p z X Y := by
      simp only [complexHessian,type11,ddc,hl.fderiv_eq]
    rw [complexHessian_sub hw hu hj] at h
    linarith only [h]
  rw [← response_linear hf hg,← profile_response (f:=a • f + b • g) hs y v hj hj'
    ((hf.const_smul a).add (hg.const_smul b))]
  ext i k
  apply Complex.ext <;> simp only [entries,of_apply,Matrix.add_apply,Complex.add_re,Complex.add_im,
    localForm_apply,Pi.zero_apply,_root_.zero_apply,zero_add]
  all_goals
    simp only [z,p] at hm
    rw [hm,add_assoc]

end Profiles

section Manifold
variable [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {o : M} {R ε : ℝ} {Ω : ℝ → ℝ} {u F : M → ℝ} {b : ℝ}

theorem chartMatrix_smooth (hJ : IsComplexField J) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ u)
    (hs : solution n hw hχ u F b) (v : Fin n → E)
    {z : E} (hz : z ∈ (chartAt E o).target) :
    ContDiffAt ℝ ∞ (chartMatrix J ωg o v u) z := by
  have hz' : z ∈ (extChartAt 𝓘(ℝ,E) o).target := by simpa [mfld_simps] using hz
  have ho : IsOpen (extChartAt 𝓘(ℝ,E) o).target := by simpa [mfld_simps] using (chartAt E o).open_target
  have hj := ho.contDiffOn_iff.mp (hJ.1 o) hz'
  have ha := ho.contDiffOn_iff.mp ((solution_background hJ hw hχ hu hs).1 o) hz'
  have h : ContDiffAt ℝ ∞ (chartForm J ωg o u) z := by
    apply ha.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hz'] with t ht
    exact (liftForms_chart hJ hs.1 ωg o ht).symm
  exact smooth_array (fun i k => smooth_entry hj h v i k)

end Manifold
end MAKH.ABSharp
