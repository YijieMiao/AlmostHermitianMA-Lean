module

public import MAKH.KahlerMassTensor

@[expose] public section
noncomputable section

open Bundle Manifold Set Filter
open MAKH.Riemannian MAKH.AH MAKH.Intrinsic MAKH.Chart
open scoped ContDiff Manifold Topology

namespace MAKH.KahlerMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Differentiating the coordinate intertwining relation once.
This calculation uses the full two-jet of the change of coordinates. -/
theorem intertwining_derivative {I : E → E →L[ℝ] E} {z : E} {F : E → V} {j₀ : V →L[ℝ] V}
    (hi : DifferentiableAt ℝ I z) (hf : ContDiffAt ℝ 2 F z)
    (he : ∀ᶠ y in 𝓝 z, ∀ X, fderiv ℝ F y (I y X) = j₀ (fderiv ℝ F y X)) (X Y : E) :
    fderiv ℝ F z (fderiv ℝ I z X Y) =
      j₀ (fderiv ℝ (fderiv ℝ F) z X Y) - fderiv ℝ (fderiv ℝ F) z X (I z Y) := by
  have hdf := (hf.fderiv_right (m:=1) le_rfl).differentiableAt_one
  have h : (fun y => fderiv ℝ F y (I y Y)) =ᶠ[𝓝 z]
      j₀ ∘ (fun y => fderiv ℝ F y Y) := he.mono fun _ hy => hy Y
  have hd := DFunLike.congr_fun (h.fderiv_eq (𝕜:=ℝ)) X
  rw [fderiv_clm_apply hdf (hi.clm_apply (differentiableAt_const _)),
    fderiv_clm_apply hi (differentiableAt_const _),
    fderiv_comp z j₀.differentiableAt (hdf.clm_apply (differentiableAt_const _)),
    j₀.fderiv, fderiv_clm_apply hdf (differentiableAt_const _)] at hd
  simp only [fderiv_const_apply,ContinuousLinearMap.comp_apply,_root_.add_apply,
    _root_.zero_apply,ContinuousLinearMap.flip_apply,map_zero,zero_add] at hd
  exact eq_sub_of_add_eq (by simpa only [add_comm] using hd)

/-- A real C² change of coordinates intertwining a variable almost-complex
structure with a constant one forces its Nijenhuis tensor to vanish.
Injectivity suffices to transfer the equality back. -/
theorem nijenhuis_vanish {I : E → E →L[ℝ] E} {z : E} {F : E → V} {j₀ : V →L[ℝ] V}
    (hi : DifferentiableAt ℝ I z) (hf : ContDiffAt ℝ 2 F z)
    (hinj : Function.Injective (fderiv ℝ F z))
    (he : ∀ᶠ y in 𝓝 z, ∀ X, fderiv ℝ F y (I y X) = j₀ (fderiv ℝ F y X)) (X Y : E) :
    nijenhuis I z X Y = 0 := by
  have hs := hf.isSymmSndFDerivAt (by simp)
  have hd := intertwining_derivative hi hf he
  apply hinj
  simp only [nijenhuis, map_zero, he.self_of_nhds, map_sub, hd]
  rw [hs (I z X) Y, hs (I z Y) X, hs (I z X) (I z Y), hs X Y]
  abel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {J : EndField E M}

local notation "I₀" => 𝓘(ℝ,E)

/-- The ambient smooth atlas need not itself be holomorphic.
In each centered real chart use the coordinate expression of a local
holomorphic chart into a normed target with constant complex structure. -/
theorem nijenhuis_zero_of_holomorphic (hj : IsComplexField J)
    (h : ∀ p : M, ∃ (F : E → V) (j₀ : V →L[ℝ] V),
      ContDiffAt ℝ 2 F (chartAt E p p) ∧
      Function.Injective (fderiv ℝ F (chartAt E p p)) ∧
      ∀ᶠ z in 𝓝 (chartAt E p p), ∀ X,
        fderiv ℝ F z (inFrame J p z X) = j₀ (fderiv ℝ F z X)) :
    NijenhuisZero J := by
  intro p X Y
  obtain ⟨F,j₀,hF,hi,he⟩ := h p
  have hJ := ((hj.1 p).contDiffAt (extChartAt_target_mem_nhds p)).differentiableAt (by simp)
  exact nijenhuis_vanish hJ hF hi he X Y

/-- Special case in which the frame itself comes from holomorphic coordinates. -/
theorem nijenhuis_zero_of_constant
    (h : ∀ p : M, ∀ z ∈ (extChartAt I₀ p).target,
      ∃ j₀, ∀ᶠ y in 𝓝 z, inFrame J p y = j₀) : NijenhuisZero J := by
  intro p X Y
  obtain ⟨j₀,hj⟩ := h p (extChartAt I₀ p p)
    (mem_of_mem_nhds (extChartAt_target_mem_nhds (I:=I₀) p))
  have he : inFrame J p =ᶠ[𝓝 (chartAt E p p)] (fun _ => j₀) := hj
  rw [nijenhuis,he.fderiv_eq]
  simp

end MAKH.KahlerMass
