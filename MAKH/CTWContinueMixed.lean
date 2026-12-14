module

public import MAKH.CTWPathAtlas

@[expose] public section

noncomputable section

open Bundle Filter Topology Set Module
open scoped Manifold ContDiff

namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedRing Y] [NormedAlgebra ℝ Y]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M} {φ F : M → ℝ} {b : ℝ}

/-- Only the initial background needs a bounded mixed product. At a
smooth solution translate the homogeneous coordinate by the potential
and multiply by the reciprocal smooth volume ratio. -/
theorem mixed_at_solution (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hu : ∀ z, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 (ev (ι z)))
    (hinc : ∀ v : C^∞⟮𝓘(ℝ,E),M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hW : MixedVolume n hw ev ι) (hF : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ F)
    (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ φ) (hs : solution n hw hw φ F b) :
    MixedVolume n (solution_background hJ hw hw hφ hs) ev ι := by
  obtain ⟨W,hW⟩ := hW
  obtain ⟨x,hx⟩ := hinc ⟨φ,hφ⟩
  have hc : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (fun p ↦ Real.exp (-(F p + b))) :=
    Real.contDiff_exp.comp_contMDiff (hF.add (contMDiff_const (c := b))).neg
  obtain ⟨y,hy⟩ := hinc ⟨_,hc⟩
  let P := ContinuousLinearMap.fst ℝ ℝ X
  let Q := ContinuousLinearMap.snd ℝ ℝ X
  let T := P.prod (P.smulRight x + Q)
  let R := W.compContinuousLinearMap (fun _ ↦ T)
  refine ⟨(ContinuousLinearMap.mul ℝ Y (ι y)).compContinuousMultilinearMap R, ?_⟩
  intro z p
  have hz : (ev (ι (x + z)) : M → ℝ) = φ + ⇑(ev (ι z)) := by
    ext q
    rw [map_add,map_add,ContinuousMap.add_apply,hx]
    rfl
  have h := hW (x + z) p
  have hy' : ev (ι y) p = Real.exp (-(F p + b)) := hy p
  have ht : T (1,z) = (1,x+z) := by
    change ((1:ℝ), (1:ℝ) • x + z) = _
    rw [one_smul]
  simp only [hz] at h
  have hm : ((ContinuousLinearMap.mul ℝ Y (ι y)).compContinuousMultilinearMap R)
      (fun _ ↦ (1,z)) = ι y * W (fun _ ↦ T (1,z)) := rfl
  simp only [hm,
    ht, hmul, hy', combined_form hJ ωg hs.1 (hu z) p, liftForms_center, h, hs.2.2.2 p, smul_smul]
  rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end MAKH.CTW
