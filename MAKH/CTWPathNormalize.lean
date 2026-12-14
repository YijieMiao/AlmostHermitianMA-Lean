module

public import MAKH.CTWPathBackground

@[expose] public section

/-!
# Adding corrections to the original potential and restoring normalization
-/

noncomputable section

open Bundle Filter Topology Set Module
open scoped Manifold ContDiff
namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {φ ψ F : M → ℝ} {b : ℝ}

/-- An additive constant has no effect even with variable almost complex
structure. This uses the total Fréchet derivative of a constant translate. -/
theorem translate_form (φ : M → ℝ) (J : EndField E M) (ωg : TwoField E M) (c : ℝ) (p : M) :
    potentialForm (fun x ↦ φ x - c) (inFrame J) (atCenter ωg) p =
    potentialForm φ (inFrame J) (atCenter ωg) p := by
  have he : dc (inFrame J p) (localPotential E (fun x ↦ φ x - c) p) =
      dc (inFrame J p) (localPotential E φ p) := by
    funext x
    simp only [dc,localPotential,Function.comp_def,fderiv_sub_const]
  ext X Y
  simp only [potentialForm_apply,complexHessian,type11,ddc,he]

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The local equation at the perturbed background is the equation for
the sum of potentials in the original geometry. -/
theorem combined_form (hJ : IsComplexField J) (ωg : TwoField E M)
    (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 φ) (hψ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 ψ) (p : M) :
    potentialForm ψ (inFrame J)
      (atCenter (liftForms (potentialForm φ (inFrame J) (atCenter ωg)))) p =
    potentialForm (φ + ψ) (inFrame J) (atCenter ωg) p := by
  have h {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 u) :=
    (chartAt E p).open_target.contDiffOn_iff.mp
      (potential_smoothOn hu p (Subset.refl _)) (mem_chart_target E p)
  ext X Y
  have he := complexHessian_sub (h (hφ.add hψ)) (h hψ) (frame_differentiable hJ p) X Y
  have hf : (fun z ↦ localPotential E (φ+ψ) p z - localPotential E ψ p z) =
      localPotential E φ p := by
    ext z
    simp [localPotential]
  rw [hf] at he
  rw [potentialForm_apply,liftForms_center,potentialForm_apply,potentialForm_apply,he]
  ring

variable [FiniteDimensional ℝ E] [CompactSpace M] [ConnectedSpace M] {n : ℕ}

/-- Restore the supremum normalization while preserving C³ and prove
admissibility from the scalar equation. -/
theorem normalize_equation (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 φ)
    (he : ∀ p, realWedge (potentialForm φ (inFrame J) (atCenter ωg) p)
      (potentialForm_skew φ _ _ p (center_skew hw p)) ^ n =
      Real.exp (F p + b) • realWedge (atCenter χ p) (center_skew hχ p) ^ n) :
    ∃ c : ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 (fun p ↦ φ p - c) ∧
      solution n hw hχ (fun p ↦ φ p - c) F b := by
  obtain ⟨q,_,hq⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hu.continuous.continuousOn
  have hp := admissible_of_equation hd hJ hw hχ (hu.of_le (by norm_num)) he
  have h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 (fun p ↦ φ p - φ q) := hu.sub contMDiff_const
  refine ⟨φ q,h,h.of_le (by norm_num),?_,?_,?_⟩
  · apply IsGreatest.csSup_eq
    refine ⟨⟨q,sub_self _⟩,?_⟩
    rintro _ ⟨p,rfl⟩
    exact sub_nonpos.mpr (hq (mem_univ p))
  · intro p
    rw [translate_form]
    exact hp p
  · intro p
    simpa only [translate_form] using he p

/-- A local relative solution gives a normalized C³ solution of (6.1)
at the new parameter. Neither normalization nor positivity of the
relative solution is assumed. -/
theorem relative_step (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (t r : ℝ)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ)
    (hs : solution n hw hw φ (fun p ↦ t * F p) b)
    (hv : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 ψ) {c : ℝ}
    (he : let Ω := liftForms (potentialForm φ (inFrame J) (atCenter ωg))
          let hΩ := solution_background hJ hw hw hu hs
          ∀ p, realWedge (potentialForm ψ (inFrame J) (atCenter Ω) p)
            (potentialForm_skew ψ _ _ p (center_skew hΩ p)) ^ n =
          Real.exp ((r-t) * F p + c) • realWedge (atCenter Ω p) (center_skew hΩ p) ^ n) :
    ∃ u : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 u ∧
      solution n hw hw u (fun p ↦ r * F p) (b+c) := by
  have h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 (φ+ψ) := (hu.of_le (by simp)).add hv
  have hvol (p : M) : realWedge (potentialForm (φ+ψ) (inFrame J) (atCenter ωg) p)
      (potentialForm_skew _ _ _ p (center_skew hw p)) ^ n =
      Real.exp (r * F p + (b+c)) • realWedge (atCenter ωg p) (center_skew hw p) ^ n := by
    have he' := he p
    simpa only [combined_form hJ ωg hs.1 (hv.of_le (by norm_num : (2:ℕ∞ω) ≤ 3)) p,
      liftForms_center,hs.2.2.2 p,smul_smul,← Real.exp_add,
      show (r-t)*F p+c+(t*F p+b) = r * F p+(b+c) by ring] using he'
  obtain ⟨d,hd',hs'⟩ := normalize_equation (F := fun p ↦ r * F p) (b := b+c)
    hd hJ hw hw h hvol
  exact ⟨_,hd',hs'⟩

end MAKH.CTW
