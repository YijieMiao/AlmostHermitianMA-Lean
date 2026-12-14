module

public import MAKH.AscoliSolution

@[expose] public section

/-!
# Compactness in the smooth topology for the CTW continuity argument

One fixed subsequence suffices for the values and the first two derivatives.
For each higher order separately, compactness and uniqueness of derivatives
identify the next derivative of that same limit.
-/

noncomputable section
open Bundle Filter Topology Set Metric
open scoped Manifold ContDiff
namespace MAKH.CTW
open MAKH.Intrinsic MAKH.AH MAKH.Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E}

/-- An upper bound at the next order controls a common modulus. -/
theorem derivative_family_equicontinuous
    {u : ℕ → E → F} (hK : Convex ℝ K)
    (hd : ∀ i, ∀ x ∈ K, DifferentiableAt ℝ (u i) x)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ i, ∀ x ∈ K, ‖fderiv ℝ (u i) x‖ ≤ C) :
    UniformEquicontinuous (fun i (x : K) ↦ u i x) := by
  apply LipschitzWith.uniformEquicontinuous _ ⟨C,hc⟩
  intro i
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,Subtype.dist_eq,dist_eq_norm]
  exact hK.norm_image_sub_le_of_norm_fderiv_le (hd i) (hb i) y.property x.property

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Uniform bounds on each positive order imply that any pointwise limit
in the interior has derivatives of all orders there. -/
theorem smooth_of_bounds {u : ℕ → E → F} {v : E → F}
    (hc : IsCompact K) (hv : Convex ℝ K)
    (hs : ∀ i, ∀ x ∈ K, ContDiffAt ℝ ∞ (u i) x)
    (ht : ∀ x ∈ interior K, Tendsto (fun i ↦ u i x) atTop (𝓝 (v x)))
    (hb : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ K, ‖iteratedFDeriv ℝ (k+1) (u i) x‖ ≤ C) :
    ContDiffOn ℝ ∞ v (interior K) := by
  have fd (m : ℕ) : FiniteDimensional ℝ (E [×m]→L[ℝ] F) := by
    induction m with
    | zero => exact (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearEquiv.finiteDimensional
    | succ m ih =>
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) ↦ E) F).symm.toLinearEquiv.finiteDimensional
  let P := fun k ↦ ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ x ∈ interior K,
    Tendsto (fun i ↦ iteratedFDeriv ℝ k (u (σ i)) x) atTop (𝓝 (iteratedFDeriv ℝ k v x))
  have step (k : ℕ) (ih : P k) :
      P (k+1) ∧ DifferentiableOn ℝ (iteratedFDeriv ℝ k v) (interior K) := by
    obtain ⟨σ,hσ,ht'⟩ := ih
    obtain ⟨C,_,h₁⟩ := hb k
    obtain ⟨D,hd,h₂⟩ := hb (k+1)
    let a := fun i ↦ iteratedFDeriv ℝ (k+1) (u (σ i))
    have he : UniformEquicontinuous (fun i (x : K) ↦ a i x) := by
      apply derivative_family_equicontinuous hv _ hd
      · intro i x hx
        dsimp [a]
        rw [norm_fderiv_iteratedFDeriv]
        exact h₂ (σ i) x hx
      · intro i x hx
        exact (hs (σ i) x hx).differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top _)
    let := fd (k+1)
    obtain ⟨τ,hτ,_,_,g,hg⟩ := finite_ascoli (ι := Unit) (K := fun _ ↦ K)
      (u := fun i _ ↦ a i) (β := fun _ ↦ 0) (B := 0)
      (fun _ ↦ hc) (fun _ ↦ by simp) (fun i _ ↦ h₁ (σ i)) (fun _ ↦ he)
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) ↦ E) F
    have hlim : TendstoUniformlyOn (fun i ↦ fderiv ℝ (iteratedFDeriv ℝ k (u (σ (τ i)))))
        (fun x ↦ L (g () x)) atTop (interior K) := by
      exact L.isometry.uniformContinuous.comp_tendstoUniformlyOn ((hg ()).mono interior_subset)
    have hm (x : E) (hx : x ∈ interior K) : HasFDerivAt (iteratedFDeriv ℝ k v) (L (g () x)) x :=
      hasFDerivAt_of_tendstoUniformlyOn (f := fun i ↦ iteratedFDeriv ℝ k (u (σ (τ i))))
        isOpen_interior hlim (fun i y hy ↦
          ((hs (σ (τ i)) y (interior_subset hy)).differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top _)).hasFDerivAt)
        (fun y hy ↦ (ht' y hy).comp hτ.tendsto_atTop) hx
    refine ⟨⟨σ ∘ τ,hσ.comp hτ,?_⟩,fun x hx ↦ (hm x hx).differentiableAt.differentiableWithinAt⟩
    intro x hx
    have h : iteratedFDeriv ℝ (k+1) v x = g () x := by
      change L.symm (fderiv ℝ (iteratedFDeriv ℝ k v) x) = _
      rw [(hm x hx).fderiv,L.symm_apply_apply]
    rw [h]
    exact (hg ()).tendsto_at (interior_subset hx)
  have hi (k : ℕ) : P k := by
    induction k with
    | zero =>
      refine ⟨id,strictMono_id,fun x hx ↦ ?_⟩
      exact ((continuousMultilinearCurryFin0 ℝ E F).symm.continuous.tendsto _).comp (ht x hx)
    | succ k ih => exact (step k ih).1
  have he (k : ℕ) : DifferentiableOn ℝ (iteratedFDerivWithin ℝ k v (interior K)) (interior K) :=
    (step k (hi k)).2.congr (iteratedFDerivWithin_of_isOpen k isOpen_interior)
  exact (contDiffOn_iff_continuousOn_differentiableOn (n := ⊤) isOpen_interior.uniqueDiffOn).mpr
    ⟨fun k _ ↦ (he k).continuousOn,fun k _ ↦ he k⟩

end MAKH.CTW
