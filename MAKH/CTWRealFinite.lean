module

public import MAKH.CTWPathCompact

@[expose] public section

noncomputable section
open Bundle Filter Topology Set Metric
open scoped Manifold ContDiff
namespace MAKH.CTW
open MAKH.Intrinsic MAKH.AH MAKH.Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- A uniform modulus at only the terminal order keeps that order of
continuous differentiability at the limit. -/
theorem finite_order_limit {u : ℕ → E → F} {v : E → F} {m : ℕ} (hm : 0 < m)
    (hc : IsCompact K) (hv : Convex ℝ K)
    (hs : ∀ i, ∀ x ∈ K, ContDiffAt ℝ ∞ (u i) x)
    (ht : ∀ x ∈ interior K, Tendsto (fun i ↦ u i x) atTop (𝓝 (v x)))
    (hb : ∀ k ≤ m, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (u i) x‖ ≤ C)
    (heq : ∀ σ : ℕ → ℕ, UniformEquicontinuous
      (fun i (x : K) ↦ iteratedFDeriv ℝ m (u (σ i)) x)) :
    ContDiffOn ℝ m v (interior K) := by
  have fd (m : ℕ) : FiniteDimensional ℝ (E [×m]→L[ℝ] F) := by
    induction m with
    | zero => exact (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearEquiv.finiteDimensional
    | succ m ih =>
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) ↦ E) F).symm.toLinearEquiv.finiteDimensional
  let P := fun k ↦ ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ x ∈ interior K,
    Tendsto (fun i ↦ iteratedFDeriv ℝ k (u (σ i)) x) atTop (𝓝 (iteratedFDeriv ℝ k v x))
  have step (k : ℕ) (hk : k < m) (ih : P k) :
      P (k+1) ∧ ContinuousOn (iteratedFDeriv ℝ (k+1) v) (interior K) ∧
      DifferentiableOn ℝ (iteratedFDeriv ℝ k v) (interior K) := by
    obtain ⟨σ,hσ,ht'⟩ := ih
    obtain ⟨C,_,h₁⟩ := hb (k+1) hk
    let a := fun i ↦ iteratedFDeriv ℝ (k+1) (u (σ i))
    have he : UniformEquicontinuous (fun i (x : K) ↦ a i x) := by
      by_cases h : k+1 = m
      · subst m
        exact heq σ
      obtain ⟨D,hd,h₂⟩ := hb (k+2) (by omega)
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
    have hid (x : E) (hx : x ∈ interior K) : iteratedFDeriv ℝ (k+1) v x = g () x := by
      change L.symm (fderiv ℝ (iteratedFDeriv ℝ k v) x) = _
      rw [(hm x hx).fderiv,L.symm_apply_apply]
    refine ⟨⟨σ ∘ τ,hσ.comp hτ,?_⟩,?_,fun x hx ↦ (hm x hx).differentiableAt.differentiableWithinAt⟩
    · intro x hx
      rw [hid x hx]
      exact (hg ()).tendsto_at (interior_subset hx)
    have hcont : ContinuousOn (g ()) K := (hg ()).continuousOn
      (Eventually.of_forall fun i y hy ↦ ((hs _ y hy).continuousAt_iteratedFDeriv
        (k := k+1) (by simp)).continuousWithinAt).frequently
    exact (hcont.mono interior_subset).congr (fun x hx ↦ hid x hx)
  have hi (k : ℕ) (hk : k ≤ m) : P k := by
    induction k with
    | zero =>
      refine ⟨id,strictMono_id,fun x hx ↦ ?_⟩
      exact ((continuousMultilinearCurryFin0 ℝ E F).symm.continuous.tendsto _).comp (ht x hx)
    | succ k ih => exact (step k hk (ih (by omega))).1
  have hd (k : ℕ) (hk : k < m) :
      DifferentiableOn ℝ (iteratedFDerivWithin ℝ k v (interior K)) (interior K) :=
    (step k hk (hi k hk.le)).2.2.congr (iteratedFDerivWithin_of_isOpen k isOpen_interior)
  refine (contDiffOn_iff_continuousOn_differentiableOn (n := m)
    isOpen_interior.uniqueDiffOn).mpr ⟨?_,fun k hk ↦ hd k (by exact_mod_cast hk)⟩
  intro k hk
  have he : k ≤ m := by exact_mod_cast hk
  cases k with
  | zero => exact (hd 0 hm).continuousOn
  | succ k =>
    exact (step k he (hi k (by omega))).2.1.congr
      (iteratedFDerivWithin_of_isOpen (k+1) isOpen_interior)

end MAKH.CTW
