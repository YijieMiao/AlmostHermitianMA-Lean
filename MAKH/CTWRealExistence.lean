module

public import MAKH.CTWRealModulus

@[expose] public section

noncomputable section

open Bundle Filter Topology Set Module
open scoped Manifold ContDiff

namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedRing Y] [NormedAlgebra ℝ Y] [CompleteSpace Y]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [ConnectedSpace M] [T2Space M]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M} {F : M → ℝ}

local notation "I₀" => 𝓘(ℝ,E)

/-- A single local modulus, either for the second derivatives or for
the third derivatives, suffices with the corresponding smooth upgrade.
There are no numerical bounds on the derivatives in this hypothesis. -/
theorem existence_of_modulus {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 3)
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hev : Function.Injective ev) (he : ∀ p, ev 1 p = 1)
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hi : Function.Injective ι)
    (hu : ∀ z, ContMDiff I₀ 𝓘(ℝ) 3 (ev (ι z)))
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hpart : ∀ p : M, ∃ U ∈ 𝓝 p,
      let u := fun x ↦ localPotential E (ev (ι x)) p
      (∀ a, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U,
        ev (T x) q = fderiv ℝ (u x) (chartAt E p q) a) ∧
      (∀ a b, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U,
        ev (T x) q = fderiv ℝ (fderiv ℝ (u x)) (chartAt E p q) a b))
    (hest : ∀ (Ω : TwoField E M) (hΩ : IsPositiveForm J Ω),
      ∃ K : ℝ, 0 < K ∧ ∀ x y, ContMDiff I₀ 𝓘(ℝ) ∞ (ev (ι x)) →
      Canonical n hΩ (ev (ι x)) (ev y) →
        ‖x‖ ≤ K * (‖y‖ + ‖ev (ι x)‖))
    (ha : ∀ f : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ f →
      (∀ (t : Icc (0:ℝ) 1) (φ : M → ℝ) (b : ℝ), ContMDiff I₀ 𝓘(ℝ) m φ →
        solution n hw hw φ (fun p ↦ (t:ℝ)*f p) b → ContMDiff I₀ 𝓘(ℝ) ∞ φ) ∧
      PathModulus m n hw f)
    (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F) :
    ∃! w : (M → ℝ) × ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ w.1 ∧ solution n hw hχ w.1 F w.2 := by
  have hW := mixed_of_partials hd hJ hw ev ι he hmul
    (fun x ↦ (hu x).of_le (by norm_num)) hinc hpart
  have hu' (z : X) : ContMDiff I₀ 𝓘(ℝ) 2 (ev (ι z)) := (hu z).of_le (by norm_num)
  apply two_background hd hJ hw hχ hF
  intro f hf
  obtain ⟨x,hx⟩ := hinc ⟨f,hf⟩
  obtain ⟨hboot,hD⟩ := ha f hf
  have hclosed := closed_of_modulus hm hd hJ hw hf.continuous hD hboot
  suffices ho : IsOpen (Parameters n hw f) by
    have he := IsClopen.eq_univ ⟨hclosed,ho⟩ ⟨_,path_zero hw f⟩
    have h : (⟨1,by simp⟩ : Icc (0:ℝ) 1) ∈ Parameters n hw f := he.symm ▸ mem_univ _
    simpa [Parameters] using h
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨φ,b,hφ,hs⟩
  have ht : ContMDiff I₀ 𝓘(ℝ) ∞ (fun p ↦ (t:ℝ)*f p) :=
    (contMDiff_const (c := (t:ℝ))).mul hf
  let hΩ := solution_background hJ hw hw hφ hs
  have hW' := mixed_at_solution hJ hw ev ι hmul hu' hinc hW ht hφ hs
  have ho := smooth_relative_open hd hJ hΩ ev ι hev he hmul hi hu' hinc hW' (hest _ hΩ)
  have hlim : Tendsto (fun r : Icc (0:ℝ) 1 ↦ ((r:ℝ)-t) • ι x) (𝓝 t) (𝓝 0) := by
    simpa using (((continuous_subtype_val.tendsto t).sub_const (t:ℝ)).smul_const (ι x))
  filter_upwards [hlim.eventually ho] with r hr
  have heq : (ev (((r:ℝ)-t) • ι x) : M → ℝ) = fun p ↦ ((r:ℝ)-t)*f p := by
    funext p
    rw [map_smul,ContinuousMap.smul_apply,hx]
    rfl
  have hsm : ContMDiff I₀ 𝓘(ℝ) ∞ (ev (((r:ℝ)-t) • ι x)) := by
    rw [heq]
    exact (contMDiff_const (c := ((r:ℝ)-t))).mul hf
  obtain ⟨z,c,hz⟩ := hr hsm
  obtain ⟨u,hu'',hs'⟩ := relative_step hd hJ hw (t:ℝ) (r:ℝ) hφ hs (hu z) (c := c) (by
    intro _Ω _hΩ p
    exact (hz p).trans (by rw [congrFun heq p]))
  exact ⟨u,b+c,hboot r _ _ (hu''.of_le (by exact_mod_cast hm')) hs',hs'⟩

end MAKH.CTW
