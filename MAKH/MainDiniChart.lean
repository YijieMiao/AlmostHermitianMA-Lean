module

public import MAKH.ManuscriptEstimates
public import MAKH.MainDini
public import MAKH.TraceForwardChange

@[expose] public section
open MAKH.Mollify MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint
open Bundle Set Filter Topology Metric
open scoped Manifold ContDiff
noncomputable section
namespace MAKH.PaperOne

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField V M} {ωg χ : TwoField V M}
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 140000

variable {A R : ℝ} {Ω : ℝ → ℝ}

/-- A single modulus controls all pairs under any fixed C² parametrization,
including noninjective ones. The compact set need not be convex. -/
theorem root_dini_pullback_modulus (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R (1/2))
    (γ : V → M) (S : Set V) (hs : IsCompact S)
    (hγ : ∀ z ∈ S, ContMDiffAt I₀ I₀ 2 γ z) :
    ∃ m : ℝ → ℝ, Monotone m ∧ m 0 = 0 ∧
      Tendsto m (𝓝[>] 0) (𝓝 0) ∧
    ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      ∀ x ∈ S, ∀ y ∈ S,
        ‖fderiv ℝ (fderiv ℝ (u ∘ γ)) x - fderiv ℝ (fderiv ℝ (u ∘ γ)) y‖ ≤ m ‖x-y‖ := by
  classical
  obtain ⟨s,r,_,hK⟩ := exists_coordinateCover (E:=V) (M:=M)
  let K := fun a : s => closedBall (chartAt V a.val a.val) (r a.val)
  have htrace : ∀ t : ℝ, 1 ≤ t → DiniAt (scaled t Ω) (R/t) (1/2) →
      ∃ T : ℝ, ∀ (u G : M → ℝ) (b : ℝ) (τ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ G →
        (∀ x, |G x| ≤ A) → IsDataModulus G (scaled t Ω) (R/t) →
        ContMDiff I₀ 𝓘(ℝ) ∞ u → solution n hw hχ u G b →
        TraceDensity n hw hχ u τ → (⨆ x, τ x) ≤ T := by
    intro t _ ht
    by_cases h : ∃ F : M → ℝ, IsDataModulus F (scaled t Ω) (R/t)
    · obtain ⟨_,hr,_,hn',hm,_⟩ := h
      exact Profile.uniform_trace hd hn hJ hw hχ hg A (R/t) (scaled t Ω) hA hr hm hn' ht
    exact ⟨0,fun _ F _ _ _ _ hm ↦ (h ⟨F,hm⟩).elim⟩
  obtain ⟨C,d,m,hC,hd',hm,hsol⟩ :=
    Frozen.root_dini_of_smooth_trace hd hn hJ hw hχ hg hK hA hR hΩ hnn hi
      (CTW.smooth_exists hd hn hJ hw hχ hg) htrace
  let Z := {u : M → ℝ // ∃ (F : M → ℝ) (b : ℝ), solution n hw hχ u F b ∧
    (∀ x, |F x| ≤ A) ∧ IsDataModulus F Ω R}
  let w := fun i : Z => i.val ∘ γ
  let f := fun i : Z => Jet.d2 (w i)
  have hl (z) (hz : z ∈ S) :
      ∃ U ∈ 𝓝 z, (∃ D : ℝ, ∀ i : Z, ∀ x ∈ U, ‖f i x‖ ≤ D) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ i : Z, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ δ → dist (f i x) (f i y) < ε := by
    obtain ⟨a,ha,hz'⟩ := hK.2.2.2 (γ z)
    let e := chartAt V a.val
    let g := e ∘ γ
    have hsm : ContMDiffAt I₀ I₀ 2 e (γ z) :=
      ((contMDiffOn_chart (I:=I₀) (n:=∞) (x:=a.val)).contMDiffAt
        (e.open_source.mem_nhds ha)).of_le (by simp)
    have hdg : ContDiffAt ℝ 2 g z := (hsm.comp z (hγ z hz)).contDiffAt
    have hs' : ∀ᶠ x in 𝓝 z, γ x ∈ e.source :=
      (hγ z hz).continuousAt.eventually (e.open_source.mem_nhds ha)
    have hlocal : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ 2 g x ∧ g x ∈ interior (K a) ∧
        ∀ᶠ y in 𝓝 x, γ y ∈ e.source :=
      (hdg.eventually (by simp)).and
        ((hdg.continuousAt.eventually (isOpen_interior.mem_nhds hz')).and hs'.eventually_nhds)
    obtain ⟨ρ,hρ,hsmall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hlocal
    let U := closedBall z ρ
    let u := fun i : Z => localPotential V i.val a.val
    have he (i : Z) (x) (hx : x ∈ U) : w i =ᶠ[𝓝 x] u i ∘ g := by
      have hx' := hsmall hx
      filter_upwards [hx'.2.2] with y hy
      exact (congrArg i.val (e.left_inv hy)).symm
    refine ⟨U,closedBall_mem_nhds z hρ,
      TraceForward.bounded_equicontinuous_precomp (isCompact_closedBall _ _) (hK.2.1 a).interior
        (fun _ hx ↦ (hsmall hx).1) (fun _ hx ↦ (hsmall hx).2.1) he
        (L:=C) (B:=C) hC.le ?_ ?_⟩
    · intro i x hx
      obtain ⟨F,b,hsi,hF,hmod⟩ := i.property
      obtain ⟨v,c,_,hu,_,_,_,hjet,_⟩ := hsol F hF hmod
      obtain ⟨rfl,rfl⟩ := hu i.val b hsi
      exact ⟨e.open_target.contDiffOn_iff.mp (potential_smoothOn hsi.1 a.val subset_rfl)
        (hK.2.2.1 a (interior_subset hx)),(hjet a x hx).2⟩
    · intro ε hε
      obtain ⟨δ,hδ,hv⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
        (((hm a).eventually (gt_mem_nhds hε)).and (Ioo_mem_nhdsGT hd'))
      refine ⟨δ,hδ,?_⟩
      intro i x hx y hy hxy
      obtain ⟨F,b,hsi,hF,hmod⟩ := i.property
      obtain ⟨v,c,_,hu,_,_,_,_,hm'⟩ := hsol F hF hmod
      obtain ⟨rfl,rfl⟩ := hu i.val b hsi
      by_cases heq : x = y
      · subst y
        exact (dist_eq_norm (Jet.d2 (u i) x) (Jet.d2 (u i) x)).symm.trans_lt
          ((dist_self _).trans_lt hε)
      rw [dist_eq_norm] at hxy
      have hn' := norm_sub_pos_iff.mpr heq
      have hh := hv (show ‖x-y‖ ∈ Ioc 0 δ from ⟨hn',hxy⟩)
      exact (hm' a x hx y hy hn' hh.2.2).trans_lt hh.1
  obtain ⟨m',hmono,h0,hm',hf⟩ := Manuscript.modulus_on_compact hs f hl
  refine ⟨m',hmono,h0,hm',?_⟩
  intro u F b hs' hF hmod x hx y hy
  have h := hf ⟨u,F,b,hs',hF,hmod⟩ x hx y hy
  rw [dist_eq_norm] at h
  exact h

/-- The common modulus persists under any fixed C² parametrization,
including noninjective ones. The compact set need not be convex. -/
theorem root_dini_pullback (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R (1/2))
    (γ : V → M) (S : Set V) (hs : IsCompact S)
    (hγ : ∀ z ∈ S, ContMDiffAt I₀ I₀ 2 γ z) :
    ∃ (r : ℝ) (m : ℝ → ℝ), 0 < r ∧ Monotone m ∧ m 0 = 0 ∧
      Tendsto m (𝓝[>] 0) (𝓝 0) ∧
    ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ < r →
        ‖fderiv ℝ (fderiv ℝ (u ∘ γ)) x - fderiv ℝ (fderiv ℝ (u ∘ γ)) y‖ ≤ m ‖x-y‖ := by
  obtain ⟨m,hm,h0,ht,h⟩ :=
    root_dini_pullback_modulus hd hn hJ hw hχ hg hA hR hΩ hnn hi γ S hs hγ
  exact ⟨1,m,one_pos,hm,h0,ht,fun u F b h₁ h₂ h₃ x hx y hy _ => h u F b h₁ h₂ h₃ x hx y hy⟩

/-- Equicontinuity on every compact subset of every fixed smooth chart
in the maximal atlas of the given manifold. -/
theorem root_dini_chart (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R (1/2))
    (e : OpenPartialHomeomorph M V) (he : e ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (S : Set V) (hs : IsCompact S) (ht : S ⊆ e.target) :
    ∃ (r : ℝ) (m : ℝ → ℝ), 0 < r ∧ Monotone m ∧ m 0 = 0 ∧
      Tendsto m (𝓝[>] 0) (𝓝 0) ∧
    ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ < r →
        ‖fderiv ℝ (fderiv ℝ (u ∘ e.symm)) x -
          fderiv ℝ (fderiv ℝ (u ∘ e.symm)) y‖ ≤ m ‖x-y‖ :=
  root_dini_pullback hd hn hJ hw hχ hg hA hR hΩ hnn hi e.symm S hs
    (fun _ hz => (contMDiffAt_symm_of_mem_maximalAtlas he (ht hz)).of_le (by simp))

/-- Theorem 1.2. Choose a single modulus for all solutions and every
pair of points in the specified compact subset of the chart. -/
theorem root_dini_chart_modulus (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R (1/2))
    (e : OpenPartialHomeomorph M V) (he : e ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (S : Set V) (hs : IsCompact S) (ht : S ⊆ e.target) :
    ∃ m : ℝ → ℝ, Monotone m ∧ m 0 = 0 ∧
      Tendsto m (𝓝[>] 0) (𝓝 0) ∧
    ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      ∀ x ∈ S, ∀ y ∈ S,
        ‖fderiv ℝ (fderiv ℝ (u ∘ e.symm)) x -
          fderiv ℝ (fderiv ℝ (u ∘ e.symm)) y‖ ≤ m ‖x-y‖ :=
  root_dini_pullback_modulus hd hn hJ hw hχ hg hA hR hΩ hnn hi e.symm S hs
    (fun _ hz => (contMDiffAt_symm_of_mem_maximalAtlas he (ht hz)).of_le (by simp))

end MAKH.PaperOne
