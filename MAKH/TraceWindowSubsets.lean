module

public import MAKH.TraceWindowBound

@[expose] public section
open Metric TauCeti.Manifold MAKH.Riemannian MAKH.Mollify MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint Bundle Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace MAKH.Frozen

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField V M} {ωg χ : TwoField V M}
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 150000

variable {A R : ℝ} {Ω : ℝ → ℝ}

/-- Enlarge a finite cover by a coordinate ball around any given
coordinate point. This permits using the compactness estimate on an
arbitrary compact subset of any fixed chart, even nonconvex subsets. -/
theorem root_dini_compact (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R (1/2))
    (hex : ∀ G : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ G →
      ∃ u b, ContMDiff I₀ 𝓘(ℝ) ∞ u ∧ solution n hw hχ u G b)
    (htrace : ∀ S : ℝ, 1 ≤ S → DiniAt (scaled S Ω) (R/S) (1/2) →
      ∃ T : ℝ, ∀ (u G : M → ℝ) (b : ℝ) (τ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ G →
        (∀ x, |G x| ≤ A) → IsDataModulus G (scaled S Ω) (R/S) →
        ContMDiff I₀ 𝓘(ℝ) ∞ u → solution n hw hχ u G b →
        TraceDensity n hw hχ u τ → (⨆ x, τ x) ≤ T) :
    ∀ (q : M) (S : Set V), IsCompact S → S ⊆ (chartAt V q).target →
      ∃ (r : ℝ) (m : ℝ → ℝ), 0 < r ∧ Monotone m ∧ m 0 = 0 ∧
        Tendsto m (𝓝[>] 0) (𝓝 0) ∧
      ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
        (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
        ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ < r →
          ‖fderiv ℝ (fderiv ℝ (localPotential V u q)) x -
            fderiv ℝ (fderiv ℝ (localPotential V u q)) y‖ ≤ m ‖x-y‖ := by
  classical
  intro q S hs ht
  obtain ⟨s,r,_,hK⟩ := exists_coordinateCover (E:=V) (M:=M)
  let Z := {u : M → ℝ // ∃ (F : M → ℝ) (b : ℝ), solution n hw hχ u F b ∧
    (∀ x, |F x| ≤ A) ∧ IsDataModulus F Ω R}
  let f := fun u : Z => Jet.d2 (localPotential V u.val q)
  have hl (z : V) (hz : z ∈ S) : ∃ U ∈ 𝓝 z, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ a : Z, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ δ → dist (f a x) (f a y) < ε := by
    obtain ⟨ρ,hρ,hc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((chartAt V q).open_target.mem_nhds (ht hz))
    let P : Option s → M := fun i => i.elim q Subtype.val
    let K : Option s → Set V := fun i => i.elim (closedBall z ρ)
      (fun j => closedBall (chartAt V j.val j.val) (r j.val))
    have hK' : CoordinateCover P K := by
      refine ⟨?_,?_,?_,?_⟩
      · rintro (_|a)
        · exact isCompact_closedBall _ _
        · exact hK.1 a
      · rintro (_|a)
        · exact convex_closedBall _ _
        · exact hK.2.1 a
      · rintro (_|a)
        · exact hc
        · exact hK.2.2.1 a
      · intro x
        obtain ⟨a,ha,hx⟩ := hK.2.2.2 x
        exact ⟨some a,ha,hx⟩
    obtain ⟨_,d,m,_,hd',hm,hsol⟩ :=
      root_dini_bound hd hn hJ hw hχ hg hK' hA hR hΩ hnn hi hex htrace
    refine ⟨interior (K none),isOpen_interior.mem_nhds
      (ball_subset_interior_closedBall (mem_ball_self hρ)),?_⟩
    intro ε hε
    obtain ⟨δ,hδ,hv⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
      (((hm none).eventually (gt_mem_nhds hε)).and (Ioo_mem_nhdsGT hd'))
    refine ⟨δ,hδ,?_⟩
    intro u x hx y hy hxy
    obtain ⟨F,b,hs',hF,hmod⟩ := u.property
    obtain ⟨v,c,_,hu,_,_,_,hm'⟩ := hsol F hF hmod
    obtain ⟨rfl,rfl⟩ := hu u.val b hs'
    by_cases he : x = y
    · simpa only [he,dist_self] using hε
    rw [dist_eq_norm] at hxy
    have hn' := norm_sub_pos_iff.mpr he
    have hsmall := hv (show ‖x-y‖ ∈ Ioc 0 δ from ⟨hn',hxy⟩)
    exact (dist_eq_norm (f u x) (f u y)).trans_lt
      ((hm' none x hx y hy hn' hsmall.2.2).trans_lt hsmall.1)
  obtain ⟨r',m,hr,hmono,h0,hm,hf⟩ := finite_modulus (fun _ : Unit => S)
    (fun _ => f) (fun _ => uniform_on_compact S hs f hl)
  refine ⟨r',m,hr,hmono,h0,hm,?_⟩
  intro u F b hsol hF hmod x hx y hy hxy
  have h := hf () ⟨u,F,b,hsol,hF,hmod⟩ x hx y hy ((dist_eq_norm x y).trans_lt hxy)
  rw [dist_eq_norm,dist_eq_norm] at h
  exact h

end MAKH.Frozen
