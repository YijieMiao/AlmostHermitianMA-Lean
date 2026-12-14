module

public import MAKH.ManuscriptEstimates
public import MAKH.TraceForwardChange

@[expose] public section

noncomputable section
open Bundle Manifold Filter Topology Set Metric Module TauCeti.Manifold
open MAKH.Riemannian MAKH.AH MAKH.GeoPath MAKH.TwoPoint
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.TraceForward

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {M : Type*} [MetricSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable [CompactSpace M] [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ,V) M]
  {n : ℕ} {J : EndField V M} {ωg χ : TwoField V M}

set_option maxHeartbeats 2800000 in
/-- A single modulus works for all distances under any fixed C² parametrization, in particular
an inverse coordinate chart in the maximal smooth atlas. -/
theorem pullback_modulus (hd : finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (R A T : ℝ) (Ω : ℝ → ℝ) (hi : DiniAt Ω R 1)
    (γ : V → M) (K : Set V) (hK : IsCompact K) (hγ : ∀ z ∈ K, ContMDiffAt I₀ I₀ 2 γ z) :
    ∃ m : ℝ → ℝ, Monotone m ∧ m 0 = 0 ∧ Tendsto m (𝓝[>] 0) (𝓝 0) ∧
    ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
      IsDataModulus F Ω R → TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T →
      ∀ x ∈ K, ∀ y ∈ K,
        ‖Jet.d2 (φ ∘ γ) x - Jet.d2 (φ ∘ γ) y‖ ≤ m (dist x y) := by
  by_cases hex : ∃ F : M → ℝ, IsDataModulus F Ω R
  case neg =>
    exact ⟨fun _ => 0,monotone_const,rfl,tendsto_const_nhds,
      fun _ F _ _ _ _ _ hm ↦ (hex ⟨F,hm⟩).elim⟩
  obtain ⟨_,hR,hR',hnn,hm,_,hΩ,_⟩ := hex
  have hnn' : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t := fun _ ht ↦ hnn _ (Ioc_subset_Icc_self ht)
  obtain ⟨G,hG,hgrad⟩ :=
    (global_estimates hd hn hJ hw hχ hg hR hR' (hm.mono Ioc_subset_Icc_self) hnn' hΩ A).2 hi
  obtain ⟨⟨C,hC,hglobal⟩,hatlas⟩ := forward hd hn hJ hw hχ hg R A T Ω hi
  let Z := {φ : M → ℝ // ∃ (F : M → ℝ) (b : ℝ) (τ : M → ℝ),
      solution n hw hχ φ F b ∧ ContMDiff I₀ 𝓘(ℝ) ∞ φ ∧ (∀ x, |F x| ≤ A) ∧
      IsDataModulus F Ω R ∧ TraceDensity n hw hχ φ τ ∧ (⨆ x, τ x) ≤ T}
  let w := fun i : Z ↦ i.val ∘ γ
  let f := fun i : Z ↦ Jet.d2 (w i)
  have hl (z) (hz : z ∈ K) :
      ∃ U ∈ 𝓝 z, (∃ D : ℝ, ∀ i : Z, ∀ x ∈ U, ‖f i x‖ ≤ D) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ i : Z, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ δ → dist (f i x) (f i y) < ε := by
    let p := γ z
    let a := chartAt V p
    let g := a ∘ γ
    have hs : γ z ∈ a.source := mem_chart_source V p
    have hsm : ContMDiffAt I₀ I₀ 2 a (γ z) :=
      ((contMDiffOn_chart (I:=I₀) (n:=∞) (x:=p)).contMDiffAt
        (a.open_source.mem_nhds hs)).of_le (by simp)
    have hdg : ContDiffAt ℝ 2 g z := (hsm.comp z (hγ z hz)).contDiffAt
    obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (a.open_target.mem_nhds (show g z ∈ a.target from a.map_source hs))
    let Q := closedBall (g z) r
    have hc : IsCompact Q := isCompact_closedBall _ _
    have ht : Q ⊆ (extChartAt I₀ p).target := by simpa [mfld_simps] using hsub
    have hs' : ∀ᶠ x in 𝓝 z, γ x ∈ a.source :=
      (hγ z hz).continuousAt.eventually (a.open_source.mem_nhds hs)
    have hd' : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ 2 g x ∧ g x ∈ Q ∧ ∀ᶠ y in 𝓝 x, γ y ∈ a.source :=
      (hdg.eventually (by simp)).and
        ((hdg.continuousAt.eventually (closedBall_mem_nhds _ hr)).and hs'.eventually_nhds)
    obtain ⟨s,hs₀,hsmall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hd'
    let U := closedBall z s
    let u := fun i : Z ↦ localPotential V i.val p
    have he (i : Z) (x) (hx : x ∈ U) : w i =ᶠ[𝓝 x] u i ∘ g := by
      have hx' := hsmall hx
      filter_upwards [hx'.2.2] with y hy
      exact (congrArg i.val (a.left_inv hy)).symm
    obtain ⟨L,B,_,_,hB,_,hcomp⟩ := compare_jets p hc ht hG.le
    refine ⟨U,closedBall_mem_nhds z hs₀,
      bounded_equicontinuous_precomp (isCompact_closedBall _ _) (convex_closedBall (g z) r)
        (fun _ hx ↦ (hsmall hx).1) (fun _ hx ↦ (hsmall hx).2.1) he
        (L:=L) (B:=B*(1+C)) (by positivity) ?_ ?_⟩
    · intro i x hx
      obtain ⟨F,b,τ,hs,hφ,hF,hm,ht',hτ⟩ := i.property
      obtain ⟨h₁,h₂,_⟩ := hcomp _ hφ (hgrad _ F b hs hF hm).2 x hx
      have h₃ := hglobal _ F b τ hs hφ hF hm ht' hτ
      exact ⟨a.open_target.contDiffOn_iff.mp (potential_smoothOn (hφ.of_le (by simp))
        p subset_rfl) (hsub hx),h₁,h₂.trans (mul_le_mul_of_nonneg_left (add_le_add_right h₃ _) hB.le)⟩
    · intro ε hε
      obtain ⟨δ,hδ,h⟩ := hatlas p Q hc hsub ε hε
      refine ⟨δ,hδ,?_⟩
      intro i
      obtain ⟨F,b,τ,hs,hφ,hF,hm,ht',hτ⟩ := i.property
      exact h _ F b τ hs hφ hF hm ht' hτ
  obtain ⟨m,hm,h0,ht,h⟩ := Manuscript.modulus_on_compact hK f hl
  exact ⟨m,hm,h0,ht,fun φ F b τ hs hφ hF hmod ht' hτ =>
    h ⟨φ,F,b,τ,hs,hφ,hF,hmod,ht',hτ⟩⟩

set_option maxHeartbeats 2800000 in
/-- The bound persists under any fixed C² parametrization, in particular
an inverse coordinate chart in the maximal smooth atlas. -/
theorem pullback (hd : finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (R A T : ℝ) (Ω : ℝ → ℝ) (hi : DiniAt Ω R 1)
    (γ : V → M) (K : Set V) (hK : IsCompact K) (hγ : ∀ z ∈ K, ContMDiffAt I₀ I₀ 2 γ z) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
      IsDataModulus F Ω R → TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T →
      ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ δ →
        ‖Jet.d2 (φ ∘ γ) x - Jet.d2 (φ ∘ γ) y‖ < ε := by
  obtain ⟨m,hm,h0,ht,h⟩ := pullback_modulus hd hn hJ hw hχ hg R A T Ω hi γ K hK hγ
  intro ε hε
  obtain ⟨δ,hδ,hv⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨δ,hδ,?_⟩
  intro φ F b τ hs hφ hF hmod ht' hτ x hx y hy hxy
  refine (h φ F b τ hs hφ hF hmod ht' hτ x hx y hy).trans_lt ?_
  exact (hm hxy).trans_lt (hv (show δ ∈ Ioc 0 δ from ⟨hδ,le_rfl⟩))

end MAKH.TraceForward
