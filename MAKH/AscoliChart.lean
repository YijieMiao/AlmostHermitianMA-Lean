module

public import MAKH.Ascoli
public import MAKH.AlmostChange

@[expose] public section

/-!
# Recovering a single global potential from a finite coordinate cover

Use compact convex coordinate sets whose interiors cover the manifold.
Arzelà–Ascoli initially produces limits that live in different charts.
The original global potentials give consistent values on intersections.
The two derivative limits are then identified by the fundamental theorem
of calculus. No regularity of the global limit is assumed.
-/

noncomputable section
open Bundle Filter Topology Metric Set
open scoped Manifold ContDiff

namespace MAKH.AH
open MAKH.Chart

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {p : ι → M} {K : ι → Set E} {φ : ℕ → M → ℝ} {ψ : M → ℝ}

/-- The geometric data for a finite atlas are recorded independently of
the functions and estimates. Finiteness is imposed on the index type. -/
def CoordinateCover (p : ι → M) (K : ι → Set E) : Prop :=
  (∀ a, IsCompact (K a)) ∧ (∀ a, Convex ℝ (K a)) ∧
  (∀ a, K a ⊆ (chartAt E (p a)).target) ∧
  ∀ x, ∃ a, x ∈ (chartAt E (p a)).source ∧ chartAt E (p a) x ∈ interior (K a)

/-- A closed ball may be chosen in each chart so that finitely many
of the associated *open* balls already cover the manifold. -/
theorem exists_coordinateCover [FiniteDimensional ℝ E] [CompactSpace M] :
    ∃ (s : Finset M) (r : M → ℝ), (∀ x, 0 < r x) ∧
      CoordinateCover (fun x : s ↦ x.val) (fun x ↦ closedBall (chartAt E x.val x.val) (r x.val)) := by
  classical
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  have hb (x : M) : ∃ r > 0, closedBall (chartAt E x x) r ⊆ (chartAt E x).target :=
    Metric.nhds_basis_closedBall.mem_iff.mp
      ((chartAt E x).open_target.mem_nhds (mem_chart_target E x))
  choose r hr hsub using hb
  let U (x : M) := (chartAt E x).source ∩ (chartAt E x) ⁻¹' ball (chartAt E x x) (r x)
  have ho (x : M) : IsOpen (U x) := (chartAt E x).isOpen_inter_preimage isOpen_ball
  have hcov : univ ⊆ ⋃ x, U x :=
    fun x _ ↦ mem_iUnion.mpr ⟨x,mem_chart_source E x,mem_ball_self (hr x)⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho hcov
  refine ⟨s,r,hr,fun _ ↦ isCompact_closedBall _ _,fun _ ↦ convex_closedBall _ _,
    fun _ ↦ hsub _,fun x ↦ ?_⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨⟨y,hy⟩,hxy.1,ball_subset_interior_closedBall hxy.2⟩

/-- Uniform convergence with both actual coordinate derivatives on the
smaller open sets. The first conjunct is uniform convergence on all of M. -/
def ChartConvergence (p : ι → M) (K : ι → Set E)
    (φ : ℕ → M → ℝ) (ψ : M → ℝ) : Prop :=
  TendstoUniformly φ ψ atTop ∧ ∀ a,
    TendstoUniformlyOn (fun i ↦ fderiv ℝ (localPotential E (φ i) (p a)))
      (fderiv ℝ (localPotential E ψ (p a))) atTop (interior (K a)) ∧
    TendstoUniformlyOn (fun i ↦ fderiv ℝ (fderiv ℝ (localPotential E (φ i) (p a))))
      (fderiv ℝ (fderiv ℝ (localPotential E ψ (p a)))) atTop (interior (K a))

variable [Finite ι]

private theorem glue_values (hK : CoordinateCover p K) {v : ι → E → ℝ}
    (hv : ∀ a, TendstoUniformlyOn (fun i ↦ localPotential E (φ i) (p a))
      (v a) atTop (K a)) : ∃ ψ, TendstoUniformly φ ψ atTop := by
  choose a ha hx using hK.2.2.2
  refine ⟨fun x ↦ v (a x) (chartAt E (p (a x)) x),Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  have he : ∀ᶠ i in atTop, ∀ j, ∀ y ∈ K j,
      dist (v j y) (localPotential E (φ i) (p j) y) < ε :=
    eventually_all.mpr fun j ↦ Metric.tendstoUniformlyOn_iff.mp (hv j) ε hε
  filter_upwards [he] with i hi
  intro x
  have h := hi (a x) _ (interior_subset (hx x))
  rwa [localPotential,Function.comp_apply,(chartAt E (p (a x))).left_inv (ha x)] at h

variable [IsManifold 𝓘(ℝ,E) ∞ M]

omit [Finite ι] in
/-- Transfer C² regularity to an arbitrary center chart using actual
smooth changes of charts and the germ identity on the overlap. -/
theorem CoordinateCover.contMDiff (hK : CoordinateCover p K)
    (hc : ∀ a, ContDiffOn ℝ 2 (localPotential E ψ (p a)) (interior (K a))) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 ψ := by
  intro x
  obtain ⟨a,ha,hx⟩ := hK.2.2.2 x
  have hz := mem_extChartAt_target (I := 𝓘(ℝ,E)) x
  have hs : (extChartAt 𝓘(ℝ,E) x).symm (extChartAt 𝓘(ℝ,E) x x) ∈ (chartAt E (p a)).source := by
    simpa [mfld_simps] using ha
  have ht : changeChart E x (p a) (extChartAt 𝓘(ℝ,E) x x) ∈ interior (K a) := by
    simpa [changeChart,mfld_simps] using hx
  have hd : ContDiffAt ℝ 2 (changeChart E x (p a)) (extChartAt 𝓘(ℝ,E) x x) :=
    (change_smooth x (p a) hz hs).of_le (by simp)
  have he : localPotential E ψ x =ᶠ[𝓝 (extChartAt 𝓘(ℝ,E) x x)]
      (localPotential E ψ (p a) ∘ changeChart E x (p a)) :=
    (change_inverse x (p a) hz hs).symm.fun_comp ψ
  rw [contMDiffAt_iff_source]
  have hr : Set.range 𝓘(ℝ, E) = Set.univ := by simp
  rw [hr, contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  exact ((isOpen_interior.contDiffOn_iff.mp (hc a) ht).comp _ hd).congr_of_eventuallyEq he

private theorem norm_bound {Y : Type*} [NormedAddCommGroup Y] {u : ℕ → Y} {z : Y}
    {C : ℝ} (h : Tendsto u atTop (𝓝 z)) (hb : ∀ i, ‖u i‖ ≤ C) : ‖z‖ ≤ C :=
  le_of_tendsto h.norm (Eventually.of_forall hb)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1200000 in
/-- Extraction and identification together. The unknown potential ψ, the
subsequence and the constant b are all conclusions. -/
theorem chart_ascoli [FiniteDimensional ℝ E] {β : ℕ → ℝ} {B C : ℝ}
    (hK : CoordinateCover p K) (hs : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 (φ i))
    (hb : ∀ i, |β i| ≤ B) (hC : 0 ≤ C)
    (hu : ∀ i a, ∀ x ∈ K a, JetBound C (localPotential E (φ i) (p a)) x)
    (he : ∀ a, UniformEquicontinuous
      (fun i (x : K a) ↦ fderiv ℝ (fderiv ℝ (localPotential E (φ i) (p a))) x)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (ψ : M → ℝ) (b : ℝ),
      Tendsto (β ∘ σ) atTop (𝓝 b) ∧ |b| ≤ B ∧ ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 ψ ∧
      ChartConvergence p K (φ ∘ σ) ψ ∧
      ∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential E ψ (p a)) x := by
  let u := fun i a ↦ localPotential E (φ i) (p a)
  have hd (i : ℕ) (a : ι) (x : E) (hx : x ∈ K a) : ContDiffAt ℝ 2 (u i a) x :=
    (chartAt E (p a)).open_target.contDiffOn_iff.mp
      (potential_smoothOn (hs i) (p a) (Subset.refl _)) (hK.2.2.1 a hx)
  obtain ⟨σ,hσ,b,hb',h⟩ := jet_ascoli (u := u) hK.1 hK.2.1 hd hb hC hu he
  choose v P Q hv hP hQ using h
  obtain ⟨ψ,hψ⟩ := glue_values (φ := φ ∘ σ) hK hv
  have ht (a : ι) (y : E) : Tendsto (fun i ↦ u (σ i) a y) atTop
      (𝓝 (localPotential E ψ (p a) y)) := hψ.tendsto_at _
  have hj (a : ι) := identify_jet_limits (u := fun i ↦ u (σ i) a)
    (v := localPotential E ψ (p a)) (U := interior (K a)) isOpen_interior
    (fun i ↦ potential_smoothOn (hs (σ i)) (p a) (interior_subset.trans (hK.2.2.1 a)))
    (fun y _ ↦ ht a y) ((hP a).mono interior_subset).tendstoLocallyUniformlyOn
    ((hQ a).mono interior_subset).tendstoLocallyUniformlyOn
  have hconv : ChartConvergence p K (φ ∘ σ) ψ := ⟨hψ,fun a ↦
    ⟨((hP a).mono interior_subset).congr_right (hj a).2.1.symm,
     ((hQ a).mono interior_subset).congr_right (hj a).2.2.symm⟩⟩
  refine ⟨σ,hσ,ψ,b,hb',le_of_tendsto hb'.abs (Eventually.of_forall fun i ↦ hb (σ i)),
    hK.contMDiff (fun a ↦ (hj a).1),hconv,fun a x hx ↦ ?_⟩
  have hx' : x ∈ K a := interior_subset hx
  exact ⟨norm_bound (ht a x) (fun i ↦ (hu (σ i) a x hx').1),
    norm_bound (Y := E →L[ℝ] ℝ) ((hconv.2 a).1.tendsto_at hx)
      (fun i ↦ (hu (σ i) a x hx').2.1),
    norm_bound (Y := E →L[ℝ] E →L[ℝ] ℝ) ((hconv.2 a).2.tendsto_at hx)
      (fun i ↦ (hu (σ i) a x hx').2.2)⟩

end MAKH.AH
