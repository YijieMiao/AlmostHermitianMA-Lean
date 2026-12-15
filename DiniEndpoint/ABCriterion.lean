module

public import DiniEndpoint.ABManifold
public import DiniEndpoint.ABSharpTrace

/-!
# Fixed-background criterion for a class of data

This file joins the two independent reductions. The two geometric
constructions are named hypotheses, one on either side of the threshold.
They are not axioms. In particular neither hypothesis is a theorem here.
-/

@[expose] public section
open MAKH.AH MAKH.Intrinsic MAKH.TwoPoint MAKH.Mollify MAKH.ABSharp
open Bundle Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace MAKH.AB

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField V M} {ωg χ : TwoField V M} {K r₀ : ℝ} {Ω : ℝ → ℝ}
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

/-- Local estimates to be realized by the concentric chart cutoffs.
No global modulus estimates or divergence conclusions are included. -/
structure Cutoffs (n : ℕ) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K r₀ : ℝ) (Ω : ℝ → ℝ) (o : M) where
  U : ℕ → M → ℝ
  A : ℕ → M → ℝ
  g : ℕ → M → ℝ
  e : ℕ → M → ℝ
  w : V
  P : V →L[ℝ] ℝ
  R : ℝ
  ε : ℝ
  γ : ℝ
  C : ℝ
  H : ℝ
  b : ℝ
  unit : ‖w‖ = 1
  nonzero : ∃ x, P x ≠ 0
  scale : R ∈ Ioc 0 r₀
  small : 0 < ε
  leading : 0 < γ
  bound : 0 ≤ C
  delta : ε * Ω R ≤ 1
  amplitude : C * ε * Ω R * (1 + 16*R/9) ≤ K
  modulus : C * ε * (2 + 16*R/9) ≤ 1
  solved : ∀ j, solution n hw hχ (U j) (A j) b
  smooth : ∀ j, ContMDiff I₀ 𝓘(ℝ) ∞ (U j)
  smoothData : ∀ j, ContMDiff I₀ 𝓘(ℝ) ∞ (A j)
  potential : ∀ j x, |U (j+1) x - U j x| ≤ H * radius R j
  localized : Localized U A o
  correction : AxisCorrections U o (axis o w) R γ (stretch n Ω R ε)
  center : CenterLowerBound U J ωg o P (fun k => γ * stretch n Ω R ε k)
  logs : LogIncrements A g e Ω R ε C
  annulus : ∀ x y, dist x y ≤ r₀ → ∀ i,
    |g i x - g i y| ≤ C * (ε * Ω (radius R i)) * min 1 (dist x y / radius R i)
  remainder : ∀ x y, dist x y ≤ r₀ → ∀ i,
    |e i x - e i y| ≤ C * (ε * Ω (radius R i)) * min 1 (dist x y / radius R i) *
      ABSharp.weight Ω R ε i

def SmoothClass (n : ℕ) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K r₀ : ℝ) (Ω : ℝ → ℝ) (u F : M → ℝ) (b : ℝ) : Prop :=
  solution n hw hχ u F b ∧ ContMDiff I₀ 𝓘(ℝ) ∞ u ∧ ContMDiff I₀ 𝓘(ℝ) ∞ F ∧
  (∀ x, |F x| ≤ K) ∧ IsDataModulus F Ω r₀

/-- The three reverse implications use the same sequence at a single
prescribed point. The forward estimates include no prescribed trace cap. -/
theorem theorem_B_of_comparison_and_cutoffs
    (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hK : 0 < K) (hr : r₀ ∈ Ioc 0 1) (hm : MonotoneOn Ω (Icc 0 r₀))
    (hc : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0) (hΩ : ContinuousOn Ω (Icc 0 r₀))
    (hcomp : ∀ S : ℝ, 1 ≤ S → DiniAt (scaled S Ω) (r₀/S) 1 →
      SmoothComparison n hw hχ K (r₀/S) (scaled S Ω))
    (hbase : DiniAt Ω r₀ 1 → SmoothComparison n hw hχ K r₀ Ω)
    (o : M) (hcut : ¬ DiniAt Ω r₀ 1 → Nonempty (Cutoffs n hw hχ K r₀ Ω o)) :
    (DiniAt Ω r₀ 1 ↔ ∃ T : ℝ, ∀ u F b, SmoothClass n hw hχ K r₀ Ω u F b →
      ∀ τ, TraceDensity n hw hχ u τ → ∀ x, τ x ≤ T) ∧
    (DiniAt Ω r₀ 1 ↔ ∃ H : ℝ, ∀ u F b, SmoothClass n hw hχ K r₀ Ω u F b →
      hessianSup (E:=V) u ≤ H) ∧
    (DiniAt Ω r₀ 1 ↔ ∀ F : M → ℝ, (∀ x, |F x| ≤ K) →
      IsDataModulus F Ω r₀ → ∃ u b, solution n hw hχ u F b) := by
  have hn' : 0 < n := by omega
  have hnn (t : ℝ) (ht : t ∈ Icc 0 r₀) : 0 ≤ Ω t := by
    exact hz.symm.le.trans (hm (left_mem_Icc.mpr hr.1.le) ht ht.1)
  by_cases hi : DiniAt Ω r₀ 1
  · obtain ⟨H,hH,hest⟩ := smooth_hessian_of_comparison hd hn' hJ hw hχ hg hr.1 hi (hbase hi)
    obtain ⟨_,⟨C,hC,htr⟩⟩ := PaperOne.theorem_1_3_prescribed_trace hd hn hJ hw hχ hg
    obtain ⟨⟨_,_,_,_,hsol⟩,_⟩ :=
      theorem_A_of_comparison hd hn' hJ hw hχ hg hK.le hr.1 hm hnn hi hcomp
    refine ⟨⟨fun _ => ⟨C*(1+H),?_⟩,fun _ => hi⟩,
      ⟨fun _ => ⟨H,?_⟩,fun _ => hi⟩,⟨fun _ F ha hf => ?_,fun _ => hi⟩⟩
    · rintro u F b ⟨hs,hu,hF,ha,hf⟩ τ ht x
      obtain ⟨σ,⟨hσ,_,_,htop,hbound⟩,_⟩ :=
        htr H hH.le u F b hs hu (hest u F b hF ha hf hu hs)
      have eq := (trace_exists hd hJ hw hχ u).unique ht hσ
      rw [eq]
      exact (htop.2 (mem_range_self x)).trans hbound
    · rintro u F b ⟨hs,hu,hF,ha,hf⟩
      exact hest u F b hF ha hf hu hs
    · obtain ⟨u,b,hs,_⟩ := hsol F ha hf
      exact ⟨u,b,hs⟩
  · obtain ⟨Z⟩ := hcut hi
    have ht : Tendsto Ω (𝓝[>] 0) (𝓝 0) := by
      have hh := (hΩ 0 (left_mem_Icc.mpr hr.1.le)).tendsto
      rw [hz] at hh
      exact hh.mono_left (nhdsWithin_le_of_mem
        (mem_of_superset (Ioc_mem_nhdsGT hr.1) Ioc_subset_Icc_self))
    obtain ⟨hdata,F,_,ha,hf,hno⟩ := limiting_obstruction hd hn hJ Z.unit Z.scale
      hr.2 Z.small Z.leading Z.bound hm hc hz ht hi Z.delta Z.amplitude Z.modulus
      Z.solved Z.potential Z.localized Z.correction Z.logs Z.annulus Z.remainder
    obtain ⟨⟨τ,hτ,htop⟩,hhess⟩ := trace_hessian_diverge hd hn hJ hg Z.solved
      Z.smooth Z.scale Z.small Z.leading (hm.mono Ioc_subset_Icc_self)
      (fun t h => hnn t (Ioc_subset_Icc_self h)) hi Z.nonzero Z.center
    have hclass (k : ℕ) : SmoothClass n hw hχ K r₀ Ω (Z.U k) (Z.A k) Z.b :=
      ⟨Z.solved k,Z.smooth k,Z.smoothData k,hdata k⟩
    refine ⟨⟨fun h => (hi h).elim,?_⟩,⟨fun h => (hi h).elim,?_⟩,
      ⟨fun h => (hi h).elim,fun he => (hno (he F ha hf)).elim⟩⟩
    · rintro ⟨T,hT⟩
      obtain ⟨k,hk⟩ := (htop.eventually (eventually_gt_atTop T)).exists
      exact (not_lt_of_ge (hT _ _ _ (hclass k) _ (hτ k) o) hk).elim
    · rintro ⟨H,hH⟩
      obtain ⟨k,hk⟩ := (hhess.eventually (eventually_gt_atTop H)).exists
      exact (not_lt_of_ge (hH _ _ _ (hclass k)) hk).elim

end MAKH.AB
