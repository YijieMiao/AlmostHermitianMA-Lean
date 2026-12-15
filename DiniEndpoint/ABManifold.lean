module

public import DiniEndpoint.ABFirst
public import DiniEndpoint.ABLast
public import DiniEndpoint.ABDyadic
public import DiniEndpoint.ABCompletion

/-!
# Passage from the consecutive-scale comparison to classical solutions

Theorems in this file are reductions. The production of the contact data
from the auxiliary elliptic equations remains a mathematical hypothesis.
The scale is allowed to depend on the smooth solution. No bound on its
derivatives of order three or higher is used in taking the outer limit.
-/

@[expose] public section
open MAKH.Mollify MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint
open Bundle Set Filter Topology Metric
open scoped Manifold ContDiff
noncomputable section
namespace MAKH.AB

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField V M} {ωg χ : TwoField V M} {A R : ℝ} {Ω : ℝ → ℝ}
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000

/-- The gradient normalization in the consecutive elliptic equations. -/
def gradScale (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X : Type*} [MetricSpace X] [ChartedSpace V X]
    [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ,V) x)] (u : X → ℝ) : ℝ :=
  1 + (⨆ x, ‖mfderiv 𝓘(ℝ,V) 𝓘(ℝ) u x‖)^2

private theorem sup_nonneg {X : Type*} [Nonempty X] {f : X → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ ⨆ x, f x := by
  by_cases hb : BddAbove (range f)
  · obtain ⟨x⟩ := ‹Nonempty X›
    exact (h x).trans (le_ciSup hb x)
  · rw [Real.iSup_of_not_bddAbove hb]

/-- The inputs along successive elliptic scales. The first loss and
the final maximum are conclusions of the argument. -/
structure Refinement (E : Type*) [AddCommGroup E] [Module ℝ E] (p : ℕ)
    (S W L U P c C : ℝ) (Y b : ℕ → ℝ) (N : ℕ) : Prop where
  ends : LastStep Y b C N
  contact : ∀ j, j+1 < N → 1/4 < Y (j+1) →
    Nonempty (Contact E p S W L U P c (drop Y j) (Y (j+1)) (Y (j+2)) (b j))

/-- The Dini integral controls both the sum in the upper bound for the
last maximum and the sum in the opposite inequality for the total loss. -/
theorem no_refinement (E : Type*) [AddCommGroup E] [Module ℝ E]
    {p : ℕ} {S W L U P c C D : ℝ} {ω₀ : ℝ → ℝ}
    (hc : Choices p S W L U P c) (hC : 0 ≤ C) (hD : 0 < D)
    (hR : 0 < R) (hm : MonotoneOn ω₀ (Ioc 0 R))
    (hnn : ∀ t ∈ Ioc 0 R, 0 ≤ ω₀ t) (hi : DiniAt ω₀ R 1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ¬ ∃ Y : ℕ → ℕ → ℝ, FirstStep p Y ∧
      ∀ᶠ N in atTop, Refinement E p S W L U P c C (Y N) (ABDyadic.beta ω₀ D r N) N := by
  have he := no_contact_chain E (β := ABDyadic.beta ω₀ D) hc
    (fun _ hε => ABDyadic.sum_small hR hD hm hnn hi hε)
  filter_upwards [he,ABDyadic.sum_small hR hD hm hnn hi
    (show 0 < 1/(C+1) by positivity)] with r hr hsmall
  rintro ⟨Y,hfirst,hfin⟩
  refine hr ⟨Y,hfirst.limit,?_⟩
  filter_upwards [hfin] with N h
  have hs := (lt_div_iff₀ (show 0 < C+1 by positivity)).mp (hsmall N)
  have hn := Finset.sum_nonneg (s:=Finset.range N)
    (fun j hj => h.ends.error j (Finset.mem_range.mp hj))
  exact ⟨h.ends.start,h.ends.finish hC (by linarith only [hs,hn]),
    h.ends.floor,h.ends.error,h.contact⟩

/-- The analytic input still required on smooth solutions. All constants
and the Dini majorant of the log determinant are common to the class.
For each large solution we require a scale K controlling the Hessian
and the contact inequalities for all sufficiently fine subdivisions.
The last threshold and the rate of the first limit can depend on u. -/
def SmoothComparison (n : ℕ) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (A R : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ∃ (ω₀ : ℝ → ℝ) (D B C : ℝ) (p : ℕ) (S W L U P c : ℝ),
    MonotoneOn ω₀ (Ioc 0 R) ∧ (∀ t ∈ Ioc 0 R, 0 ≤ ω₀ t) ∧ DiniAt ω₀ R 1 ∧
    0 < D ∧ 0 < B ∧ 0 ≤ C ∧ Choices p S W L U P c ∧
    ∀ (u F : M → ℝ) (b : ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ F →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      ContMDiff I₀ 𝓘(ℝ) ∞ u → solution n hw hχ u F b →
      B < hessianSup (E:=V) u →
      ∃ K : ℝ, 0 < K ∧ hessianSup (E:=V) u ≤ B*K ∧
        ∃ Y : ℕ → ℕ → ℝ, FirstStep p Y ∧
        ∀ᶠ N in atTop, Refinement (V × V) p S W L U P c C (Y N)
          (ABDyadic.beta ω₀ D (gradScale V u / K) N) N

/-- Here the previously formalized ordinary Dini gradient estimate
provides a second route to the smallness of the scale P/K. -/
theorem smooth_hessian_of_comparison (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hR : 0 < R) (hi : DiniAt Ω R 1) (h : SmoothComparison n hw hχ A R Ω) :
    ∃ H : ℝ, 0 < H ∧ ∀ (u F : M → ℝ) (b : ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ F →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R → ContMDiff I₀ 𝓘(ℝ) ∞ u →
      solution n hw hχ u F b → hessianSup (E:=V) u ≤ H := by
  obtain ⟨ω₀,D,B,C,p,S,W,L,U,P,c,hm,hnn,hdi,hD,hB,hC,hc,hcomp⟩ := h
  have excl := no_refinement (V × V) hc hC hD hR hm hnn hdi
  obtain ⟨δ,hδ,hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp excl
  obtain ⟨G,hG,hgrad⟩ := dini_c1 hd hn hJ hw hχ hg R A Ω hi
  refine ⟨max B (B*((1+G^2)/δ)), lt_max_of_lt_left hB, ?_⟩
  intro u F b hF ha hmod hu hs
  by_cases large : B < hessianSup (E:=V) u
  · obtain ⟨K,hK,hH,Y,hy,hfin⟩ := hcomp u F b hF ha hmod hu hs large
    have hp : 0 < gradScale V u := by unfold gradScale; positivity
    have hgt : δ < gradScale V u / K := by
      by_contra! hn'
      exact hsmall (show gradScale V u / K ∈ Ioc 0 δ from
        ⟨div_pos hp hK, hn'⟩) ⟨Y,hy,hfin⟩
    have hgb : (⨆ x, ‖mfderiv I₀ 𝓘(ℝ) u x‖) ≤ G := by
      exact le_trans (le_add_of_nonneg_left
        (add_nonneg (abs_nonneg b) (sup_nonneg (fun x => abs_nonneg (u x)))))
        (hgrad u F b hs ha hmod)
    have hP : gradScale V u ≤ 1 + G^2 := by
      unfold gradScale
      exact add_le_add le_rfl (pow_le_pow_left₀
        (sup_nonneg fun x => norm_nonneg (mfderiv I₀ 𝓘(ℝ) u x)) hgb 2)
    have hk : K ≤ (1+G^2) / δ := by
      rw [le_div_iff₀ hδ, mul_comm]
      exact ((lt_div_iff₀ hK).mp hgt).le.trans hP
    exact le_max_of_le_right (hH.trans (mul_le_mul_of_nonneg_left hk hB.le))
  · exact le_max_of_le_left (le_of_not_gt large)

/-- The ordinary Dini conclusion, with smooth comparisons required also
on the rescaled classes used in mollification. The metrics are bounded
relative to χ. Each compact chart set has one modulus for all the data. -/
theorem theorem_A_of_comparison (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R 1)
    (hcomp : ∀ S : ℝ, 1 ≤ S → DiniAt (scaled S Ω) (R/S) 1 →
      SmoothComparison n hw hχ A (R/S) (scaled S Ω)) :
    (∃ C B : ℝ, 0 < C ∧ 0 < B ∧
      ∀ F : M → ℝ, (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      ∃ u b, solution n hw hχ u F b ∧
        (∀ v c, solution n hw hχ v F c → v = u ∧ c = b) ∧
        (∀ v c, viscosity n hw hχ v F c → v = u ∧ c = b) ∧
        ReferenceBounds J ωg χ B u ∧
        (∃! τ, TraceDensity n hw hχ u τ ∧
          |b| + (⨆ x, |u x|) + (⨆ x, ‖mfderiv I₀ 𝓘(ℝ) u x‖) +
            hessianSup (E:=V) u + (⨆ x, τ x) ≤ C) ∧
        ∀ x (X Y : TangentSpace I₀ x),
          |TauCeti.Manifold.hessian I₀ u x X Y| ≤ C*‖X‖*‖Y‖) ∧
    ∀ e : OpenPartialHomeomorph M V, e ∈ IsManifold.maximalAtlas I₀ ∞ M →
      ∀ S : Set V, IsCompact S → S ⊆ e.target →
      ∃ m : ℝ → ℝ, Monotone m ∧ m 0 = 0 ∧ Tendsto m (𝓝[>] 0) (𝓝 0) ∧
      ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
        (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
        ∀ x ∈ S, ∀ y ∈ S,
          ‖Jet.d2 (u ∘ e.symm) x - Jet.d2 (u ∘ e.symm) y‖ ≤ m (dist x y) := by
  classical
  obtain ⟨s,r,_,hK⟩ := exists_coordinateCover (E:=V) (M:=M)
  have htrace : ∀ t : ℝ, 1 ≤ t → DiniAt (scaled t Ω) (R/t) 1 →
      ∃ T : ℝ, ∀ (u G : M → ℝ) (b : ℝ) (τ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ G →
        (∀ x, |G x| ≤ A) → IsDataModulus G (scaled t Ω) (R/t) →
        ContMDiff I₀ 𝓘(ℝ) ∞ u → solution n hw hχ u G b →
        TraceDensity n hw hχ u τ → (⨆ x, τ x) ≤ T := by
    intro t ht hdi
    obtain ⟨H,_,hest⟩ := smooth_hessian_of_comparison hd hn hJ hw hχ hg
      (div_pos hR (zero_lt_one.trans_le ht)) hdi (hcomp t ht hdi)
    obtain ⟨C,hC,htr⟩ := trace_converse_sup hd hJ hw hχ hg
    refine ⟨C * (1+H), ?_⟩
    intro u F b τ hF ha hm hu hs hτ
    obtain ⟨σ,⟨hσ,_,he⟩,_⟩ := htr u F b hs hu
    have eq : τ = σ := (trace_exists hd hJ hw hχ u).unique hτ hσ
    rw [eq]
    exact he.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hest u F b hF ha hm hu hs)) hC.le)
  constructor
  · have hex := CTW.smooth_exists hd hn hJ hw hχ hg
    obtain ⟨C,_,_,hC,_,_,hc⟩ :=
      Frozen.ordinary_bound hd hn hJ hw hχ hg hK hA hR hΩ hnn hi hex htrace
    obtain ⟨B,_,_,hB,_,_,hb⟩ :=
      Frozen.ordinary_of_smooth_trace hd hn hJ hw hχ hg hK hA hR hΩ hnn hi hex htrace
    refine ⟨C,B,hC,hB,?_⟩
    intro F ha hm
    obtain ⟨u,b,hs,hu,hv,he,hh,_⟩ := hc F ha hm
    obtain ⟨v,c,hv',_,_,_,hbound,_⟩ := hb F ha hm
    have eq := (hu v c hv').1
    rw [eq] at hbound
    exact ⟨u,b,hs,hu,hv,hbound,he,hh⟩
  · intro e he S hs ht
    obtain ⟨m,hm,hz,hl,hmod⟩ :=
      PaperOne.ordinary_pullback_modulus hd hn hJ hw hχ hg hA hR hΩ hnn hi htrace
        e.symm S hs (fun _ hx =>
          (contMDiffAt_symm_of_mem_maximalAtlas he (ht hx)).of_le (by simp))
    refine ⟨m,hm,hz,hl,?_⟩
    intro u F b hu ha hf x hx y hy
    rw [dist_eq_norm]
    exact hmod u F b hu ha hf x hx y hy

end MAKH.AB
