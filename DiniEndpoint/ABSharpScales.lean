module

public import DiniEndpoint.ABSharp

@[expose] public section

/-! Geometric scales and the singular limit in the necessity direction of
Theorem B. A correction is specified only on the inner ball and outside
its support along the first axis, with no hypothesis on the transition
annulus. Additive normalizations are arbitrary. -/

noncomputable section
open Bundle Filter Topology Set Metric MeasureTheory
open scoped Manifold ContDiff

namespace MAKH.ABSharp
open MAKH.AH MAKH.Intrinsic MAKH.Riemannian

set_option maxHeartbeats 400000

variable {Ω : ℝ → ℝ} {R r₀ ε γ : ℝ} {n : ℕ}

def radius (R : ℝ) (j : ℕ) := R * (1/4 : ℝ)^j

def mass (Ω : ℝ → ℝ) (R ε : ℝ) (j : ℕ) :=
  1 + ε * ∑ i ∈ Finset.range j, Ω (radius R i)

def stretch (n : ℕ) (Ω : ℝ → ℝ) (R ε : ℝ) (j : ℕ) :=
  (mass Ω R ε j) ^ (1 - 1 / (n : ℝ))

theorem radius_pos (hR : 0 < R) (j : ℕ) : 0 < radius R j := by
  unfold radius
  positivity

theorem radius_antitone (hR : 0 < R) : Antitone (radius R) := by
  apply antitone_nat_of_succ_le
  intro i
  unfold radius
  rw [pow_succ, ← mul_assoc]
  exact mul_le_of_le_one_right (radius_pos hR i).le (by norm_num)

theorem radius_mem (hR : 0 < R) (j : ℕ) : radius R j ∈ Ioc 0 R :=
  ⟨radius_pos hR j, by simpa [radius] using radius_antitone hR (Nat.zero_le j)⟩

theorem third_tends (hR : 0 < R) :
    Tendsto (fun j => radius R j / 3) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun j => div_pos
    (radius_pos hR j) (by norm_num)⟩
  simpa [radius] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).const_mul R).div_const 3

/-- A non-Dini modulus gives unbounded mass even after shrinking R and ε. -/
theorem mass_tends (hR : 0 < R) (hle : R ≤ r₀) (he : 0 < ε)
    (hm : MonotoneOn Ω (Ioc 0 r₀)) (hnn : ∀ t ∈ Ioc 0 r₀, 0 ≤ Ω t)
    (hd : ¬ DiniAt Ω r₀ 1) : Tendsto (mass Ω R ε) atTop atTop := by
  have hsub : Ioc 0 R ⊆ Ioc 0 r₀ := Ioc_subset_Ioc_right hle
  have hsmall : ¬ Summable (fun i => Ω (radius R i)) := by
    intro hs
    have h₁ := (dini_iff_summable_geometric hR (by norm_num : (0:ℝ) < 1/4)
      (by norm_num) (hm.mono hsub) (fun t ht => hnn t (hsub ht))).2 hs
    have hset : Icc R r₀ ⊆ Ioc 0 r₀ := fun _ h => ⟨hR.trans_le h.1,h.2⟩
    have h₂ : IntegrableOn Ω (Icc R r₀) := (hm.mono hset).integrableOn_isCompact isCompact_Icc
    have h₃ : ContinuousOn (fun x : ℝ => x⁻¹) (Icc R r₀) :=
      continuousOn_inv₀.mono (fun _ h => (hR.trans_le h.1).ne')
    have h₄ : IntegrableOn (fun x => Ω x / x) (Ioc R r₀) := by
      simp only [div_eq_mul_inv]
      exact (h₂.mul_continuousOn h₃ isCompact_Icc).mono_set Ioc_subset_Icc_self
    exact hd <| dini_one.mpr ((h₁.union h₄).mono_set Ioc_subset_Ioc_union_Ioc)
  have hlim := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun i => hnn _ (hsub (radius_mem hR i)))).mp hsmall
  exact tendsto_atTop_mono (fun j => le_add_of_nonneg_left zero_le_one) (hlim.const_mul_atTop he)

theorem stretch_tends (hn : 2 ≤ n) (h : Tendsto (mass Ω R ε) atTop atTop) :
    Tendsto (stretch n Ω R ε) atTop atTop := by
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hp : 0 < 1 - 1/(n:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr hn')
  exact (tendsto_rpow_atTop hp).comp h

/-- The product of the n diagonal entries of D_j is one. -/
theorem volume_identity (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) :
    s ^ (1 - 1/(n:ℝ)) * (s ^ (-1/(n:ℝ))) ^ (n-1) = 1 := by
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hne : (n:ℝ) ≠ 0 := by linarith
  rw [← Real.rpow_mul_natCast hs.le,← Real.rpow_add hs,Nat.cast_sub (by omega),Nat.cast_one]
  convert Real.rpow_zero s using 2
  field_simp
  ring

section Limit
variable {X : Type*} {U : ℕ → X → ℝ} {u : X → ℝ} {o : X}

def centered (f : X → ℝ) (x y : X) := f y - f x

/-- The restriction of each correction to one coordinate axis. The difference
at the center removes the normalizing constants. -/
def AxisCorrections (U : ℕ → X → ℝ) (o : X) (p : ℝ → X)
    (R γ : ℝ) (L : ℕ → ℝ) : Prop :=
  ∀ (i : ℕ) (s : ℝ), |s| ≤ R →
    (|s| ≤ radius R i / 2 →
      centered (U (i+1) - U i) o (p s) = γ * (L (i+1) - L i) * s^2) ∧
    (radius R i ≤ |s| → centered (U (i+1) - U i) o (p s) = 0)

/-- Exact cutoff separation at both test points, followed by telescoping
and passage to the limit for each fixed test point. -/
theorem centered_limit {p : ℝ → X} {L : ℕ → ℝ}
    (hR : 0 < R) (hu : TendstoUniformly U u atTop)
    (hc : AxisCorrections U o p R γ L) (j : ℕ) (s : ℝ) (hs : |s| = radius R j / 3) :
    centered (u - U 0) o (p s) = γ * (L (j+1) - L 0) * s^2 := by
  have hr := radius_pos hR j
  have hsR : |s| ≤ R := by linarith only [hs,hr,(radius_mem hR j).2]
  let d := fun i => centered (U i - U 0) o (p s)
  have hdiff (i : ℕ) : d (i+1) - d i = centered (U (i+1) - U i) o (p s) := by
    simp only [d,centered,Pi.sub_apply]
    ring
  have hbase : d (j+1) = γ * (L (j+1) - L 0) * s^2 := by
    have hz : d 0 = 0 := by simp [d, centered]
    calc
      d (j+1) = ∑ i ∈ Finset.range (j+1), (d (i+1) - d i) := by
        rw [Finset.sum_range_sub,hz,sub_zero]
      _ = ∑ i ∈ Finset.range (j+1), γ * (L (i+1) - L i) * s^2 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hdiff]
        apply (hc i s hsR).1
        have hle := radius_antitone hR (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        linarith only [hr,hs,hle]
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_range_sub]
  have he (i : ℕ) (hi : j+1 ≤ i) : d i = γ * (L (j+1) - L 0) * s^2 := by
    induction i,hi using Nat.le_induction with
    | base => exact hbase
    | succ i hi ih =>
      have hnext : radius R (j+1) = radius R j * (1/4) := by
        simp only [radius,pow_succ,mul_assoc]
      have hle : radius R i ≤ |s| := by
        linarith only [hr,hs,hnext,radius_antitone hR hi]
      exact (sub_eq_zero.mp ((hdiff i).trans ((hc i s hsR).2 hle))).trans ih
  have hlim : Tendsto d atTop (𝓝 (centered (u - U 0) o (p s))) :=
    ((hu.tendsto_at (p s)).sub_const (U 0 (p s))).sub ((hu.tendsto_at o).sub_const (U 0 o))
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
    ((eventually_ge_atTop (j+1)).mono fun i hi => (he i hi).symm))

variable [TopologicalSpace X] {A : ℕ → X → ℝ} {F : X → ℝ}

/-- Off the center, all late corrections vanish up to normalization on
a neighborhood. -/
def Localized (U A : ℕ → X → ℝ) (o : X) : Prop :=
  ∀ p, p ≠ o → ∃ N : ℕ, ∀ᶠ q in 𝓝 p, ∀ i ≥ N,
    centered (U (i+1) - U i) p q = 0 ∧ A (i+1) q = A i q

theorem stabilized (hu : TendstoUniformly U u atTop) (hf : TendstoUniformly A F atTop)
    (hs : Localized U A o) (p : X) (hp : p ≠ o) :
    ∃ (j : ℕ) (r : ℝ), ∀ᶠ q in 𝓝 p, u q = U j q + r ∧ A j q = F q := by
  obtain ⟨N,hN⟩ := hs p hp
  refine ⟨N,u p - U N p,?_⟩
  filter_upwards [hN] with q hq
  have h (i : ℕ) (hi : N ≤ i) : U i q - U i p = U N q - U N p ∧ A i q = A N q := by
    induction i,hi using Nat.le_induction with
    | base => exact ⟨rfl,rfl⟩
    | succ i hi ih =>
      have he := (hq i hi).1
      simp only [centered, Pi.sub_apply] at he
      exact ⟨by linarith only [he,ih.1],(hq i hi).2.trans ih.2⟩
  have he := tendsto_nhds_unique ((hu.tendsto_at q).sub (hu.tendsto_at p))
    (tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun i hi => (h i hi).1.symm))
  exact ⟨by linarith only [he],tendsto_nhds_unique (tendsto_const_nhds.congr'
    ((eventually_ge_atTop N).mono fun i hi => (h i hi).2.symm)) (hf.tendsto_at q)⟩

end Limit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {U A : ℕ → M → ℝ} {o : M} {u F : M → ℝ} {w : E}

def axis (o : M) (w : E) (s : ℝ) := (chartAt E o).symm (chartAt E o o + s • w)

theorem second_limit_formula {L : ℕ → ℝ}
    (hR : 0 < R) (hu : TendstoUniformly U u atTop)
    (hc : AxisCorrections U o (axis o w) R γ L) (j : ℕ) :
    second (localPotential E (u - U 0) o) (chartAt E o o) w (radius R j / 3) =
      2 * γ * (L (j+1) - L 0) := by
  let t := radius R j / 3
  have ht : 0 < t := div_pos (radius_pos hR j) (by norm_num)
  have hp := centered_limit hR hu hc j t (abs_of_pos ht)
  have hm := centered_limit hR hu hc j (-t) ((abs_neg _).trans (abs_of_pos ht))
  simp only [centered,axis,neg_smul,← sub_eq_add_neg,neg_sq] at hp hm
  simp only [second,localPotential,Function.comp_apply,
    (chartAt E o).left_inv (mem_chart_source E o)]
  apply (div_eq_iff (pow_ne_zero 2 ht.ne')).mpr
  change (u - U 0) ((chartAt E o).symm (chartAt E o o + t • w)) +
    (u - U 0) ((chartAt E o).symm (chartAt E o o - t • w)) - 2 * (u - U 0) o =
    2 * γ * (L (j+1) - L 0) * t^2
  linarith only [hp,hm]

theorem divergent_second {L : ℕ → ℝ}
    (hR : 0 < R) (hg : 0 < γ) (hu : TendstoUniformly U u atTop)
    (hc : AxisCorrections U o (axis o w) R γ L) (hl : Tendsto L atTop atTop) :
    Tendsto (fun j => second (localPotential E (u - U 0) o)
      (chartAt E o o) w (radius R j / 3)) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  have hp : 0 < 2 * γ := by positivity
  filter_upwards [(hl.comp (tendsto_add_atTop_nat 1)).eventually
    (eventually_ge_atTop (a/(2*γ)+L 0))] with j hj
  rw [second_limit_formula hR hu hc]
  exact (div_le_iff₀' hp).mp (le_sub_iff_add_le.mpr hj)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [ConnectedSpace M]
  {J : EndField E M} {ωg χ : TwoField E M}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ} {b : ℝ}

/-- Nonexistence in Theorem B, conditional on realization of the localized
classical sequence with the specified axis corrections and uniform limits.
No second-difference or nonsolvability hypothesis is required. -/
theorem no_classical_of_cutoffs (hd : Module.finrank ℝ E = 2*n)
    (hn : 2 ≤ n) (hJ : IsComplexField J) (hw' : ‖w‖ = 1)
    (hR : 0 < R) (hle : R ≤ r₀) (he : 0 < ε) (hg : 0 < γ)
    (hm : MonotoneOn Ω (Ioc 0 r₀)) (hnn : ∀ t ∈ Ioc 0 r₀, 0 ≤ Ω t)
    (hdiv : ¬ DiniAt Ω r₀ 1)
    (hseq : ∀ j, solution n hw hχ (U j) (A j) b)
    (hu : TendstoUniformly U u atTop) (hf : TendstoUniformly A F atTop)
    (hs : Localized U A o)
    (hc : AxisCorrections U o (axis o w) R γ (stretch n Ω R ε)) :
    ¬ ∃ v c, solution n hw hχ v F c :=
  no_classical_of_sequence hd hJ hseq hu hf (stabilized hu hf hs) hw' (third_tends hR)
    (divergent_second hR hg hu hc (stretch_tends hn (mass_tends hR hle he hm hnn hdiv)))

end MAKH.ABSharp
