module

public import MAKH.JetTaylor
public import MAKH.LeviLimit

@[expose] public section

/-! Identifying the second jet in an approximation by classical solutions.
Convergence of the values is required only pointwise. No convergence of
the first derivatives is assumed. -/
noncomputable section
open Filter Topology Metric Set
open scoped ContDiff

namespace MAKH
namespace Jet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f : ℕ → E → ℝ} {u : E → ℝ}

set_option maxHeartbeats 600000 in
/-- Remainder of a first-order difference, with a bound on the difference
of the two Hessians. -/
theorem affine_difference {a b : E → ℝ} {x : E} {r c : ℝ}
    (ha : ∀ y ∈ ball x r, ContDiffAt ℝ 2 a y)
    (hb : ∀ y ∈ ball x r, ContDiffAt ℝ 2 b y)
    (hc : 0 ≤ c)
    (hd : ∀ y ∈ ball x r, ‖d2 a y - d2 b y‖ ≤ c)
    (v : E) (hv : ‖v‖ < r) :
    |(a (x+v) - a x) - (b (x+v) - b x) -
      (fderiv ℝ a x v - fderiv ℝ b x v)| ≤ c * ‖v‖^2 := by
  let L := fun y => fderiv ℝ a y - fderiv ℝ b y
  let g := fun y => a y - b y - L x y
  let s := closedBall x ‖v‖
  have ht : s ⊆ ball x r := closedBall_subset_ball hv
  have hx : x ∈ s := mem_closedBall_self (norm_nonneg _)
  have hxv : x + v ∈ s := by simp [s,mem_closedBall,dist_eq_norm]
  have hL (y) (hy : y ∈ s) : HasFDerivWithinAt L (d2 a y - d2 b y) s y := by
    have h1 := ((ha y (ht hy)).fderiv_right (m:=1) le_rfl).differentiableAt_one
    have h2 := ((hb y (ht hy)).fderiv_right (m:=1) le_rfl).differentiableAt_one
    exact (h1.hasFDerivAt.sub h2.hasFDerivAt).hasFDerivWithinAt
  have hg (y) (hy : y ∈ s) : HasFDerivWithinAt g (L y - L x) s y := by
    have h1 := (ha y (ht hy)).differentiableAt (by simp)
    have h2 := (hb y (ht hy)).differentiableAt (by simp)
    exact ((h1.hasFDerivAt.sub h2.hasFDerivAt).sub (L x).hasFDerivAt).hasFDerivWithinAt
  have hs : Convex ℝ s := convex_closedBall _ _
  have hi (y) (hy : y ∈ s) : ‖L y - L x‖ ≤ c * ‖v‖ :=
    (hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hL (fun t ht' => hd t (ht ht')) hx hy).trans
      (mul_le_mul_of_nonneg_left (by simpa [s,mem_closedBall,dist_eq_norm] using hy) hc)
  have hh := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hg hi hx hxv
  rw [Real.norm_eq_abs,add_sub_cancel_left, mul_assoc,←sq] at hh
  simp only [g,L,map_add,_root_.sub_apply] at hh
  exact (show (a (x+v) - a x) - (b (x+v) - b x) -
      (fderiv ℝ a x v - fderiv ℝ b x v) =
      (a (x+v) - b (x+v) - (fderiv ℝ a x x + fderiv ℝ a x v -
        (fderiv ℝ b x x + fderiv ℝ b x v))) -
      (a x - b x - (fderiv ℝ a x x - fderiv ℝ b x x)) by ring).symm ▸ hh

/-- A single direction is tested at one fixed small displacement.
The displacement is allowed to depend on the tolerance and on the direction. -/
theorem cauchy_evaluation (ho : IsOpen U)
    (hf : ∀ n x, x ∈ U → ContDiffAt ℝ 2 (f n) x)
    (hpt : ∀ x, x ∈ U → Tendsto (fun n => f n x) atTop (𝓝 (u x)))
    (hc : ∀ x ∈ U, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ,
      ∀ y ∈ ball x r, ∀ m ≥ N, ∀ n ≥ N, ‖d2 (f m) y - d2 (f n) y‖ ≤ ε)
    {x : E} (hx : x ∈ U) (v : E) :
    CauchySeq (fun n => fderiv ℝ (f n) x v) := by
  rw [Metric.cauchySeq_iff]
  intro ε he
  let c := ε / (2 * (1+‖v‖^2))
  have hc' : 0 < c := by unfold c; positivity
  obtain ⟨a,ha,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  obtain ⟨r,hr,N,hN⟩ := hc x hx c hc'
  let δ := min a r
  have hδ : 0 < δ := lt_min ha hr
  have hs : ball x δ ⊆ U := (ball_subset_ball (min_le_left _ _)).trans hsub
  have htend : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 (0:E)) := by
    have h : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [id_eq,zero_smul] using h.smul_const v
  obtain ⟨t,ht,hv⟩ := (Eventually.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))
    (htend.eventually (ball_mem_nhds _ hδ))).exists
  have ht₀ := ht.1
  have hv' : ‖t • v‖ < δ := mem_ball_zero_iff.mp hv
  have hy : x + t • v ∈ U := hs (by simpa [mem_ball,dist_eq_norm] using hv')
  have hp : CauchySeq (fun n => f n (x+t • v) - f n x) :=
    ((hpt _ hy).sub (hpt _ hx)).cauchySeq
  obtain ⟨J,hJ⟩ := Metric.cauchySeq_iff.mp hp (t * ε / 2) (by positivity)
  refine ⟨max J N,?_⟩
  intro m hm n hn
  have h1 := hJ m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
  rw [Real.dist_eq] at h1
  have h2 := affine_difference (r:=δ) (fun y h => hf m y (hs h)) (fun y h => hf n y (hs h))
    hc'.le (fun y h => hN y (ball_subset_ball (min_le_right _ _) h)
      m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)) _ hv'
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,norm_smul,Real.norm_of_nonneg ht₀.le] at h2
  have hc₁ : c * (t * ‖v‖)^2 ≤ t * ε / 2 := by
    have heq : c * (2*(1+‖v‖^2)) = ε := div_mul_cancel₀ _ (by positivity)
    have ht₁ : t^2 ≤ t := by nlinarith [ht.2]
    linarith only [congrArg (fun k => t*k) heq,mul_pos hc' ht₀,
      mul_le_mul_of_nonneg_left ht₁ (show 0 ≤ c*‖v‖^2 by positivity)]
  rw [Real.dist_eq]
  apply (mul_lt_mul_iff_right₀ ht₀).mp
  rw [← abs_of_pos ht₀,← abs_mul,abs_of_pos ht₀]
  exact abs_lt.mpr ⟨by linarith only [abs_lt.mp h1,abs_le.mp h2,hc₁],
    by linarith only [abs_lt.mp h1,abs_le.mp h2,hc₁]⟩

/-- Finite dimensionality upgrades Cauchy evaluation to norm convergence
of the full differential. -/
theorem exists_limit_of_evaluation [FiniteDimensional ℝ E] {p : ℕ → E →L[ℝ] ℝ}
    (hp : ∀ v, CauchySeq (fun n => p n v)) :
    ∃ L : E →L[ℝ] ℝ, Tendsto p atTop (𝓝 L) := by
  let b := Module.finBasis ℝ E
  let T : (E →L[ℝ] ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    { toFun := fun l i => l (b i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective T := by
    intro a d h
    have he : a.toLinearMap = d.toLinearMap := b.ext fun i => congrFun h i
    exact ContinuousLinearMap.ext (fun v => DFunLike.congr_fun he v)
  obtain ⟨S,hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  choose w hw using fun i => cauchySeq_tendsto_of_complete (hp (b i))
  have ht : Tendsto (fun n => T (p n)) atTop (𝓝 w) := tendsto_pi_nhds.mpr hw
  refine ⟨S w,((S.continuous_of_finiteDimensional.tendsto w).comp ht).congr ?_⟩
  intro n
  exact DFunLike.congr_fun hS (p n)

theorem hess_uniform_cauchy {x : E}
    (hc : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ,
      ∀ y ∈ ball x r, ∀ m ≥ N, ∀ n ≥ N, ‖d2 (f m) y - d2 (f n) y‖ ≤ ε) :
    UniformCauchySeqOnFilter (fun n => d2 (f n)) atTop (𝓝 x) := by
  intro s hs
  obtain ⟨ε,he,hε⟩ := (Metric.uniformity_basis_dist (α:=E →L[ℝ] E →L[ℝ] ℝ)).mem_iff.mp hs
  obtain ⟨r,hr,N,hN⟩ := hc (ε/2) (half_pos he)
  apply eventually_prod_iff.mpr
  refine ⟨fun p => N ≤ p.1 ∧ N ≤ p.2,?_,fun y => y ∈ ball x r,ball_mem_nhds x hr,?_⟩
  · exact eventually_prod_iff.mpr ⟨_,eventually_ge_atTop N,_,eventually_ge_atTop N,
      fun {_} h {_} h' => ⟨h,h'⟩⟩
  · intro p hp y hy
    apply hε
    change dist (d2 (f p.1) y) (d2 (f p.2) y) < ε
    rw [dist_eq_norm (d2 (f p.1) y) (d2 (f p.2) y)]
    exact (hN y hy p.1 hp.1 p.2 hp.2).trans_lt (half_lt_self he)

theorem jet_limits_of_cauchy [FiniteDimensional ℝ E] (ho : IsOpen U)
    (hf : ∀ n x, x ∈ U → ContDiffAt ℝ 2 (f n) x)
    (hpt : ∀ x, x ∈ U → Tendsto (fun n => f n x) atTop (𝓝 (u x)))
    (hc : ∀ x ∈ U, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ,
      ∀ y ∈ ball x r, ∀ m ≥ N, ∀ n ≥ N, ‖d2 (f m) y - d2 (f n) y‖ ≤ ε) :
    ∃ (p : E → E →L[ℝ] ℝ) (q : E → E →L[ℝ] E →L[ℝ] ℝ),
      TendstoLocallyUniformlyOn (fun n => fderiv ℝ (f n)) p atTop U ∧
      TendstoLocallyUniformlyOn (fun n => d2 (f n)) q atTop U := by
  have hp (x : E) (hx : x ∈ U) := exists_limit_of_evaluation
    (p:=fun n => fderiv ℝ (f n) x) (cauchy_evaluation ho hf hpt hc hx)
  have hq (x : E) (hx : x ∈ U) : CauchySeq (fun n => d2 (f n) x) := by
    apply (Metric.cauchySeq_iff (u:=fun n => d2 (f n) x)).mpr
    intro ε he
    obtain ⟨r,hr,N,hN⟩ := hc x hx (ε/2) (half_pos he)
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [dist_eq_norm (d2 (f m) x) (d2 (f n) x)]
    exact (hN x (mem_ball_self hr) m hm n hn).trans_lt (half_lt_self he)
  choose! p hp' using hp
  choose! q hq' using fun x hx => cauchySeq_tendsto_of_complete (hq x hx)
  refine ⟨p,q,tendstoLocallyUniformlyOn_iff_filter.mpr ?_,
    tendstoLocallyUniformlyOn_iff_filter.mpr ?_⟩
  · intro x hx
    rw [ho.nhdsWithin_eq hx]
    have hd : ∀ᶠ n : ℕ × E in atTop ×ˢ 𝓝 x,
        HasFDerivAt (fderiv ℝ (f n.1)) (d2 (f n.1) n.2) n.2 :=
      eventually_prod_iff.mpr ⟨fun _ => True,Eventually.of_forall fun _ => trivial,
        fun y => y ∈ U,ho.mem_nhds hx,fun {n} _ {y} hy =>
        ((hf n y hy).fderiv_right (m:=1) le_rfl).differentiableAt_one.hasFDerivAt⟩
    have hu := uniformCauchySeqOnFilter_of_fderiv (f:=fun n => fderiv ℝ (f n))
      (hess_uniform_cauchy (hc x hx)) hd (hp' x hx).cauchy_map
    exact hu.tendstoUniformlyOnFilter_of_tendsto
      (eventually_of_mem (ho.mem_nhds hx) fun y hy => hp' y hy)
  · intro x hx
    rw [ho.nhdsWithin_eq hx]
    exact (hess_uniform_cauchy (hc x hx)).tendstoUniformlyOnFilter_of_tendsto
      (eventually_of_mem (ho.mem_nhds hx) fun y hy => hq' y hy)

end Jet

/-- Interior C² regularity from locally Cauchy second derivatives and
pointwise convergence. This applies on an arbitrary open set. -/
theorem contDiffAt_of_hess_cauchy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} {f : ℕ → E → ℝ} {u : E → ℝ} (ho : IsOpen U)
    (hf : ∀ n x, x ∈ U → ContDiffAt ℝ 2 (f n) x)
    (hpt : ∀ x, x ∈ U → Tendsto (fun n => f n x) atTop (𝓝 (u x)))
    (hc : ∀ x ∈ U, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ,
      ∀ y ∈ ball x r, ∀ m ≥ N, ∀ n ≥ N, ‖Jet.d2 (f m) y - Jet.d2 (f n) y‖ ≤ ε) :
    ∀ x ∈ U, ContDiffAt ℝ 2 u x := by
  obtain ⟨_,_,hp,hq⟩ := Jet.jet_limits_of_cauchy ho hf hpt hc
  have hd (n) : ContDiffOn ℝ 2 (f n) U := fun x hx => (hf n x hx).contDiffWithinAt
  have h := (Chart.identify_jet_limits ho hd hpt hp hq).1
  exact fun _ hx => ho.contDiffOn_iff.mp h hx

end MAKH
