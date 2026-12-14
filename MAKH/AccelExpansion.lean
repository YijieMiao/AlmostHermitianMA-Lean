module
public import MAKH.AccelParallel
@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.Accel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
open MAKH.GeoPath
set_option maxHeartbeats 1250000

/-- Expansion in the parallel identification. Z is the acceleration
carried back to x along the displacement V. -/
def Expansion (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    (B ρ K : ℝ) (x : M) : Prop :=
  ∀ X : TangentSpace 𝓘(ℝ,E) x, ‖X‖ ≤ B →
    ∃ D : TangentSpace 𝓘(ℝ,E) x →L[ℝ] TangentSpace 𝓘(ℝ,E) x, ‖D‖ ≤ K ∧
    ∀ V H : TangentSpace 𝓘(ℝ,E) x, ‖V‖ ≤ ρ → ‖H‖ ≤ B →
    ∀ P, Radial (x:=x) X P →
    ∀ S, Transport (I:=𝓘(ℝ,E)) (x:=x) (maximalGeodesic 𝓘(ℝ,E) M x V) S →
    (∀ W, S 0 W = W) → ∀ Z, S 1 Z =
      acceleration (leviCivitaConnection 𝓘(ℝ,E) M) (endpoint x X P V H) 0 →
      ‖Z‖ ≤ K*‖V‖ ∧ ‖Z-D V‖ ≤ K*(‖V‖+‖H‖)*‖V‖

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]

set_option maxHeartbeats 2200000 in
theorem expansion_local (p : M) {B : ℝ} (hB : 0 < B) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧ ∀ᶠ x in 𝓝 p, Expansion E B ρ K x := by
  obtain ⟨A,hA,h⟩ := chart_bound (E:=E) p
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨s,hₛ,hn,_⟩ := exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog (I:=I₀) (M:=M)
  obtain ⟨δ,C,hδ,hC,hh⟩ := in_chart (E:=E) p (mul_pos hA hB)
  let ρ := min (min (r/3) (s/2)) (δ/A)
  let U := A*(C*A)
  let K := max U (A*(A^3*U + C*A*A))
  have hU : 0 < U := by unfold U;positivity
  refine ⟨ρ,K,by unfold ρ; positivity,lt_max_of_lt_left hU,?_⟩
  let a := extChartAt I₀ p
  let e := trivializationAt E (TangentSpace I₀) p
  filter_upwards [ball_mem_nhds p (show 0 < r/3 by positivity),h,
    (continuousAt_extChartAt (I:=I₀) p).eventually (closedBall_mem_nhds (a p) hδ)]
      with x hx ht hq
  let T := e.continuousLinearMapAt ℝ x
  have hT (W : TangentSpace I₀ x) : ‖T W‖ ≤ A * ‖W‖ :=
    (T.le_opNorm W).trans (mul_le_mul_of_nonneg_right ht.2.1 (norm_nonneg _))
  intro X hX
  obtain ⟨D,hD,hDD⟩ := hh _ hq (T X) ((hT X).trans (mul_le_mul_of_nonneg_left hX hA.le))
  let L := (e.symmL ℝ x).comp (D.comp T)
  have hL : ‖L‖ ≤ U :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ht.2.2.1 ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hD ht.2.1 (norm_nonneg _) hC.le)) (norm_nonneg _) hA.le)
  refine ⟨L,hL.trans (le_max_left _ _),?_⟩
  intro V H hV hH P hp S hS h₀ Z hZ
  have hsmall := le_min_iff.mp hV
  have htv : ‖T V‖ ≤ δ := (hT V).trans
    (by rw [mul_comm];exact (le_div_iff₀ hA).mp hsmall.2)
  obtain ⟨hy,h1,h2⟩ := hDD (T V) (T H) htv ((hT H).trans (mul_le_mul_of_nonneg_left hH hA.le))
  rw [geom_read p ht.1 V] at hy
  obtain ⟨_,he,ha⟩ := actual p ht.1 hp V H hy
  let γ := maximalGeodesic I₀ M x V
  let y := endpoint x X P V H
  have heq : y 0 = γ 1 := he.trans (riemannianExp_def x V)
  have hc (t : ℝ) (ht' : t ∈ Icc (0:ℝ) 1) : ChartBound E p A (γ t) := by
    apply hs
    rw [mem_ball]
    apply (dist_triangle _ x _).trans_lt
    have hr' : dist (γ t) x ≤ ‖V‖ := by
      rw [dist_comm,show γ t = riemannianExp I₀ M x (t • V) from (riemannianExp_smul x V t).symm]
      apply (dist_riemannianExp_le (I:=I₀) x _).trans
      rw [norm_smul,Real.norm_of_nonneg ht'.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht'.2
    linarith [(le_min_iff.mp hsmall.1).1,mem_ball.mp hx]
  have hi : Icc (0:ℝ) 1 ⊆ geodesicInterval I₀ M x V :=
    fun _ ht => (hn x).mem_geodesicInterval (mem_ball_zero_iff.mpr
      (((le_min_iff.mp hsmall.1).2).trans_lt (half_lt_self hₛ))) ht.1 ht.2
  have hd := coord_transport hA V hS h₀ hi hc Z
  let R := e.continuousLinearMapAt ℝ (γ 1) (S 1 Z)
  have he' {y' : M} (Y : TangentSpace I₀ y')
      (hy' : y' = γ 1) (hY : S 1 Z = Y) : e.continuousLinearMapAt ℝ y' Y = R := by
    subst y';rw [← hY]
  have hR : R = form (a ∘ geom E p) (coeff E p) ((a x,T V),T X,T H) :=
    (he' _ heq hZ).symm.trans ha
  have ht1 : ‖R‖ ≤ C * ‖T V‖ := hR.symm ▸ h1
  have ht2 : ‖R - D (T V)‖ ≤ C * (‖T V‖+‖T H‖) * ‖T V‖ := hR.symm ▸ h2
  have hzz : ‖Z‖ ≤ U * ‖V‖ := by
    have hb := reverse_bound (hc 1 (right_mem_Icc.mpr zero_le_one)) (S 1 Z)
    rw [hS.norm (right_mem_Icc.mpr zero_le_one)] at hb
    refine hb.trans ((mul_le_mul_of_nonneg_left ht1 hA.le).trans ?_)
    unfold U
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hT V) hC.le) hA.le
  refine ⟨hzz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),?_⟩
  apply (reverse_bound ht _).trans
  have hin : T (L V) = D (T V) :=
    e.continuousLinearMapAt_symmL (by simpa [e] using ht.1) _
  change A * ‖T (Z - L V)‖ ≤ _
  rw [map_sub,hin]
  have hsub : ‖T Z - D (T V)‖ ≤ A^3 * ‖V‖ * ‖Z‖ + C * (‖T V‖+‖T H‖) * ‖T V‖ :=
    (norm_sub_le_norm_sub_add_norm_sub _ R _).trans (add_le_add (by rw [norm_sub_rev];exact hd) ht2)
  apply (mul_le_mul_of_nonneg_left hsub hA.le).trans
  calc
    _ ≤ A*(A^3*(‖V‖+‖H‖)*(U*‖V‖) + C*(A*‖V‖+A*‖H‖)*(A*‖V‖)) := by
      gcongr <;> first | exact hT _ | exact le_add_of_nonneg_right (norm_nonneg _)
    _ = A*(A^3*U + C*A*A)*(‖V‖+‖H‖)*‖V‖ := by ring
    _ ≤ K*(‖V‖+‖H‖)*‖V‖ := by gcongr;exact le_max_right _ _


omit [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] in
theorem Expansion.mono {B ρ ρ' K K' : ℝ} {x : M} (h : Expansion E B ρ K x)
    (hr : ρ' ≤ ρ) (hk : K ≤ K') : Expansion E B ρ' K' x := by
  intro X hX
  obtain ⟨D,hD,hh⟩ := h X hX
  refine ⟨D,hD.trans hk,?_⟩
  intro V H hv hH P hp S hS h0 Z hZ
  obtain ⟨h1,h2⟩ := hh V H (hv.trans hr) hH P hp S hS h0 Z hZ
  exact ⟨h1.trans (by gcongr),h2.trans (by gcongr)⟩

/-- Uniform expansion on the entire compact manifold. -/
theorem expansion_uniform {B : ℝ} (hB : 0 < B) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧ ∀ x : M, Expansion E B ρ K x := by
  suffices h : ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧
      ∀ x ∈ (univ : Set M), Expansion E B ρ K x by simpa using h
  refine isCompact_univ.induction_on ⟨1,1,zero_lt_one,zero_lt_one,by simp⟩
    (fun _ _ hst ⟨ρ,C,hr,hC,h⟩ ↦ ⟨ρ,C,hr,hC,fun x hx ↦ h x (hst hx)⟩)
    (fun _ _ ⟨ρ,C,hr,hC,h⟩ ⟨σ,D,hs,_,g⟩ ↦
      ⟨min ρ σ,max C D,lt_min hr hs,lt_max_of_lt_left hC,fun x hx ↦ ?_⟩) fun x _ ↦ ?_
  · rcases hx with hx | hx
    · exact (h x hx).mono (min_le_left _ _) (le_max_left _ _)
    · exact (g x hx).mono (min_le_right _ _) (le_max_right _ _)
  · obtain ⟨ρ,C,hr,hC,h⟩ := expansion_local (E:=E) x hB
    exact ⟨{y | Expansion E B ρ C y},mem_nhdsWithin_of_mem_nhds h,ρ,C,hr,hC,fun _ hy ↦ hy⟩

end MAKH.Accel
