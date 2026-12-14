module

public import MAKH.AlmostComparison

@[expose] public section

/-! Uniform comparison of two positive forms. A closed coordinate ball
and the ordinary unit sphere give a local bound, then compactness gives
one constant before either the right-hand side or the solution is chosen. -/

noncomputable section
open Bundle Filter Topology Matrix Metric Set
open scoped Manifold ContDiff ComplexOrder MatrixOrder
namespace MAKH.AH
open MAKH.Intrinsic MAKH.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {J : EndField E M} {ωg χ : TwoField E M}

theorem local_compare (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hχ : IsPositiveForm J χ) (p : M) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ q in 𝓝 p, ∀ v, ωg q v (J q v) ≤ K * χ q v (J q v) := by
  let a := extChartAt 𝓘(ℝ, E) p
  obtain ⟨r,hr,hu⟩ := nhds_basis_closedBall.mem_iff.mp
    (extChartAt_target_mem_nhds (I := 𝓘(ℝ,E)) p)
  let U := closedBall (a p) r
  let S := U ×ˢ sphere (0:E) 1
  let f (A : TwoField E M) (z : E × E) :=
    inFrameForm A p z.1 z.2 (inFrame J p z.1 z.2)
  have hc {A : TwoField E M} (hA : IsPositiveForm J A) : ContinuousOn (f A) S := by
    have hp : MapsTo Prod.fst S a.target := fun _ hz => hu hz.1
    have h1 := (hA.1 p).continuousOn.comp continuous_fst.continuousOn hp
    have h2 := (hJ.1 p).continuousOn.comp continuous_fst.continuousOn hp
    exact (h1.clm_apply continuous_snd.continuousOn).clm_apply (h2.clm_apply
      continuous_snd.continuousOn)
  have hpos (z : E × E) (hz : z ∈ S) : 0 < f χ z := by
    have hx : z.2 ≠ 0 := by
      have he : ‖z.2‖ = 1 := by simpa [mem_sphere] using hz.2
      exact norm_ne_zero_iff.mp (he.symm ▸ one_ne_zero)
    change 0 < χ _ (chartTangent p z.1 z.2)
      (chartTangent p z.1 (inFrame J p z.1 z.2))
    rw [frame_intertwines J p (hu hz.1)]
    exact hχ.2.2.2 _ _ (fun he => hx ((chartTangent_invertible p (hu hz.1)).injective
      (he.trans (map_zero _).symm)))
  have hcompact : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  obtain ⟨C,hC⟩ := hcompact.exists_bound_of_continuousOn
    ((hc hw).div (hc hχ) fun z hz => (hpos z hz).ne')
  let K := max 1 C
  have hi (z : E × E) (hz : z ∈ S) : f ωg z ≤ K * f χ z :=
    (div_le_iff₀ (hpos z hz)).mp (((le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs,Pi.div_apply] using hC z hz)).trans (le_max_right _ _))
  have hj (z : E) (hz : z ∈ U) (X : E) : f ωg (z,X) ≤ K * f χ (z,X) := by
    by_cases h : X = 0
    · simp [h,f]
    have hx : (‖X‖:ℝ)⁻¹ • X ∈ sphere (0:E) 1 := by
      simp [norm_smul,h]
    have he := hi (z,‖X‖⁻¹ • X) ⟨hz,hx⟩
    simp only [f,map_smul,_root_.smul_apply,smul_eq_mul] at he ⊢
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < ‖X‖⁻¹ * ‖X‖⁻¹)).mp
    linarith only [he]
  refine ⟨K,lt_max_of_lt_left zero_lt_one,?_⟩
  have hnear : ∀ᶠ q in 𝓝 p, a q ∈ U :=
    (continuousAt_extChartAt (I := 𝓘(ℝ,E)) p) (closedBall_mem_nhds _ hr)
  filter_upwards [hnear, extChartAt_source_mem_nhds (I := 𝓘(ℝ,E)) p] with q hq hs
  have hz := hu hq
  have hv : ∀ v, ωg (a.symm (a q)) v (J _ v) ≤ K * χ _ v (J _ v) := by
    intro v
    obtain ⟨X,rfl⟩ := (chartTangent_invertible p hz).surjective v
    have ht := hj (a q) hq X
    change ωg _ (chartTangent p (a q) X) (chartTangent p (a q) (inFrame J p (a q) X)) ≤
      K * χ _ (chartTangent p (a q) X) (chartTangent p (a q) (inFrame J p (a q) X)) at ht
    rw [frame_intertwines J p hz] at ht
    exact ht
  rw [a.left_inv hs] at hv
  exact hv

theorem uniform_compare [CompactSpace M] (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hχ : IsPositiveForm J χ) :
    ∃ K : ℝ, 0 < K ∧ ∀ q v, ωg q v (J q v) ≤ K * χ q v (J q v) := by
  let P := fun s : Set M => ∃ K : ℝ, 0 < K ∧ ∀ q ∈ s, ∀ v, ωg q v (J q v) ≤ K * χ q v (J q v)
  suffices h : P univ by
    simpa [P] using h
  apply isCompact_univ.induction_on (p := P)
  · exact ⟨1,one_pos,by simp⟩
  · exact fun _ _ hst ⟨K,hk,h⟩ => ⟨K,hk,fun q hq => h q (hst hq)⟩
  · rintro s t ⟨K,hk,h⟩ ⟨L,hl,g⟩
    refine ⟨max K L,lt_max_of_lt_left hk,fun q hq v => ?_⟩
    have hh : 0 ≤ χ q v (J q v) := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (hχ.2.2.2 _ _ hv).le
    rcases hq with hq|hq
    · exact (h q hq v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh)
    · exact (g q hq v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hh)
  · intro p _
    obtain ⟨K,hK,h⟩ := local_compare hJ hw hχ p
    exact ⟨_,mem_nhdsWithin_of_mem_nhds h,K,hK,fun _ hq => hq⟩

end MAKH.AH
