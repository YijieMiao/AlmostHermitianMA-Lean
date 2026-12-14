module

public import MAKH.TraceConverse
public import MAKH.MaxBasePaper

@[expose] public section
noncomputable section
open TauCeti.Manifold MAKH.Intrinsic MAKH.Profile Metric Bundle Manifold Set Module MAKH.AH
open scoped InnerProductSpace Real Manifold ContDiff
namespace MAKH.TwoPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

/-- The global operator norm of the real Hessian, using the covariant
derivative of the gradient on the given tangent spaces. -/
def hessianSup (φ : M → ℝ) : ℝ :=
  ⨆ x, ‖CovariantDerivative.leviCivitaConnection 𝓘(ℝ,E) M (mgradient 𝓘(ℝ,E) φ) x‖

variable {φ : M → ℝ}

theorem norm_hessian_iff {x : M} {H : ℝ} (hH : 0 ≤ H) :
    ‖CovariantDerivative.leviCivitaConnection I₀ M (mgradient I₀ φ) x‖ ≤ H ↔
      ∀ X Y : TangentSpace I₀ x, |hessian I₀ φ x X Y| ≤ H*‖X‖*‖Y‖ := by
  let T := CovariantDerivative.leviCivitaConnection I₀ M (mgradient I₀ φ) x
  constructor
  · intro h X Y
    rw [hessian_def]
    exact (abs_real_inner_le_norm (T X) Y).trans
      (mul_le_mul_of_nonneg_right ((T.le_opNorm X).trans
        (mul_le_mul_of_nonneg_right h (norm_nonneg X))) (norm_nonneg _))
  · intro h
    apply ContinuousLinearMap.opNorm_le_of_re_inner_le hH
    intro X Y hX hY
    have hxy := h X Y
    rw [hX,hY,mul_one,mul_one,hessian_def] at hxy
    exact (le_abs_self _).trans hxy

/-- Exact recovery of the operator norm from diagonal values, by symmetry
and the parallelogram identity. -/
theorem norm_hessian_of_diagonal (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ) {x : M} {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ X : TangentSpace I₀ x, ‖X‖ = 1 → |hessian I₀ φ x X X| ≤ H) :
    ‖CovariantDerivative.leviCivitaConnection I₀ M (mgradient I₀ φ) x‖ ≤ H := by
  let T := CovariantDerivative.leviCivitaConnection I₀ M (mgradient I₀ φ) x
  have hb (v : TangentSpace I₀ x) : |inner ℝ (T v) v| ≤ H*‖v‖^2 := by
    by_cases hv : v = 0
    · simp [hv]
    let u := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by simp [u,norm_smul,hv]
    have he : inner ℝ (T v) v = ‖v‖^2 * inner ℝ (T u) u := by
      conv_lhs =>
        rw [show v = ‖v‖ • u from (smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) _).symm]
      rw [map_smul,real_inner_smul_left,real_inner_smul_right]
      ring
    rw [he,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm H]
    have hhu := h u hu
    rw [hessian_def] at hhu
    exact mul_le_mul_of_nonneg_left hhu (sq_nonneg _)
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le hH
  intro v w hv hw
  change inner ℝ (T v) w ≤ H
  have hs' := hessian_symm x (hφ x) w v
  rw [hessian_def,hessian_def] at hs'
  have hs : inner ℝ (T w) v = inner ℝ (T v) w := hs'
  have hp := (abs_le.mp (hb (v+w))).2
  have hm := (abs_le.mp (hb (v-w))).1
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,hs] at hp
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,hs] at hm
  have he := parallelogram_law_with_norm ℝ v w
  rw [hv,hw] at he
  linarith only [hp,hm,congrArg (H * ·) he]

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]

set_option maxHeartbeats 1500000 in
/-- Compactness of the entire set of weighted real Hessian values. The
atlas of orthonormal frames includes all unit vectors and all centres. -/
theorem compact_hessian_values (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ)
    {W : M → ℝ} (hW : ContMDiff I₀ 𝓘(ℝ) ∞ W) (hw : ∀ x, 0 < W x) :
    IsCompact (hessianValues (I:=I₀) φ W) := by
  obtain ⟨S,hS,hs,e,_,_,_,_,hc⟩ := compact_frame_coordinates hφ hW hw
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let U := fun z : S => tangentPotential I₀ φ W z.1.2 ∘ e z
  let F := fun p : S × FrameSpace E => Jet.d2 (U p.1) 0 p.2 p.2
  have ht : Continuous (fun x : S => Jet.d2 (U x) 0) :=
    hc.comp (continuous_id.prodMk continuous_const)
  have hf : Continuous F :=
    ((ht.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  have heq : hessianValues (I:=I₀) φ W = F '' (univ ×ˢ sphere (0 : FrameSpace E) 1) := by
    rw [hessianValues_eq hφ hW hw, tangent_peaks_frame hs e (tangent_smooth hφ hW hw)]
    ext q
    constructor
    · rintro ⟨z,a,ha,rfl⟩
      exact ⟨(z,a),⟨mem_univ _,mem_sphere_zero_iff_norm.mpr ha⟩,rfl⟩
    · rintro ⟨⟨z,a⟩,⟨_,ha⟩,rfl⟩
      exact ⟨z,a,mem_sphere_zero_iff_norm.mp ha,rfl⟩
  rw [heq]
  exact (isCompact_univ.prod (isCompact_sphere _ _)).image hf

/-- The supremum defining the Hessian norm is finite for each smooth
potential. This imposes no uniform bound across a family. -/
theorem hessian_norms_bdd (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ) :
    BddAbove (range (fun x => ‖CovariantDerivative.leviCivitaConnection I₀ M (mgradient I₀ φ) x‖)) := by
  have hc := compact_hessian_values hφ (contMDiff_const (c:=(1:ℝ))) (fun _ => one_pos)
  obtain ⟨B,hB⟩ := hc.bddAbove_image continuous_abs.continuousOn
  refine ⟨max 0 B,?_⟩
  rintro _ ⟨x,rfl⟩
  apply norm_hessian_of_diagonal (hφ.of_le (by simp)) (le_max_left _ _)
  intro X hX
  refine le_trans (hB ?_) (le_max_right _ _)
  exact ⟨hessian I₀ φ x X X,⟨x,X,hX,by simp⟩,rfl⟩

variable [Nonempty M]

/-- The pointwise bilinear inequality and the global operator norm bound
are equivalent, with the same constant. -/
theorem hessianSup_le_iff (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ) {H : ℝ} (hH : 0 ≤ H) :
    hessianSup (E:=E) φ ≤ H ↔
      ∀ x (X Y : TangentSpace I₀ x), |hessian I₀ φ x X Y| ≤ H*‖X‖*‖Y‖ := by
  constructor
  · intro h x
    exact (norm_hessian_iff hH).mp ((le_ciSup (hessian_norms_bdd hφ) x).trans h)
  · intro h
    exact ciSup_le fun x => (norm_hessian_iff hH).mpr (h x)

theorem hessianSup_nonneg (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ) :
    0 ≤ hessianSup (E:=E) φ :=
  le_ciSup_of_le (hessian_norms_bdd hφ) (Classical.arbitrary M)
    (CovariantDerivative.leviCivitaConnection I₀ M (mgradient I₀ φ) (Classical.arbitrary M)).opNorm_nonneg

/-- The same bound can be tested solely along geodesics with unit speed. -/
theorem hessianSup_le_iff_unit (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ) {H : ℝ} (hH : 0 ≤ H) :
    hessianSup (E:=E) φ ≤ H ↔
      ∀ x (X : TangentSpace I₀ x), ‖X‖ = 1 → |hessian I₀ φ x X X| ≤ H := by
  constructor
  · intro h x X hX
    simpa only [hX,mul_one] using (hessianSup_le_iff hφ hH).mp h x X X
  · intro h
    exact ciSup_le fun x => norm_hessian_of_diagonal (hφ.of_le (by simp)) hH (h x)

/-- In positive dimension one geodesic direction realizes the norm. This
uses a compact cover of the actual unit tangent bundle. -/
theorem hessianSup_attained [NeZero (finrank ℝ E)] (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ) :
    ∃ (x : M) (X : TangentSpace I₀ x), ‖X‖ = 1 ∧ |hessian I₀ φ x X X| = hessianSup (E:=E) φ := by
  let W : M → ℝ := fun _ => 1
  have hW : ContMDiff I₀ 𝓘(ℝ) ∞ W := contMDiff_const
  have hw (x) : 0 < W x := one_pos
  have hc := compact_hessian_values hφ hW hw
  obtain ⟨q,hq⟩ := tangent_peak_exists hφ hW hw
  have hs : (hessianValues (I:=I₀) φ W).Nonempty := by
    rw [hessianValues_eq hφ hW hw]
    exact ⟨q,hq.1⟩
  obtain ⟨r,⟨x,X,hX,hr⟩,hm⟩ := hc.exists_isMaxOn hs continuous_abs.continuousOn
  have he : hessian I₀ φ x X X = r := by simpa only [W,inv_one,one_mul] using hr
  refine ⟨x,X,hX,le_antisymm ?_ ?_⟩
  · exact (hessianSup_le_iff_unit hφ (hessianSup_nonneg hφ)).mp le_rfl x X hX
  · rw [he]
    apply (hessianSup_le_iff_unit hφ (abs_nonneg r)).mpr
    intro y Y hY
    exact hm (show hessian I₀ φ y Y Y ∈ hessianValues (I:=I₀) φ W from
      ⟨y,Y,hY,by simp [W]⟩)

omit [Nonempty M] in
/-- MA Lemma 4.1 with the actual supremum norm. All data and normalizing
constants vary after the geometric constant has been fixed. -/
theorem trace_converse_sup [ConnectedSpace M] {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hm : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u F : M → ℝ) (b : ℝ),
      solution n hw hχ u F b → ContMDiff I₀ 𝓘(ℝ) ∞ u →
      ∃! τ, TraceDensity n hw hχ u τ ∧ (∀ x, 0 ≤ τ x) ∧
        (⨆ x, τ x) ≤ C*(1+hessianSup (E:=E) u) := by
  obtain ⟨C,hC,hc⟩ := trace_converse hd hJ hw hχ hm
  obtain ⟨A,hA,ha⟩ := trace_majorant hd hJ hw hχ
  refine ⟨C,hC,?_⟩
  intro u F b hs hu
  have hex := trace_exists hd hJ hw hχ u
  obtain ⟨τ,ht⟩ := hex.exists
  obtain ⟨f,hf⟩ := (CTW.exists_unique_canonical hd hJ hχ u).exists
  refine ⟨τ,⟨ht,fun x => (ha hs ht hf x).1,ciSup_le fun x => ?_⟩,fun _ hu' => hex.unique hu'.1 ht⟩
  have hH := hessianSup_nonneg hu
  exact (le_abs_self _).trans (hc u τ _ hs.1 ht hH ((hessianSup_le_iff hu hH).mp le_rfl) x)

end MAKH.TwoPoint
