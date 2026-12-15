module
public import DiniEndpoint.ABAUXBounds
/-!
# A common scale and modulus for the original class

The change of volume is fixed once for the entire class. The additive
constant on the right hand side cancels in every oscillation.
-/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath Intrinsic
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M]
  {n p : ℕ} {J : EndField E M} {ωg χ : TwoField E M}
  {u F : M → ℝ} {P K κ A C R : ℝ} {Ω : ℝ → ℝ}
local notation "I₀" => 𝓘(ℝ,E)

structure CommonModulus (Ω : ℝ → ℝ) (R : ℝ) : Prop where
  positive : 0 < R
  mono : MonotoneOn Ω (Ioc 0 R)
  nonnegative : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t
  dini : DiniAt Ω R 1
  double : ∀ t ∈ Icc 0 (R^2), mu Ω (2*t) ≤ 2 * mu Ω t

omit [ConnectedSpace M] in
theorem common_log (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hR : 0 < R) (hm : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R 1) :
    ∃ w : ℝ → ℝ, CommonModulus w R ∧ ∀ (u F : M → ℝ) (b : ℝ),
      ContMDiff I₀ 𝓘(ℝ) ∞ F → IsDataModulus F Ω R → ContMDiff I₀ 𝓘(ℝ) ∞ u →
      solution n hw hχ u F b → ∃ f : M → ℝ,
        LogVolume n hw u f ∧ ContMDiff I₀ 𝓘(ℝ) ∞ f ∧
        ∀ s ∈ Ioc 0 R, ∀ y z, dist y z ≤ s → |f y-f z| ≤ w s := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=E)
      (V:=fun x : M ↦ TangentSpace I₀ x)
  obtain ⟨G,hG⟩ := (background_ratio hd hJ hw hχ).exists
  have hg := background_ratio_smooth hd hJ hw hχ hG
  obtain ⟨L,hL,hl⟩ := Mollify.smooth_lipschitz Mollify.riemannian_chart_distance hg
  let ι := {f : M → ℝ // IsDataModulus f Ω R}
  let Y := fun i : ι => i.val
  let B := fun _ : ι => (0:ℝ)
  let w := oscillation (logs Y B G)
  have hY (i : ι) : IsDataModulus (Y i) Ω R := i.property
  obtain ⟨hw₁,hw₂,_,hw₃⟩ := logs_dini hR hL hm hnn hi hY hl B
  have hw₄ := (ABScaleFacts.log_scales I₀ hL (hnn R ⟨hR.le,le_rfl⟩)
    hY hl B (s:=0) ⟨le_rfl,hR.le⟩).2.2
  refine ⟨w,⟨hR,hw₁,hw₂,hw₃,hw₄⟩,?_⟩
  intro u F b hF hmod hu hs
  refine ⟨_,initial_volume hu hs hG,(hF.add contMDiff_const).sub hg,?_⟩
  intro s hsr y z hyz
  have hb : BddAbove (insert 0 {a : ℝ | ∃ i x y, dist x y ≤ s ∧
      a = |logs Y B G i x-logs Y B G i y|}) := by
    refine ⟨Ω s+L*s,?_⟩
    rintro _ (rfl|⟨i,x,y,hxy,rfl⟩)
    · exact add_nonneg (hnn s (Ioc_subset_Icc_self hsr)) (mul_nonneg hL hsr.1.le)
    dsimp only [logs,B]
    rw [add_zero,add_zero,sub_sub_sub_comm]
    have hr' := hxy.trans hsr.2
    exact (abs_sub _ _).trans (add_le_add
      (((hY i).2.2.2.2.2.2 _ _ hr').trans (hm ⟨dist_nonneg,hr'⟩ (Ioc_subset_Icc_self hsr) hxy))
      ((hl _ _).trans (mul_le_mul_of_nonneg_left hxy hL)))
  apply le_csSup hb
  refine .inr ⟨⟨F,hmod⟩,y,z,hyz,?_⟩
  dsimp only [logs,B,Y]
  congr 1
  ring

/-- The two scales are fixed by the original solution. -/
structure Original (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    (u : M → ℝ) (P K C : ℝ) : Prop where
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ u
  scale : topScale E u = K
  size : 2 ≤ K
  positive : 1 ≤ P
  order : P ≤ K
  value : ∀ x, |u x| ≤ C-1
  gradient : ∀ x, ‖mvfderiv 𝓘(ℝ,E) u x‖ ≤ √P
  hess : hessianSup (E:=E) u ≤ 2*K

theorem original_large (hd : finrank ℝ E = 2*n) (hn : 0 < n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (R A : ℝ) (Ω : ℝ → ℝ) (hi : DiniAt Ω R 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 2 ≤ B ∧ ∀ (u F f : M → ℝ) (b : ℝ),
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R → solution n hw hχ u F b →
      LogVolume n hw u f → B < hessianSup (E:=E) u →
      Original E u (gradScale E u) (topScale E u) C ∧
      gradScale E u / topScale E u ∈ Ioc 0 δ := by
  have : NeZero (finrank ℝ E) := ⟨by omega⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=E)
      (V:=fun x : M ↦ TangentSpace I₀ x)
  obtain ⟨G,hG,hg'⟩ := dini_c1 hd hn hJ hw hχ hg R A Ω hi
  obtain ⟨H,hH,hh⟩ := top_controls_hessian (n:=n) hJ hw hg
  obtain ⟨D,_,hd'⟩ := TwoPoint.gradient_from_lipschitz (E:=E) (M:=M)
  refine ⟨G+1,by linarith,?_⟩
  intro δ hδ
  let Z := 2+G^2+G*H+(1+G^2)/δ
  refine ⟨Z+1+G*H,by unfold Z; linarith [sq_nonneg G,mul_nonneg hG.le hH,
    show 0 < (1+G^2)/δ by positivity],?_⟩
  intro u F f b hF hm hs hu hlarge
  have hc := hg' u F b hs hF hm
  let g := ⨆ x, ‖mfderiv I₀ 𝓘(ℝ) u x‖
  have hnorm (x : M) : ‖mfderiv I₀ 𝓘(ℝ) u x‖ ≤ g := by
    obtain ⟨L,hL,hl⟩ := Mollify.smooth_lipschitz Mollify.riemannian_chart_distance hu.1
    exact le_ciSup (show BddAbove (range fun y => ‖mfderiv I₀ 𝓘(ℝ) u y‖) from
      ⟨L*D,by
        rintro _ ⟨y,rfl⟩
        exact hd' _ _ hL (hu.1.mdifferentiable (by simp)) hl y⟩) x
  have hval (x : M) : |u x| ≤ ⨆ y, |u y| :=
    le_ciSup (isCompact_range hu.1.continuous.abs).bddAbove x
  let x := Classical.arbitrary M
  have hg₀ : 0 ≤ g := (norm_nonneg (mfderiv I₀ 𝓘(ℝ) u x)).trans (hnorm x)
  have h0 := (abs_nonneg _).trans (hval x)
  have hg₁ : g ≤ G := by linarith only [h0,hc,abs_nonneg b]
  have hk := hh u f G hu hG.le (fun y => (mvf_bound (hnorm y)).trans hg₁)
  have hz : Z < topScale E u := by linarith only [hk,hlarge]
  have hP : gradScale E u ≤ 1+G^2 :=
    add_le_add le_rfl (pow_le_pow_left₀ hg₀ hg₁ 2)
  have hp : 1 ≤ gradScale E u := le_add_of_nonneg_right (sq_nonneg _)
  have hpos := show 0 < (1+G^2)/δ by positivity
  have hle : 1+G^2 ≤ topScale E u := by
    unfold Z at hz; linarith only [hz,hpos,mul_nonneg hG.le hH]
  have hk' := zero_lt_one.trans_le (hp.trans (hP.trans hle))
  refine ⟨⟨hu.1,rfl,?_,hp,hP.trans hle,?_,?_,?_⟩,
    div_pos (zero_lt_one.trans_le hp) hk',?_⟩
  · unfold Z at hz
    linarith only [hz,hpos,mul_nonneg hG.le hH,sq_nonneg G]
  · intro y
    linarith only [hval y,abs_nonneg b,hg₀,hc]
  · intro y
    exact (mvf_bound (hnorm y)).trans (Real.le_sqrt_of_sq_le
      (show g^2 ≤ gradScale E u from le_add_of_nonneg_left one_pos.le))
  · unfold Z at hz
    linarith only [hz,hpos,hk,sq_nonneg G]
  · rw [div_le_iff₀ hk',mul_comm,← div_le_iff₀ hδ]
    unfold Z at hz
    exact (div_le_div_of_nonneg_right hP hδ.le).trans (by
      linarith only [hz,mul_nonneg hG.le hH,sq_nonneg G])


def initialBound (p : ℕ) (A C : ℝ) := Real.exp (p*(1+Real.exp (2*A*C)))

theorem initial_maximum [NeZero (finrank ℝ E)] (ho : Original E u P K C)
    (p : ℕ) (hA : 0 ≤ A) (hk : κ ∈ Icc 0 1) :
    maximum E p K P κ A C u ∈ Icc 1 (initialBound p A C) := by
  have hP := zero_lt_one.trans_le ho.positive
  have hK := hP.trans_le ho.order
  obtain ⟨⟨x,X,hX,hx⟩,htop⟩ := top_attained ho.smooth
  obtain ⟨_,hbound,hatt⟩ := max_attained ho.smooth p K P κ A C
  have h₁ : 1 ≤ maximum E p K P κ A C u := by
    refine le_trans ?_ (hbound x X hX)
    rw [score,weight,hx,ho.scale,Real.exp_nat_mul,← mul_pow]
    apply one_le_pow₀
    have hq : 1 ≤ phase E P κ A C u x := by
      refine (Real.one_le_exp_iff.mpr (mul_nonneg hA
        (show 0 ≤ C-u x by linarith only [(abs_le.mp (ho.value x)).2]))).trans
        (le_add_of_nonneg_left (div_nonneg (mul_nonneg hk.1 (sq_nonneg _)) hP.le))
    have hx' : 1/2 ≤ (K-1)/K := (le_div_iff₀ hK).mpr (by linarith only [ho.size])
    have hex : 2 ≤ Real.exp (phase E P κ A C u x) :=
      (show 2 ≤ phase E P κ A C u x+1 by linarith only [hq]).trans (Real.add_one_le_exp _)
    exact (show (1:ℝ) ≤ 2*(1/2) by norm_num).trans (mul_le_mul hex
      (hx'.trans (le_max_left _ _)) (by norm_num) (Real.exp_pos _).le)
  refine ⟨h₁,?_⟩
  obtain ⟨y,Y,hY,hy⟩ := hatt (lt_of_lt_of_le (by norm_num : (1:ℝ)/4 < 1) h₁)
  have hs : hessian I₀ u y Y Y / K ≤ 1 := by
    rw [div_le_iff₀ hK]
    linarith only [htop _ _ hY,ho.scale]
  have hq : phase E P κ A C u y ≤ 1+Real.exp (2*A*C) := by
    apply add_le_add
    · rw [div_le_iff₀ hP,one_mul]
      have hh := pow_le_pow_left₀ (norm_nonneg (mvfderiv I₀ u y)) (ho.gradient y) 2
      rw [Real.sq_sqrt hP.le] at hh
      exact (mul_le_of_le_one_left (sq_nonneg _) hk.2).trans hh
    · exact Real.exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (ho.value y)).1 hA,hA])
  rw [← hy,score,weight,initialBound]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le
    (pow_le_one₀ (le_max_right _ _) (max_le hs zero_le_one))).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg p)))

end MAKH.AB.Auxiliary
