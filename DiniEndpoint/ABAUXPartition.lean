module
public import DiniEndpoint.ABAUXChart
public import DiniEndpoint.ABGeodesic
public import MAKH.TwoPointGradient
/-!
# The differentiated partition of unity

For each base point the value being approximated is subtracted from
every local summand before differentiating along a unit geodesic.
-/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Metric Module TauCeti.Manifold
open MAKH.Riemannian MAKH.AH MAKH.GeoPath MAKH.TwoPoint MAKH.TraceForward
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency false

private theorem product_bound {p g : ℝ → ℝ} {s A B : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (hp : ContDiff ℝ ∞ p) (hg : ContDiff ℝ ∞ g)
    (h₀ : |p 0| ≤ A) (h₁ : |deriv p 0| ≤ A) (h₂ : |deriv (deriv p) 0| ≤ A)
    (k₀ : |g 0| ≤ B) (k₁ : s*|deriv g 0| ≤ B) (k₂ : s^2*|deriv (deriv g) 0| ≤ B) :
    s*|deriv (fun t => p t * g t) 0| ≤ 4*A*B ∧
    s^2*|deriv (deriv (fun t => p t * g t)) 0| ≤ 4*A*B := by
  have hA := (abs_nonneg _).trans h₀
  have hB := (abs_nonneg _).trans k₀
  obtain ⟨hp',hpd⟩ := contDiff_infty_iff_deriv.mp hp
  obtain ⟨hg',hgd⟩ := contDiff_infty_iff_deriv.mp hg
  have hd : deriv (fun t => p t * g t) =
      fun t => deriv p t * g t + p t * deriv g t :=
    funext fun t => deriv_fun_mul (hp' t) (hg' t)
  have hb {x y : ℝ} (hx : |x| ≤ A) (hy : s*|y| ≤ B) : s*|x*y| ≤ A*B := by
    rw [abs_mul,mul_left_comm]
    exact mul_le_mul hx hy (by positivity) hA
  have hbb {x y : ℝ} (hx : |x| ≤ A) (hy : s*|y| ≤ B) : s^2*|x*y| ≤ A*B := by
    rw [sq,mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) hs').trans (hb hx hy)
  have hk₀ := (mul_le_of_le_one_left (abs_nonneg _) hs').trans k₀
  rw [hd,deriv_fun_add (((contDiff_infty_iff_deriv.mp hpd).1 0).fun_mul (hg' 0))
    ((hp' 0).fun_mul ((contDiff_infty_iff_deriv.mp hgd).1 0)),
    deriv_fun_mul ((contDiff_infty_iff_deriv.mp hpd).1 0) (hg' 0),
    deriv_fun_mul (hp' 0) ((contDiff_infty_iff_deriv.mp hgd).1 0)]
  constructor
  · refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hs.le).trans ?_
    rw [mul_add]
    exact (add_le_add (hb h₁ hk₀) (hb h₀ k₁)).trans (by nlinarith)
  · have hb' : s^2*|p 0 * deriv (deriv g) 0| ≤ A*B := by
      rw [abs_mul,mul_left_comm]
      exact mul_le_mul h₀ k₂ (by positivity) hA
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) (abs_add_le _ _))) (sq_nonneg _)).trans ?_
    simp only [mul_add]
    exact (add_le_add (add_le_add (hbb h₂ hk₀) (hbb h₁ k₁))
      (add_le_add (hbb h₁ k₁) hb')).trans_eq (by ring)

private theorem sum_bound {ι : Type*} [Fintype ι] {s a : ℝ}
    {u : ℝ → ℝ} {g : ι → ℝ → ℝ} {B : ι → ℝ} (hs : 0 < s)
    (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (he : ∀ t, u t-a = ∑ i, g i t)
    (hb : ∀ i, s*|deriv (g i) 0| ≤ B i ∧ s^2*|deriv (deriv (g i)) 0| ≤ B i) :
    s*|deriv u 0| ≤ ∑ i, B i ∧ s^2*|deriv (deriv u) 0| ≤ ∑ i, B i := by
  have hd : deriv u = fun t => ∑ i, deriv (g i) t := by
    rw [← deriv_sub_const_fun a,funext he]
    funext t
    exact deriv_fun_sum (fun i _ => (hg i).differentiable (by simp) _)
  rw [hd,deriv_fun_sum (A:=fun i => deriv (g i))
    (fun i _ => (contDiff_infty_iff_deriv.mp (hg i)).2.differentiable (by simp) _)]
  constructor
  · refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hs.le).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hb i).1
  · refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hb i).2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [Nonempty M]
local notation "I₀" => 𝓘(ℝ,E)

theorem smooth_bounds {p : M → ℝ} (hp : ContMDiff I₀ 𝓘(ℝ) ∞ p) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ x, |p x| ≤ A ∧ ∀ X : TangentSpace I₀ x, ‖X‖ = 1 →
      |mvfderiv I₀ p x X| ≤ A ∧ |hessian I₀ p x X X| ≤ A := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=E)
      (V:=fun x : M ↦ TangentSpace I₀ x)
  obtain ⟨D,hd⟩ := (isCompact_range hp.continuous.abs).bddAbove
  obtain ⟨L,hL,hl⟩ := Mollify.smooth_lipschitz Mollify.riemannian_chart_distance hp
  obtain ⟨G,_,hg⟩ := TwoPoint.gradient_from_lipschitz (E:=E) (M:=M)
  have hv := hg _ L hL (hp.mdifferentiable (by simp)) hl
  have hh := (hessianSup_le_iff_unit hp (hessianSup_nonneg hp)).mp le_rfl
  refine ⟨max 1 (max D (max (L*G) (hessianSup (E:=E) p))),le_max_left _ _,?_⟩
  intro x
  refine ⟨(hd (mem_range_self x)).trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro X hX
  have hm := (mvfderiv I₀ p x).le_opNorm X
  rw [Real.norm_eq_abs,hX,mul_one] at hm
  exact ⟨(hm.trans (mvf_bound (hv x))).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    (hh x X hX).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩


/-- Simultaneous approximation of arbitrary continuous data at a single
scale, with constants depending only on the fixed geometry. -/
theorem partition_average :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧ ∀ F : M → ℝ, Continuous F → ∀ s m : ℝ,
      s ∈ Ioc 0 r → 0 ≤ m → (∀ y z, dist y z ≤ s → |F y-F z| ≤ m) →
      ∃ u : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ u ∧
        ∀ y, |u y-F y| ≤ C*m ∧
          ∀ X : TangentSpace I₀ y, ‖X‖ = 1 →
            s*|mvfderiv I₀ u y X| ≤ C*m ∧ s^2*|hessian I₀ u y X X| ≤ C*m := by
  classical
  choose W r D ho hx hr hD hw using local_average E (M:=M)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover W ho
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  have hcov : univ ⊆ ⋃ i : ↥t, W i := by
    intro x h
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ht h)
    obtain ⟨hit,hix⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hit⟩,hix⟩
  obtain ⟨p,hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate I₀ isClosed_univ
    (fun i : ↥t => W i) (fun i => ho _) hcov
  have hs (x : M) : (∑ i : ↥t, p i x) = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using p.sum_eq_one (mem_univ x)
  choose A hA ha using fun i : ↥t => smooth_bounds (p i).contMDiff
  obtain ⟨i₀,_⟩ := mem_iUnion.mp (hcov (mem_univ (Classical.arbitrary M)))
  have : Nonempty ↥t := ⟨i₀⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image (Finset.univ : Finset ↥t)
    (fun i : ↥t => r i) Finset.univ_nonempty
  let B (j : ↥t) := 4*A j*D j
  have hb (j : ↥t) : 0 ≤ B j :=
    mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (hA j))) (zero_le_one.trans (hD j))
  refine ⟨min (r i) 1,1+∑ j, B j,lt_min (hr i) zero_lt_one,le_add_of_nonneg_right
    (Finset.sum_nonneg fun j _ => hb j),?_⟩
  intro F hF s m hsm hm hosc
  have hs' : s ≤ 1 := hsm.2.trans (min_le_right _ _)
  have hsr (j : ↥t) : s ∈ Ioc 0 (r j) := ⟨hsm.1,
    (hsm.2.trans (min_le_left _ _)).trans (hi j (Finset.mem_univ j))⟩
  choose g hg hq using fun j : ↥t => hw j F hF s m (hsr j) hm hosc
  let u := fun y => ∑ j, p j y*g j y
  have hu : ContMDiff I₀ 𝓘(ℝ) ∞ u := by
    have hc := hp.contMDiff_finsum_smul (fun j => ho j) (fun j => (hg j).contMDiffOn (s:=W j))
    simpa only [u,finsum_eq_sum_of_fintype,smul_eq_mul] using hc
  have hsumm : (∑ j, B j*m) ≤ (1+∑ j, B j)*m := by
    rw [← Finset.sum_mul,add_mul,one_mul]
    exact le_add_of_nonneg_left hm
  refine ⟨u,hu,?_⟩
  intro y
  have he (z : M) : u z-F y = ∑ j, p j z * (g j z-F y) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul]
    rfl
  constructor
  · rw [he]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine le_trans ?_ hsumm
    apply Finset.sum_le_sum
    intro j _
    by_cases hy : y ∈ W j
    · rw [abs_mul]
      refine (mul_le_mul (ha j y).1 (hq j y hy).1 (abs_nonneg _)
        (zero_le_one.trans (hA j))).trans ?_
      unfold B
      rw [mul_assoc _ (D j),mul_assoc 4]
      exact le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans (hA j))
        (mul_nonneg (zero_le_one.trans (hD j)) hm)) (by norm_num)
    · have hz : p j y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hp j h)
      rw [hz,zero_mul,abs_zero]
      exact mul_nonneg (hb _) hm
  intro X hX
  let γ := maximalGeodesic I₀ M y X
  let l (j : ↥t) := fun a => p j (γ a) * (g j (γ a)-F y)
  have hz : γ 0 = y := maximalGeodesic_zero _ _
  have hreg (j : ↥t) : ContDiff ℝ ∞ (l j) :=
    (path_regular (p j).contMDiff X).mul ((path_regular (hg j) X).sub contDiff_const)
  have hlo (j : ↥t) : s*|deriv (l j) 0| ≤ B j*m ∧ s^2*|deriv (deriv (l j)) 0| ≤ B j*m := by
    by_cases hy : y ∈ W j
    · obtain ⟨hp₀,hp'⟩ := ha j y
      obtain ⟨hp₁,hp₂⟩ := hp' X hX
      obtain ⟨hg₀,hg'⟩ := hq j y hy
      obtain ⟨hg₁,hg₂⟩ := hg' X hX
      obtain ⟨hp₁',hp₂'⟩ := along_geodesic ((p j).contMDiff.of_le (by simp)) X
      obtain ⟨hg₁',hg₂'⟩ := along_geodesic ((hg j).of_le (by simp)) X
      rw [← hp₁'] at hp₁
      rw [← hp₂'] at hp₂
      rw [← hg₁'] at hg₁
      rw [← hg₂'] at hg₂
      unfold B
      rw [mul_assoc _ (D j)]
      apply product_bound (p:=p j ∘ γ) (g:=fun a => (g j ∘ γ) a-F y)
        hsm.1 hs' (path_regular (p j).contMDiff X)
        ((path_regular (hg j) X).sub contDiff_const) _ hp₁ hp₂
      · simpa only [Function.comp_apply,hz] using hg₀
      · rw [deriv_sub_const_fun]
        exact hg₁
      · rw [deriv_sub_const_fun]
        exact hg₂
      · simpa only [Function.comp_apply,hz] using hp₀
    · have hp0 : y ∉ tsupport (p j) := fun h => hy (hp j h)
      have hc : ContinuousAt γ 0 := (geodesic_smooth X).continuousAt
      have heq : l j =ᶠ[𝓝 0] fun _ => 0 := by
        rw [← hz] at hp0
        filter_upwards [hc.eventually (notMem_tsupport_iff_eventuallyEq.mp hp0)] with a ha'
        change p j (γ a) = 0 at ha'
        simp [l,ha']
      rw [heq.deriv.deriv_eq,heq.deriv_eq]
      simpa using mul_nonneg (hb j) hm
  have hsum := sum_bound (u:=u ∘ γ) hsm.1 hreg (fun a => he (γ a)) hlo
  obtain ⟨h₁,h₂⟩ := along_geodesic (hu.of_le (by simp)) X
  rw [← h₁,← h₂]
  exact ⟨hsum.1.trans hsumm,hsum.2.trans hsumm⟩

end MAKH.AB.Auxiliary
