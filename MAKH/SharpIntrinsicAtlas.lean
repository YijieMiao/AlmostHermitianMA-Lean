module

public import MAKH.SharpIntrinsic
public import MAKH.AscoliApprox

@[expose] public section

/-! A fixed finite coordinate cover and the exact Hölder norm used in the
compactness argument. All thresholds precede the approximating solution. -/

noncomputable section
namespace MAKH.Sharp
open Set Metric MAKH.AH MAKH.Chart Bundle
open scoped NNReal Manifold ContDiff

variable {m n : ℕ}
local notation "d" => Fin (m+1)
local notation "V" => EuclideanSpace ℝ (Fin (m+1))

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) M]
  [CompactSpace M] [ConnectedSpace M] [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (m+1)))
    (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
  [IsRiemannianManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) M]
  {J : EndField (EuclideanSpace ℝ (Fin (m+1))) M}
  {ωg χ : TwoField (EuclideanSpace ℝ (Fin (m+1))) M}

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem exact_intrinsic_atlas (hd : Module.finrank ℝ V = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) :
    ∃ (s : Finset M) (r : M → ℝ), (∀ x, 0 < r x) ∧
    (∀ x, closedBall (chartAt V x x) (r x) ⊆ (chartAt V x).target) ∧
    let p := fun x : s ↦ x.val
    let U := fun x : s ↦ closedBall (chartAt V x.val x.val) (r x.val)
    let A := fun x : s ↦ closedBall (chartAt V x.val x.val) (r x.val/2)
    let e := EuclideanSpace.basisFun d ℝ
    CoordinateCover p A ∧
    ∀ α : ℝ≥0, 0 < α → α < 1 → ∀ (K : ℝ) (B L H : ℝ≥0),
    ∃ t : ℝ, 0 < t ∧ ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 < C ∧
    ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ) 3 φ → (∀ x, |F x| ≤ K) → HolderWith B α F →
      let u := fun a ↦ localPotential V φ (p a)
      (∀ a, ∀ z ∈ U a, ‖fderiv ℝ (u a) z‖ ≤ L) →
      (∀ a, ∀ z ∈ U a, ‖Jet.d2 (u a) z‖ ≤ H) →
      (∀ a, ∀ x ∈ U a, ∀ y ∈ U a, dist x y ≤ ρ → ‖Jet.d2 (u a) x - Jet.d2 (u a) y‖ < t) →
      |b| + chartHolder p A e α φ ≤ C ∧
      (∀ a, ∀ x ∈ A a, JetBound C (u a) x) ∧
      ∀ a j k, ∀ x ∈ A a, ∀ y ∈ A a, x ≠ y →
        partialHolderQuotient α (u a) (e j) (e k) x y ≤ C := by
  classical
  choose r hr hsub hest using exact_intrinsic hd hJ hw hχ
  let W := fun x : M ↦ (chartAt V x).source ∩ (chartAt V x) ⁻¹' ball (chartAt V x x) (r x/2)
  have ho (x : M) : IsOpen (W x) := (chartAt V x).isOpen_inter_preimage isOpen_ball
  have hcov : univ ⊆ ⋃ x, W x := fun x _ ↦
    mem_iUnion.mpr ⟨x,mem_chart_source V x,mem_ball_self (half_pos (hr x))⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover W ho hcov
  have hne : s.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    obtain ⟨y,hy,_⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨y,hy⟩
  refine ⟨s,r,hr,hsub,?_⟩
  intro p U A e
  have hAU (a : s) : A a ⊆ U a := closedBall_subset_closedBall (half_le_self (hr a.val).le)
  refine ⟨⟨fun _ ↦ isCompact_closedBall _ _,fun _ ↦ convex_closedBall _ _,
    fun a ↦ (hAU a).trans (hsub a.val),?_⟩,?_⟩
  · intro x
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨⟨y,hy⟩,hxy.1,ball_subset_interior_closedBall hxy.2⟩
  intro α hα hα' K B L H
  choose t ht hsharp using fun x ↦ hest x (r x) (hr x) le_rfl α hα hα' K B L H
  obtain ⟨a₀,_,hmin⟩ := Finset.exists_min_image s t hne
  refine ⟨t a₀,ht a₀,?_⟩
  intro ρ hρ
  choose D hD using fun x ↦ hsharp x ρ hρ
  obtain ⟨a₁,_,hmax⟩ := Finset.exists_max_image s D hne
  obtain ⟨C₀,hC₀,hzero⟩ := uniform_zero_order hd hJ hw hχ K
  let T := C₀ + L + H + D a₁
  have hT : 0 < T := by unfold T; positivity
  have ht₀ : C₀ ≤ T := by unfold T; linarith [L.coe_nonneg,H.coe_nonneg,(D a₁).coe_nonneg]
  have ht₁ : (L:ℝ) ≤ T := by unfold T; linarith [H.coe_nonneg,(D a₁).coe_nonneg]
  have ht₂ : (H:ℝ) ≤ T := by unfold T; linarith [L.coe_nonneg,(D a₁).coe_nonneg]
  have ht₃ : (D a₁:ℝ) ≤ T := by unfold T; linarith [L.coe_nonneg,H.coe_nonneg]
  let C := max T (C₀ + (3*T + ∑ _a : s, ∑ _j : d, ∑ _k : d, T))
  have hTC : T ≤ C := le_max_left _ _
  refine ⟨C,hT.trans_le hTC,?_⟩
  intro φ F b hsφ hφ hK hF u hL hH hosc
  obtain ⟨hb,hval⟩ := hzero φ F b hsφ hK
  have hjet (a : s) (z : V) (hz : z ∈ A a) : JetBound T (u a) z := by
    obtain ⟨hl,hh⟩ := (hval ((chartAt V (p a)).symm z)).1
    exact ⟨(Real.norm_eq_abs _).le.trans ((abs_le.mpr ⟨hl,hh.trans hC₀.le⟩).trans ht₀),
      (hL a z (hAU a hz)).trans ht₁,(hH a z (hAU a hz)).trans ht₂⟩
  have hq (a : s) (j k : d) (x : V) (hx : x ∈ A a) (y : V) (hy : y ∈ A a) (hne' : x ≠ y) :
      partialHolderQuotient α (u a) (e j) (e k) x y ≤ T := by
    have h := hD a.val φ F b hsφ hφ hK hF (hL a) (hH a)
      (fun z hz w hw' hzw ↦ (hosc a z hz w hw' hzw).trans_le (hmin a.val a.property))
    have hh := h.dist_le hx hy
    rw [dist_eq_norm,dist_eq_norm] at hh
    have ht' : (D a.val : ℝ) ≤ T := (show (D a.val:ℝ) ≤ D a₁ from
      by exact_mod_cast hmax a.val a.property).trans ht₃
    unfold partialHolderQuotient
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hne') _)]
    have hentry := d2_entry (Jet.d2 (u a) x - Jet.d2 (u a) y) j k
    have hh' := hentry.trans (hh.trans (mul_le_mul_of_nonneg_right ht'
      (Real.rpow_nonneg (norm_nonneg _) _)))
    simpa [e,secondPartial,Jet.d2] using hh'
  have hsum : (∑ a, ∑ j, ∑ k, partialHolderSeminorm α (u a) (e j) (e k) (interior (A a))) ≤
      ∑ _a : s, ∑ _j : d, ∑ _k : d, T := by
    refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum fun k _ ↦ Real.sSup_le ?_ hT.le
    rintro _ ⟨x,hx,y,hy,hne',rfl⟩
    exact hq a j k x (interior_subset hx) y (interior_subset hy) hne'
  refine ⟨(add_le_add hb (add_le_add (chartC2_le hT.le (p := p) (K := A) (u := φ)
    (fun a z hz ↦ hjet a z (interior_subset hz))) hsum)).trans (le_max_right _ _),?_,
    fun a j k x hx y hy hne' ↦ (hq a j k x hx y hy hne').trans hTC⟩
  intro a z hz
  obtain ⟨h₁,h₂,h₃⟩ := hjet a z hz
  exact ⟨h₁.trans hTC,h₂.trans hTC,h₃.trans hTC⟩

end MAKH.Sharp
