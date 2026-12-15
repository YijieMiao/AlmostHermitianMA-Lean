module

public import DiniEndpoint.ABGeodesic

/-!
# Attainment for the test on the tangent bundle

The maximizing direction is included as a variable. This avoids any
differentiability or simplicity hypothesis on the top eigenvalue.
-/

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter Topology
open scoped ContDiff Manifold
namespace MAKH.AB

set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 140000
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]
  {u v w q : M → ℝ} {x : M}

open MAKH.Profile

/-- One compact atlas for all functions appearing in the comparison. -/
theorem disk_atlas :
    ∃ S : Set (M × M), IsCompact S ∧ Function.Surjective (fun z : S => z.1.2) ∧
    ∃ e : ∀ z : S, FrameSpace E ≃ₗᵢ[ℝ] TangentSpace I z.1.2,
      Continuous (fun z : S × FrameSpace E =>
        riemannianExp I M z.1.1.2 (e z.1 z.2)) ∧
      ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u →
      Continuous (fun z : S × FrameSpace E => mvfderiv I u z.1.1.2 (e z.1 z.2)) ∧
      Continuous (fun z : S × FrameSpace E =>
        hessian I u z.1.1.2 (e z.1 z.2) (e z.1 z.2)) := by
  obtain ⟨_,_,hn,_⟩ :=
    exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog (I:=I) (M:=M)
  choose A f g ho hx hf using normal_frame_maps hn
  have hb (x : M) : ∃ r > 0, closedBall x r ⊆ A x :=
    Metric.nhds_basis_closedBall.mem_iff.mp ((ho x).mem_nhds (hx x))
  choose r hr hr' using hb
  have hcov : univ ⊆ ⋃ i, ball i (r i) :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (hr x)⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_ball) hcov
  let S := ⋃ i ∈ (s : Set M), ({i} : Set M) ×ˢ closedBall i (r i)
  have hS : IsCompact S := s.finite_toSet.isCompact_biUnion fun i _ =>
    isCompact_singleton.prod (isCompact_closedBall i (r i))
  have hsur : Function.Surjective (fun z : S => z.1.2) := by
    intro y
    obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    exact ⟨⟨(i,y),mem_iUnion₂.mpr ⟨i,hi,rfl,ball_subset_closedBall hy⟩⟩,rfl⟩
  have hm (w : S) : w.val.2 ∈ A w.val.1 := by
    obtain ⟨i,_,h⟩ := mem_iUnion₂.mp w.property
    have he : w.val.1 = i := h.1
    rw [he]
    exact hr' _ h.2
  choose e he _ using fun z : S => (hf _ _ (hm z)).1
  refine ⟨S,hS,hsur,e,?_,?_⟩
  · have hc := atlas_continuous (s:=s) (r:=r) (f:=f)
      fun i y hy a => ((hf i y (hr' i hy)).2.1 a).continuousAt
    exact hc.congr fun p => congrFun (he p.1) p.2
  intro u hu
  let V := fun i y a => (u (f i y a) - u y) / (1:ℝ)
  have hV (i y : M) (hy : y ∈ closedBall i (r i)) (a : FrameSpace E) :
      ContMDiffAt (I.prod 𝓘(ℝ,FrameSpace E)) 𝓘(ℝ) ∞ (Function.uncurry (V i)) (y,a) :=
    (((hu _).comp (y,a) ((hf i y (hr' i hy)).2.1 a)).sub
      ((hu _).comp (y,a) contMDiffAt_fst)).div₀ contMDiffAt_const one_ne_zero
  have eq (z : S) : V z.1.1 z.1.2 =
      tangentPotential I u (fun _ => 1) z.1.2 ∘ e z := by
    unfold V
    rw [he z]
    rfl
  have hc : Continuous (fun z : S × FrameSpace E =>
      fderiv ℝ (V z.1.1.1 z.1.1.2) z.2) :=
    atlas_continuous (s:=s) (r:=r) (f:=fun i y => fderiv ℝ (V i y))
      fun i y hy a => (smooth_fiber_derivative (hV i y hy a)).continuousAt
  have hc' : Continuous (fun z : S × FrameSpace E =>
      Jet.d2 (V z.1.1.1 z.1.1.2) z.2) :=
    atlas_continuous (s:=s) (r:=r) (f:=fun i y => Jet.d2 (V i y))
      fun i y hy a => (smooth_fiber_derivative (smooth_fiber_derivative
        (hV i y hy a))).continuousAt
  have ht := tangent_smooth hu (contMDiff_const (c:=(1:ℝ))) (fun _ => one_pos)
  have hj := normal_jet hu (contMDiff_const (c:=(1:ℝ))) (fun _ => one_pos)
  have h0 : Continuous (fun z : S × FrameSpace E => (z.1,(0:FrameSpace E))) := by fun_prop
  constructor
  · apply ((hc.comp h0).clm_apply continuous_snd).congr
    intro z
    simp only [Function.comp_apply,eq z.1,frame_deriv _ (ht _),map_zero,
      ContinuousLinearMap.comp_apply,(hj _ _).1,div_one]
    rfl
  · apply (((hc'.comp h0).clm_apply continuous_snd).clm_apply continuous_snd).congr
    intro z
    simp only [Function.comp_apply,eq z.1,frame_hess _ (ht _),map_zero,(hj _ _).2,div_one]

def score (p : ℕ) (K : ℝ) (v q : M → ℝ) (x : M) (X : TangentSpace I x) :=
  weight p (hessian I v x X X / K) (q x)

def test (p : ℕ) (K b : ℝ) (v w q c : M → ℝ) (x : M) (X z : TangentSpace I x) :=
  score p K v q x X + b * (w (riemannianExp I M x z) - v x -
    mvfderiv I v x z - (K*‖z‖^2/2) * c x)

theorem test_maximum [Nonempty M] [Nontrivial (FrameSpace E)]
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hw : Continuous w)
    (hq : Continuous q) {c : M → ℝ} (hc : Continuous c)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (p : ℕ) (K b : ℝ) :
    ∃ (x : M) (X z : TangentSpace I x), ‖X‖ = 1 ∧ ‖z‖ ≤ ρ ∧
      ∀ (y : M) (Y a : TangentSpace I y), ‖Y‖ = 1 → ‖a‖ ≤ ρ →
        test p K b v w q c y Y a ≤ test p K b v w q c x X z := by
  obtain ⟨S,hS,hs,e,hexp,hjets⟩ := disk_atlas (I:=I) (M:=M)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : Nonempty S := hs.nonempty
  let f (z : S × FrameSpace E × FrameSpace E) := test p K b v w q c z.1.1.2 (e z.1 z.2.1) (e z.1 z.2.2)
  have h1 : Continuous (fun z : S × FrameSpace E × FrameSpace E => z.1.1.2) := by fun_prop
  have h2 : Continuous (fun z : S × FrameSpace E × FrameSpace E => (z.1,z.2.1)) := by fun_prop
  have h3 : Continuous (fun z : S × FrameSpace E × FrameSpace E => (z.1,z.2.2)) := by fun_prop
  have h4 : Continuous (fun z : S × FrameSpace E × FrameSpace E => ‖e z.1 z.2.2‖) := by
    simp only [LinearIsometryEquiv.norm_map]
    exact h3.snd.norm
  have hf : Continuous f := by
    have hH := (hjets v hv).2.comp h2
    have hd := (hjets v hv).1.comp h3
    have hy := hw.comp (hexp.comp h3)
    have hf' := hq.comp h1
    have hu := hv.continuous.comp h1
    have hC := hc.comp h1
    simp only [Function.comp_def] at hH hd hy hf' hu hC
    exact (((continuous_const.mul hf').rexp).mul (((hH.div_const K).max continuous_const).pow p)).add
      (continuous_const.mul (((hy.sub hu).sub hd).sub
        (((continuous_const.mul (h4.pow 2)).div_const 2).mul hC)))
  obtain ⟨⟨z,X,a⟩,⟨_,hX,ha⟩,hmax⟩ :=
    (isCompact_univ.prod ((isCompact_sphere 0 1).prod (isCompact_closedBall 0 ρ))).exists_isMaxOn
      (univ_nonempty.prod ((NormedSpace.sphere_nonempty.mpr zero_le_one).prod
        ⟨0,mem_closedBall_self hρ⟩)) hf.continuousOn
  refine ⟨z.1.2,e z X,e z a,by simpa using mem_sphere_zero_iff_norm.mp hX,
    by simpa using mem_closedBall_zero_iff.mp ha,?_⟩
  intro y Y a' hY ha'
  obtain ⟨z',rfl⟩ := hs y
  obtain ⟨V,rfl⟩ := (e z').surjective Y
  obtain ⟨w',rfl⟩ := (e z').surjective a'
  exact hmax (show (z',V,w') ∈ univ ×ˢ sphere (0:FrameSpace E) 1 ×ˢ closedBall 0 ρ
    from ⟨mem_univ _,mem_sphere_zero_iff_norm.mpr (by simpa using hY),
      mem_closedBall_zero_iff.mpr (by simpa using ha')⟩)

end MAKH.AB
