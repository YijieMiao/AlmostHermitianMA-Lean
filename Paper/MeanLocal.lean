module
public import Paper.MeanLimit

@[expose] public section
noncomputable section
open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace MAKH.BT.Radial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {f : E → ℝ} {R : ℝ}
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 100000

open ContinuousLinearMap
open scoped Convolution
namespace Kernel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : Kernel μ)
    {z : E} {e : ℝ}

open scoped Topology

variable {J : E →L[ℝ] E} {r : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- In unitary complex coordinates the nonnegativity of the Levi form
gives the sign of the real Laplacian by taking the trace twice. -/
theorem laplacian_nonneg (hJ : ∀ X, J (J X) = -X) (hN : ∀ X, ‖J X‖ = ‖X‖)
    (hp : ∀ X, 0 ≤ Jet.d2 f z X X + Jet.d2 f z (J X) (J X)) : 0 ≤ Δ f z := by
  let L : E →ₗᵢ[ℝ] E := ⟨J.toLinearMap,hN⟩
  let U := LinearIsometryEquiv.ofSurjective L (fun y => ⟨-J y,show J (-J y) = y by
    rw [map_neg,hJ,neg_neg]⟩)
  let b := stdOrthonormalBasis ℝ E
  have ht (c : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) :
      Δ f z = ∑ i, Jet.d2 f z (c i) (c i) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f c]
    simp [iteratedFDeriv_two_apply,Jet.d2]
  have hh : 0 ≤ Δ f z + Δ f z := by
    calc
      0 ≤ ∑ i, (Jet.d2 f z (b i) (b i) + Jet.d2 f z (J (b i)) (J (b i))) :=
        Finset.sum_nonneg fun i _ => hp (b i)
      _ = Δ f z + Δ f z := by
        rw [Finset.sum_add_distrib,← ht b]
        congr 1
        exact (ht (b.map U)).symm
  linarith

theorem local_smooth_psh (hR : 0 < R) (h : ∀ x ∈ closedBall z R, ContDiffAt ℝ 2 f x)
    (hp : ∀ x ∈ closedBall z R, ∀ X, 0 ≤ Jet.d2 f x X X + Jet.d2 f x (J X) (J X))
    (he : e ∈ Ioo 0 (R-r)) :
    SmoothPSH J (k.mollify f e) (closedBall z r) := by
  obtain ⟨g,hg,hc,heq⟩ := compact_extension hR h
  intro x hx
  have hxr := mem_closedBall.mp hx
  have hxR : dist x z + e < R := by linarith [he.2]
  have ha : k.mollify f e =ᶠ[𝓝 x] k.mollify g e :=
    k.eq_near he.1.le hxR (fun y hy => (heq y hy).eq_of_nhds.symm)
  refine ⟨(k.mollify_smooth hg.continuous he.1).contDiffAt.congr_of_eventuallyEq ha,?_⟩
  have hd : Jet.d2 (k.mollify f e) x = Jet.d2 (k.mollify g e) x :=
    (ha.fderiv (𝕜:=ℝ)).fderiv_eq
  rw [hd]
  apply k.levi_nonneg hg hc he.1 J
  intro y hy
  have hyR : y ∈ closedBall z R := closedBall_subset_closedBall' (by linarith : e + dist x z ≤ R) hy
  have hb : Jet.d2 g y = Jet.d2 f y := ((heq y hyR).fderiv (𝕜:=ℝ)).fderiv_eq
  rw [hb]
  exact hp y hyR

theorem local_c2 (hR : 0 < R) (hr : r < R)
    (h : ∀ x ∈ closedBall z R, ContDiffAt ℝ 2 f x) :
    TendstoUniformlyOn (k.mollify f) f (𝓝[>] 0) (closedBall z r) ∧
    TendstoUniformlyOn (fun e => fderiv ℝ (k.mollify f e)) (fderiv ℝ f)
      (𝓝[>] 0) (closedBall z r) ∧
    TendstoUniformlyOn (fun e => Jet.d2 (k.mollify f e)) (Jet.d2 f)
      (𝓝[>] 0) (closedBall z r) := by
  obtain ⟨g,hg,hc,heq⟩ := compact_extension hR h
  obtain ⟨h₀,h₁,h₂⟩ := k.uniform_c2 hg hc
  have hm : ∀ᶠ e in 𝓝[>] 0, ∀ x ∈ closedBall z r, k.mollify g e =ᶠ[𝓝 x] k.mollify f e := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hr)] with e he x hx
    exact k.eq_near he.1.le (by linarith [mem_closedBall.mp hx,he.2] : dist x z + e < R)
      (fun y hy => (heq y hy).eq_of_nhds)
  have h' (x) (hx : x ∈ closedBall z r) := heq x (closedBall_subset_closedBall hr.le hx)
  refine ⟨(h₀.tendstoUniformlyOn.congr_right fun x hx => (h' x hx).eq_of_nhds).congr ?_,
    (h₁.tendstoUniformlyOn.congr_right fun x hx => (h' x hx).fderiv_eq).congr ?_,
    (h₂.tendstoUniformlyOn.congr_right fun x hx => ((h' x hx).fderiv (𝕜:=ℝ)).fderiv_eq).congr ?_⟩
  · exact hm.mono fun _ he x hx => (he x hx).eq_of_nhds
  · exact hm.mono fun _ he x hx => (he x hx).fderiv_eq
  · exact hm.mono fun _ he x hx => ((he x hx).fderiv (𝕜:=ℝ)).fderiv_eq

variable [Nontrivial E]

/-- Radial convolution gives the actual decreasing smooth sequence on
every smaller closed ball. No perturbation of the potentials is needed. -/
theorem decreases (hJ : ∀ X, J (J X) = -X) (hN : ∀ X, ‖J X‖ = ‖X‖)
    (hR : 0 < R) (hr : r < R) (h : ∀ x ∈ closedBall z R, ContDiffAt ℝ 2 f x)
    (hp : ∀ x ∈ closedBall z R, ∀ X, 0 ≤ Jet.d2 f x X X + Jet.d2 f x (J X) (J X))
    {δ : ℕ → ℝ} (hs : ∀ i, δ i ∈ Ioo 0 (R-r)) (ha : Antitone δ)
    (ht : Tendsto δ atTop (𝓝[>] 0)) :
    DecreasesTo J z r f (fun i => k.mollify f (δ i)) := by
  refine ⟨fun i => k.local_smooth_psh hR h hp (hs i),?_,?_⟩
  · intro x hx i j hij
    have hsub : closedBall x (R-r) ⊆ closedBall z R :=
      closedBall_subset_closedBall' (by linarith [mem_closedBall.mp hx])
    exact k.monotone (fun y hy => h y (hsub hy))
      (fun y hy => laplacian_nonneg hJ hN (hp y (hsub (ball_subset_closedBall hy))))
      (Ioo_subset_Icc_self (hs j)) (Ioo_subset_Icc_self (hs i)) (ha hij)
  · intro x hx
    exact ((k.local_c2 hR hr h).1.tendsto_at hx).comp ht

end Kernel
end MAKH.BT.Radial
