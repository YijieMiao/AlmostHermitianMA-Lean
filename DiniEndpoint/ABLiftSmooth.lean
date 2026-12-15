module
public import DiniEndpoint.ABLiftControl

/-! Smooth dependence of the two velocity and acceleration errors. -/
@[expose] public section
noncomputable section
open Filter Topology Metric Set ContinuousLinearMap
open scoped ContDiff
namespace MAKH.AB.Lift
open OrbitCenter Profile
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 170000
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ K : ℝ} {G : V × V → V} {b : V → V →L[ℝ] V →L[ℝ] V}
local notation "B" => V →L[ℝ] V →L[ℝ] V
local notation "Z" => V × V

open Bundle Manifold TauCeti.Manifold
open scoped Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [FiniteDimensional ℝ V]
  {g : M → V × V → V} {a : M → V → V →L[ℝ] V →L[ℝ] V} {x : M}
local notation "I₁" => I.prod 𝓘(ℝ,V)
local notation "I₂" => I.prod 𝓘(ℝ,V × V)

structure Controlled (G : V × V → V) (b : V → V →L[ℝ] V →L[ℝ] V) (ρ K : ℝ) : Prop where
  regular : RegularChange G ρ K
  first : Control (left G) ρ K
  second : Control (right G) ρ K
  velocity : Control (gap G) ρ K
  acceleration : Control (accel G) ρ K
  drift : Control (Lift.drift G b) ρ K
  raw : Control b ρ K

theorem family (hg : ∀ᶠ p : M × (V × V) in 𝓝 (x,0),
    ContMDiffAt I₂ 𝓘(ℝ,V) ∞ (Function.uncurry g) p)
    (ha : ∀ᶠ p : M × V in 𝓝 (x,0), ContMDiffAt I₁ 𝓘(ℝ,B) ∞ (Function.uncurry a) p) :
    ∀ᶠ p : M × V in 𝓝 (x,0),
      ContMDiffAt I₁ 𝓘(ℝ,V →L[ℝ] V) ∞ (Function.uncurry (fun y => left (g y))) p ∧
      ContMDiffAt I₁ 𝓘(ℝ,V →L[ℝ] V) ∞ (Function.uncurry (fun y => right (g y))) p ∧
      ContMDiffAt I₁ 𝓘(ℝ,V →L[ℝ] V) ∞ (Function.uncurry (fun y => gap (g y))) p ∧
      ContMDiffAt I₁ 𝓘(ℝ,B) ∞ (Function.uncurry (fun y => accel (g y))) p ∧
      ContMDiffAt I₁ 𝓘(ℝ,B) ∞ (Function.uncurry (fun y => drift (g y) (a y))) p := by
  let ins := fun (T : V →L[ℝ] V × V) (p : M × V) => (p.1,T p.2)
  have hi (T : V →L[ℝ] V × V) (p : M × V) : ContMDiffAt I₁ I₂ ∞ (ins T) p :=
    contMDiffAt_fst.prodMk (T.contDiff.contDiffAt.contMDiffAt.comp p contMDiffAt_snd)
  have ht (T : V →L[ℝ] V × V) : Tendsto (ins T) (𝓝 (x,0)) (𝓝 (x,0)) := by
    simpa only [ins,map_zero] using (hi T (x,0)).continuousAt.tendsto
  have ht' : Tendsto (fun p : M × V => (p.1,(0:V))) (𝓝 (x,0)) (𝓝 (x,0)) :=
    (continuous_fst.prodMk continuous_const).continuousAt.tendsto
  filter_upwards [ha,ht'.eventually ha,(ht 0).eventually hg,
    (ht (inr ℝ V V)).eventually hg,(ht (inl ℝ V V)).eventually hg] with p hb hb₀ h₀ hr hl
  let l := inl ℝ V V
  let r := inr ℝ V V
  have hj (T : V →L[ℝ] V × V) (h : ContMDiffAt I₂ 𝓘(ℝ,V) ∞ (Function.uncurry g) (ins T p)) :
      ContMDiffAt I₁ 𝓘(ℝ,(V × V) →L[ℝ] V) ∞
        (fun q => fderiv ℝ (g q.1) (T q.2)) p ∧
      ContMDiffAt I₁ 𝓘(ℝ,(V × V) →L[ℝ] (V × V) →L[ℝ] V) ∞
        (fun q => fderiv ℝ (fderiv ℝ (g q.1)) (T q.2)) p :=
    ⟨(smooth_fiber_derivative h).comp p (hi T p),
      (smooth_fiber_derivative (smooth_fiber_derivative h)).comp p (hi T p)⟩
  have hd (X : V) : ContMDiffAt I₁ 𝓘(ℝ,V × V) ∞
      (fun q : M × V => dir (g q.1) q.2 X) p := by
    have hH := (hj 0 h₀).2
    have hu : ContMDiffAt I₁ 𝓘(ℝ,V) ∞ (fun q : M × V => swapJet (g q.1) q.2 X) p :=
      ((hH.clm_apply
      (l.contDiff.contDiffAt.contMDiffAt.comp p contMDiffAt_snd)).clm_apply
        (contMDiffAt_const (c:=r X)) |>.sub ((hH.clm_apply
      (r.contDiff.contDiffAt.contMDiffAt.comp p contMDiffAt_snd)).clm_apply
        (contMDiffAt_const (c:=l X))))
    have he : (fun q : M × V => dir (g q.1) q.2 X) =
        (fun q : M × V => l X + r (swapJet (g q.1) q.2 X)) := by
      funext q
      simp [dir,l,r]
    rw [he]
    exact (contMDiffAt_const (c:=l X)).add (r.contDiff.contDiffAt.contMDiffAt.comp p hu)
  have h₁ : ContMDiffAt I₁ 𝓘(ℝ,V →L[ℝ] V) ∞
      (Function.uncurry (fun y => left (g y))) p :=
    TauCeti.contMDiffAt_clm_apply.mpr fun X => (hj r hr).1.clm_apply (hd X)
  have h₂ : ContMDiffAt I₁ 𝓘(ℝ,V →L[ℝ] V) ∞
      (Function.uncurry (fun y => right (g y))) p :=
    TauCeti.contMDiffAt_clm_apply.mpr fun X => (hj l hl).1.clm_apply (contMDiffAt_const (c:=r X))
  refine ⟨h₁,h₂,h₁.sub h₂,?_,?_⟩
  · apply TauCeti.contMDiffAt_clm_apply.mpr
    intro X
    apply TauCeti.contMDiffAt_clm_apply.mpr
    intro Y
    exact (((hj r hr).2.clm_apply (hd X)).clm_apply (hd Y)).sub
      (((hj l hl).2.clm_apply (contMDiffAt_const (c:=r X))).clm_apply
        (contMDiffAt_const (c:=r Y)))
  · have h₃ : ContMDiffAt I₁ 𝓘(ℝ,B) ∞ (fun q : M × V => a q.1 0) p :=
      hb₀.comp p (contMDiffAt_fst.prodMk contMDiffAt_const)
    apply TauCeti.contMDiffAt_clm_apply.mpr
    intro X
    apply TauCeti.contMDiffAt_clm_apply.mpr
    intro Y
    exact (h₁.clm_apply ((h₃.clm_apply (contMDiffAt_const (c:=X))).clm_apply
      (contMDiffAt_const (c:=Y)))).sub (h₂.clm_apply
        ((hb.clm_apply (contMDiffAt_const (c:=X))).clm_apply (contMDiffAt_const (c:=Y))))

end MAKH.AB.Lift
