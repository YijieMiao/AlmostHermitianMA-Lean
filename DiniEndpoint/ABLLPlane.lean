module
public import DiniEndpoint.ABLLDensity

/-! Separation of the three terms of the lifted test function. -/

@[expose] public section
noncomputable section
open Bundle Set Module Filter Topology Manifold TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.AB
open MAKH.AH MAKH.Intrinsic Cov Largest OrbitCenter

set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {F f u w : M → ℝ} {x : M} {C t ε μ : ℝ} {ι : Type*} [Fintype ι]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Tx" => TangentSpace I₀ x
local notation "H" => TauCeti.Manifold.hessian I₀
local notation "NormalAt" => Normal (I:=I₀) x


namespace DiagonalGauge

variable {P R B : ℝ} [DecidableEq ι]

variable {K L U : ℝ}
local notation "Idx" => Fin n ⊕ Fin n

private theorem affine_graph {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →L[ℝ] V) (z : V) {f : V × V → ℝ} (hf : ContDiffAt ℝ 2 f (0,z)) :
    ContDiffAt ℝ 2 (fun a => f (a,z + T a)) 0 := by
  let g := fun a => (a,z + T a)
  have hg : ContDiffAt ℝ 2 g 0 := contDiffAt_id.prodMk (contDiffAt_const.add T.contDiff.contDiffAt)
  exact ContDiffAt.comp 0 (by simpa only [g,map_zero,add_zero] using hf :
    ContDiffAt ℝ 2 f (g 0)) hg

theorem lift_plane (Q : DiagonalGauge n J ωg u F x)
    (T : Tx →L[ℝ] Tx) (z : Tx) {g s c : Tx → ℝ} {d : Tx → Tx →L[ℝ] ℝ}
    {r : Tx × Tx → ℝ} (hs : ContDiffAt ℝ 2 s 0) (hg : ContDiffAt ℝ 2 g 0)
    (hc : ContDiffAt ℝ 2 c 0) (hd : ContDiffAt ℝ 2 d 0) (hr : ContDiffAt ℝ 2 r (0,z))
    (K b : ℝ) :
    let l := plane K b (fun a => s a-b*g a) c d r
    let l₁ := fun a : Tx × Tx => r a - g a.1 - d a.1 a.2
    let l₂ := fun a : Tx × Tx => (K/2)*‖a.2‖^2*c a.1
    ContDiffAt ℝ 2 l (0,z) ∧
      Q.lift T l z = Q.L s + b*Q.lift T l₁ z - b*Q.lift T l₂ z := by
  intro l l₁ l₂
  refine ⟨plane_regular (a:=(0,z)) (hs.sub (contDiffAt_const.mul hg)) hc hd hr K b,?_⟩
  have h₁ : ContDiffAt ℝ 2 l₁ (0,z) :=
    (hr.sub (hg.comp (0,z) contDiffAt_fst)).sub
      ((hd.comp (0,z) contDiffAt_fst).clm_apply contDiffAt_snd)
  have h₂ : ContDiffAt ℝ 2 l₂ (0,z) :=
    (contDiffAt_const.mul (contDiffAt_snd.norm_sq ℝ)).mul (hc.comp (0,z) contDiffAt_fst)
  have he : l = fun a => s a.1 + b*l₁ a + (-b)*l₂ a := by
    funext a
    unfold l plane l₁ l₂
    ring
  have h₃ := affine_graph T z h₁
  have h₄ := affine_graph T z h₂
  unfold lift
  rw [he,Q.L_add (hs.add (contDiffAt_const.mul h₃)) (contDiffAt_const.mul h₄),
    Q.L_add hs (contDiffAt_const.mul h₃),Q.L_const_mul h₃,Q.L_const_mul h₄]
  ring

end DiagonalGauge
end MAKH.AB
