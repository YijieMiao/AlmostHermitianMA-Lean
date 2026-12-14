module

public import MAKH.DifferenceLower
public import MAKH.DifferenceCoefficients
public import MAKH.DifferenceCoefficientsState

@[expose] public section
noncomputable section
open Filter Topology Set Metric TauCeti.PDE
open scoped ContDiff NNReal
namespace MAKH.Boot

variable {n : ℕ} {α : ℝ≥0}
local notation "X" => EuclideanSpace ℝ (Fin (n+1))
local notation "d" => Fin (n+1)

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false

/-- The direction v and the solution are fixed here. Every ellipticity and
Hölder constant is chosen before taking the difference quotient parameter
to zero. Ellipticity is needed only at the state of the centre p. -/
theorem first_local {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set X} (hα : 0 < α) (hα' : α < 1)
    (ho : IsOpen U) (p : X) (hp : p ∈ U) (z : X → Z) (u : X → ℝ)
    (F : Data X Z → ℝ) (hz : ContDiffOn ℝ 1 z U)
    (hdz : LocalHolder α U (fderiv ℝ z)) (hu : ContDiffOn ℝ 2 u U)
    (hdu : LocalHolder α U (fderiv ℝ (fderiv ℝ u)))
    (he : ∀ x ∈ U, F (state z u x) = 0)
    (hf : ContDiffAt ℝ ∞ F (state z u p)) (hell : Elliptic F (state z u p)) (v : X) :
    ∃ R : ℝ, 0 < R ∧ ∃ B : ℝ≥0,
      ContDiffOn ℝ 2 (fun x => fderiv ℝ u x v) (ball p R) ∧
      HolderOnWith B α (Jet.d2 (fun x => fderiv ℝ u x v)) (ball p R) := by
  obtain ⟨l,L,W,hw,hel⟩ := coeff_elliptic hell
  obtain ⟨S,hs,K,B,hsl,hd⟩ := slopeMean_local (E:=Data X Z) hf hw
  obtain ⟨R,hR,hsub,hmap,N,H,M,hstate,hdz',hm⟩ :=
    local_state hα hα' ho hp hz hdz hu hdu hs
  let K₁ := K*N
  let K₂ := K₁*(M*‖v‖₊) + B*max (H*‖v‖₊) (N*‖v‖₊)
  refine ⟨R,hR,derivative_holder u v p hR hα hα' (hu.mono hsub) (holder_hessian hstate)
    (l:=l) (L:=L) (Ka:=K₁) (K:=K₂) ?_⟩
  have ht : Tendsto (fun t : ℝ => ‖t • v‖) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => ‖t • v‖) := (continuous_id.smul continuous_const).norm
    simpa using (h.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hR)] with t ht₀ htv
  have hr : ‖t • v‖ < R := htv
  have hi : ball p (2*R) ⊆ ball p (3*R) := ball_subset_ball (by linarith)
  let a : X → CoeffDual (Data X Z) :=
    fun x => slopeMean F (state z u x) (state z u (x+t • v))
  have ha (x) (hx : x ∈ ball p (2*R)) :=
    hsl _ (hmap (hi hx)) _ (hmap (shift_ball hx hr))
  have hka : HolderOnWith K₁ α a (ball p (2*R)) :=
    slopeMean_holder (E:=Data X Z) hd hmap hstate hr
  refine ⟨fun x => coeff (a x),hel a _ (fun x hx => (ha x hx).1),coeff_Holder hka,?_⟩
  obtain ⟨hlow,hb⟩ := low_bounds (hz.mono hsub) (hu.mono hsub) hstate hdz' hm ht₀ hr
  have hneg : HolderOnWith K₂ α (fun x => -(a x (low z u v t x))) (ball p (2*R)) :=
    holder_apply_neg (E:=Data X Z) hka hlow (fun x hx => (ha x hx).2.1) hb
  refine hneg.congr ?_
  intro x hx
  have hx' := hsub (hi hx)
  have hy' := hsub (shift_ball hx hr)
  have he' := (ha x hx).2.2
  rw [he _ hy',he _ hx',sub_zero] at he'
  exact (quotient_pair (ho.contDiffOn_iff.mp hu hx') (ho.contDiffOn_iff.mp hu hy') (a x) he').symm

/-- The first derivative of a C²,α solution is again C²,α for any
locally smooth, rank-one elliptic equation in a finite-dimensional
state parameter z, gradient and Hessian. -/
theorem first_step (hα : 0 < α) (hα' : α < 1) :
    FirstStep (EuclideanSpace ℝ (Fin (n+1))) α := by
  intro Z _ _ _ U ho z u F hz hdz hu hdu he hf hell v
  have h (p) (hp : p ∈ U) :=
    first_local hα hα' ho p hp z u F hz hdz hu hdu he (hf p hp) (hell p hp) v
  constructor
  · intro p hp
    obtain ⟨R,hR,_,hc,_⟩ := h p hp
    exact (hc.contDiffAt (ball_mem_nhds p hR)).contDiffWithinAt
  · intro p hp
    obtain ⟨R,hR,B,_,hB⟩ := h p hp
    exact ⟨ball p R,ball_mem_nhds p hR,B,hB⟩

end MAKH.Boot
