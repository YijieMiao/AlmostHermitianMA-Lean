module
public import MAKH.AccelJet

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace MAKH.Accel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def tilt (A : V →L[ℝ] V) (v H : V) := H + A v
def extra (A B : V →L[ℝ] V) (v H : V) := B v + (2:ℝ) • A H

theorem orthogonal_jet {L : ℝ → V →L[ℝ] V} (hc : ContDiffAt ℝ ∞ L 0)
    (h0 : L 0 = ContinuousLinearMap.id ℝ _) (hi : ∀ᶠ t in 𝓝 (0:ℝ), ∀ v, ‖L t v‖ = ‖v‖) :
    let A := deriv L 0
    let B := deriv (deriv L) 0
    (∀ v, ⟪v,A v⟫ = 0) ∧ (∀ v w, ⟪v,A w⟫ = -⟪w,A v⟫) ∧
      ∀ v, ⟪v,B v⟫ = -‖A v‖^2 := by
  intro A B
  have hp (v : V) : ⟪v,A v⟫ = 0 ∧ ⟪v,B v⟫ = -‖A v‖^2 := by
    let f := fun t => L t v
    let g := fun t => deriv L t v
    have hf : HasDerivAt f (A v) 0 := by
      simpa only [map_zero,add_zero] using
        ((hc.differentiableAt (by simp)).hasDerivAt.clm_apply (hasDerivAt_const (0:ℝ) v))
    have hg : HasDerivAt g (B v) 0 := by
      simpa only [map_zero,add_zero] using
        (((hc.derivWithin (m:=1) (by simp)).differentiableAt one_ne_zero).hasDerivAt.clm_apply
          (hasDerivAt_const (0:ℝ) v))
    have hzero : (fun t => ⟪f t,g t⟫) =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := by
      filter_upwards [eventually_eventually_nhds.mpr hi,
        ((hc.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))] with t ht hd
      have hd' : HasDerivAt f (g t) t := by
        simpa only [map_zero,add_zero] using
          ((hd.differentiableAt one_ne_zero).hasDerivAt.clm_apply (hasDerivAt_const t v))
      have he : (fun s => ⟪f s,f s⟫) =ᶠ[𝓝 t] fun _ => ‖v‖^2 := by
        filter_upwards [ht] with s hs
        rw [real_inner_self_eq_norm_sq,show ‖f s‖ = ‖v‖ from hs v]
      have hh := (hd'.inner ℝ hd').unique ((hasDerivAt_const t _).congr_of_eventuallyEq he)
      rw [real_inner_comm (f t)] at hh
      linarith
    have h1 := hzero.self_of_nhds
    have h2 := (hf.inner ℝ hg).unique ((hasDerivAt_const (0:ℝ) _).congr_of_eventuallyEq hzero)
    have he : f 0 = v := by simp [f,h0]
    change ⟪f 0,g 0⟫ = 0 at h1
    rw [he] at h1 h2
    change ⟪v,B v⟫ + ⟪A v,A v⟫ = 0 at h2
    rw [real_inner_self_eq_norm_sq] at h2
    exact ⟨h1,by linarith⟩
  refine ⟨fun v => (hp v).1,?_,fun v => (hp v).2⟩
  intro v w
  have h := (hp (v+w)).1
  rw [map_add,inner_add_right,inner_add_left,inner_add_left,(hp v).1,(hp w).1] at h
  linarith

theorem tilted_jet {L : ℝ → V →L[ℝ] V} (hc : ContDiffAt ℝ ∞ L 0)
    (h0 : L 0 = ContinuousLinearMap.id ℝ _) (X v H : V) :
    let A := deriv L 0
    let B := deriv (deriv L) 0
    let c := fun t : ℝ => (t • X,L t (v+t • H))
    (∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ c s) ∧
    HasDerivAt c (X,tilt A v H) 0 ∧
    HasDerivAt (deriv c) (0,extra A B v H) 0 := by
  intro A B c
  have hv (s : ℝ) : HasDerivAt (fun t : ℝ => v+t • H) H s := by
    simpa using ((hasDerivAt_id' s).smul_const H).const_add v
  have hx (s : ℝ) : HasDerivAt (fun t : ℝ => t • X) X s := by
    simpa using (hasDerivAt_id' s).smul_const X
  have hd : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt c
      (X,deriv L s (v+s • H) + L s H) s := by
    filter_upwards [((hc.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))]
      with s hs
    exact (hx s).prodMk ((hs.differentiableAt one_ne_zero).hasDerivAt.clm_apply (hv s))
  have hdd := ((hc.derivWithin (m:=1) (by simp)).differentiableAt one_ne_zero).hasDerivAt
  have h := (hdd.clm_apply (hv 0)).add ((hc.differentiableAt (by simp)).hasDerivAt.clm_apply
    (hasDerivAt_const (0:ℝ) H))
  refine ⟨hd.mono (fun _ h => h.differentiableAt),?_,?_⟩
  · simpa only [tilt,h0,zero_smul,add_zero,ContinuousLinearMap.id_apply,
      show A = deriv L 0 from rfl,add_comm] using hd.self_of_nhds
  · have he := (hasDerivAt_const (0:ℝ) X).prodMk h
    simp only [zero_smul,add_zero,map_zero,add_assoc,← two_smul ℝ] at he
    exact he.congr_of_eventuallyEq (hd.mono fun _ h => h.deriv)

end MAKH.Accel
