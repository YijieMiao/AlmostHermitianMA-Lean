module

public import MAKH.ViscIsometryBase
public import MAKH.ViscEK

@[expose] public section

noncomputable section
namespace MAKH.ViscIsometry

open MAKH.Frozen MAKH.Perron Matrix Set Metric Filter Topology

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {u : V → ℝ} {l L : ℝ}
local notation "E" => EuclideanSpace ℝ d
local notation "e₀" => EuclideanSpace.basisFun d ℝ

omit [Nonempty d] in
private theorem basis_map (e : OrthonormalBasis d ℝ V) (i : d) :
    e.repr.symm (e₀ i) = e i := by
  rw [EuclideanSpace.basisFun_apply,← e.repr_self i,e.repr.symm_apply_apply]

/-- Interior regularity in any finite-dimensional real inner product space
and any orthonormal coordinate frame. No values on the sphere enter. -/
theorem viscosity_interior (e : OrthonormalBasis d ℝ V)
    (hl : 0 < l) (hL : l ≤ L) (hG : UnitOperator l L G)
    (hc : ContinuousOn u (ball 0 1)) (hs : IsSubsolution e G u) (ht : IsSupersolution e G u) :
    ∀ x ∈ ball (0:V) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0 := by
  let T := e.repr.symm
  have hc' : ContinuousOn (u ∘ T) (ball 0 1) := by
    refine hc.comp T.continuous.continuousOn fun x hx => ?_
    simpa only [mem_ball_zero_iff,T.norm_map] using hx
  obtain ⟨hs',ht'⟩ := transport T (basis_map e) hs ht
  have hr := Frozen.viscosity_interior hl hL hG hc' hs' ht'
  intro x hx
  have hx' : e.repr x ∈ ball (0:E) 1 := by
    simpa only [mem_ball_zero_iff,e.repr.norm_map] using hx
  have hd : ContDiffAt ℝ 2 u x := by
    have h := (hr _ hx').1.comp x e.repr.contDiff.contDiffAt
    rwa [show (u ∘ T) ∘ e.repr = u by funext z;simp [T]] at h
  exact ⟨hd,equation_at hs ht hx hd⟩

/-- The full classical estimate in an arbitrary orthonormal frame.
The amplitude is taken on the open unit ball. Values outside it,
including prescribed arbitrary values on the sphere, are immaterial. -/
theorem classical_ek_open (e : OrthonormalBasis d ℝ V) (hl : 0 < l) (hL : l ≤ L) :
    ∃ D ν : ℝ, 0 < D ∧ 0 < ν ∧
      ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
      ∀ (u : V → ℝ) (a : ℝ), 0 ≤ a → (∀ y ∈ ball (0:V) 1, |u y| ≤ a) →
        (∀ x ∈ ball (0:V) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0) →
        ∀ y ∈ ball (0:V) (1/2), |u y| ≤ D*a ∧ ‖fderiv ℝ u y‖ ≤ D*a ∧
          ‖Jet.d2 u y‖ ≤ D*a ∧ ∀ z ∈ ball (0:V) (1/2),
          ‖Jet.d2 u y - Jet.d2 u z‖ ≤ D*a * ‖y-z‖^ν := by
  classical
  obtain ⟨D,ν,hD,hν,h⟩ := classical_ek_full (d:=d) hl hL
  refine ⟨D,ν,hD,hν,?_⟩
  intro G hG u a ha hb hu
  let T := e.repr.symm
  let f := fun z : E => if z ∈ ball (0:E) 1 then u (T z) else 0
  have he (z : E) (hz : z ∈ ball (0:E) 1) : f =ᶠ[𝓝 z] u ∘ T := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact ite_eq_left hy
  have he' (z : E) (hz : z ∈ ball (0:E) 1) : Jet.d2 f z = Jet.d2 (u ∘ T) z :=
    ((he z hz).fderiv (𝕜 := ℝ)).fderiv_eq
  have hm (z : E) (hz : z ∈ ball (0:E) 1) : T z ∈ ball (0:V) 1 := by
    simpa only [mem_ball_zero_iff,T.norm_map] using hz
  have hfb (z : E) (_ : z ∈ closedBall (0:E) 1) : |f z| ≤ a := by
    by_cases hz : z ∈ ball (0:E) 1
    · rw [(he z hz).self_of_nhds]
      exact hb _ (hm z hz)
    · simpa only [f,ite_eq_right hz,abs_zero] using ha
  have hfd (z : E) (hz : z ∈ ball (0:E) 1) :
      ContDiffAt ℝ 2 f z ∧ G (hessian e₀ f z) = 0 := by
    obtain ⟨hd,heq⟩ := hu _ (hm z hz)
    refine ⟨(hd.comp z T.contDiff.contDiffAt).congr_of_eventuallyEq (he z hz),?_⟩
    have hmat : hessian e₀ f z = hessian e₀ (u ∘ T) z := by
      ext i j
      exact congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A (e₀ i) (e₀ j)) (he' z hz)
    rw [hmat,hessian_comp T (basis_map e) hd,heq]
  have h1 (x : V) (hx : x ∈ ball (0:V) (1/2)) : e.repr x ∈ ball (0:E) (1/2) := by
    simpa only [mem_ball_zero_iff,e.repr.norm_map] using hx
  have h2 : ball (0:E) (1/2) ⊆ ball (0:E) 1 := ball_subset_ball (by norm_num)
  intro y hy
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h G hG f a ha hfb hfd _ (h1 y hy)
  have hy' := h2 (h1 y hy)
  have dy := (hu _ (hm _ hy')).1
  rw [(he _ hy').self_of_nhds,Function.comp_apply] at h₀
  rw [(he _ hy').fderiv_eq,norm_fderiv_comp T dy] at h₁
  rw [he' _ hy',norm_d2_comp T dy] at h₂
  have hT (z : V) : T (e.repr z) = z := e.repr.symm_apply_apply z
  rw [hT] at h₀ h₁ h₂
  refine ⟨h₀,h₁,h₂,?_⟩
  intro z hz
  have hz' := h2 (h1 z hz)
  have hd := h₃ _ (h1 z hz)
  rwa [he' _ hy',he' _ hz',norm_d2_sub_comp T dy (hu _ (hm _ hz')).1,hT,hT,
    ← map_sub,e.repr.norm_map] at hd

/-- Interior Evans–Krylov with a bound on the Lipschitz seminorm of the
first derivative. The constants are fixed before G, u and its amplitude. -/
theorem viscosity_ek_open (e : OrthonormalBasis d ℝ V) (hl : 0 < l) (hL : l ≤ L) :
    ∃ D ν : ℝ, 0 < D ∧ 0 < ν ∧
      ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
      ∀ (u : V → ℝ) (a : ℝ), 0 ≤ a → (∀ y ∈ ball (0:V) 1, |u y| ≤ a) →
        ContinuousOn u (ball 0 1) → IsSubsolution e G u → IsSupersolution e G u →
        (∀ x ∈ ball (0:V) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0) ∧
        ∀ y ∈ ball (0:V) (1/2), |u y| ≤ D*a ∧ ‖fderiv ℝ u y‖ ≤ D*a ∧
          ‖Jet.d2 u y‖ ≤ D*a ∧ ∀ z ∈ ball (0:V) (1/2),
          ‖fderiv ℝ u y - fderiv ℝ u z‖ ≤ D*a*‖y-z‖ ∧
          ‖Jet.d2 u y - Jet.d2 u z‖ ≤ D*a * ‖y-z‖^ν := by
  obtain ⟨D,ν,hD,hν,hek⟩ := classical_ek_open e hl hL
  refine ⟨D,ν,hD,hν,?_⟩
  intro G hG u a ha hb hc hs ht
  have hd := viscosity_interior e hl hL hG hc hs ht
  have hk := hek G hG u a ha hb hd
  have hdiff : ∀ x ∈ ball (0:V) (1/2), DifferentiableAt ℝ (fderiv ℝ u) x := by
    intro x hx
    have hx' : x ∈ ball (0:V) 1 := ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) hx
    exact ((hd x hx').1.fderiv_right (m := 1) le_rfl).differentiableAt_one
  refine ⟨hd,?_⟩
  intro y hy
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hk y hy
  refine ⟨h₀,h₁,h₂,fun z hz => ⟨?_,h₃ z hz⟩⟩
  exact (convex_ball (0:V) (1/2:ℝ)).norm_image_sub_le_of_norm_fderiv_le
    hdiff (fun x hx => (hk x hx).2.2.1) hz hy

/-- The exact two frozen-equation inputs to the chart argument in any
orthonormal basis, without a smooth Dirichlet hypothesis. -/
theorem frozen_pde [FiniteDimensional ℝ V] (e : OrthonormalBasis d ℝ V)
    (l L : ℝ) (hl : 0 < l) (hL : l ≤ L) :
    DirichletOnUnit e l L ∧ ∃ D ν : ℝ, 0 ≤ D ∧ 0 < ν ∧ EKOnUnit e l L D ν := by
  constructor
  · intro G hG w hw
    obtain ⟨u,hc,hb,hs,ht⟩ := Perron.dirichlet e G w hG.2.1 hG.2.2.1 hG.1 hl
      (fun P N hn => (hG.2.2.2 P N hn).1) (hw.mono sphere_subset_closedBall)
    exact ⟨u,hc,hb,viscosity_interior e hl hL hG (hc.mono ball_subset_closedBall) hs ht⟩
  obtain ⟨D,ν,hD,hν,hek⟩ := classical_ek_open e hl hL
  refine ⟨D,ν,hD.le,hν,?_⟩
  intro G hG u hb hu
  have hk := hek G hG u 1 zero_le_one (fun y hy => hb y (ball_subset_closedBall hy)) hu
  have h0 : (0:V) ∈ ball 0 (1/2) := mem_ball_self (by norm_num)
  refine ⟨by simpa only [mul_one] using (hk 0 h0).2.2.1,?_⟩
  intro y hy
  simpa only [mul_one,sub_zero] using (hk y hy).2.2.2 0 h0

end MAKH.ViscIsometry
