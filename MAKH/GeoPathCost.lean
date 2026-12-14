module

public import MAKH.MovingCost
public import MAKH.TwoPointBarrier
public import MAKH.GeoPathDistance

@[expose] public section

noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.GeoPath

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {r : ℝ}

/-- Pure algebra of the curvature remainder. The factor p is retained. -/
theorem weighted_index_bound {D p r z q l b x y A B K : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hr : 0 < r)
    (hA : A ≤ (z-y^2) / r + 4*K*B*r) :
    D * ((l^2-b*l) * x^2 + 2*p*l/r*x*y + q/r^2*y^2 + p/r*A) ≤
      D/r^2 * (p*z + (q-p)*y^2 + 2*p*l*r*x*y + (l^2-b*l)*r^2*x^2) + 4*p*K*D*B := by
  calc
    _ ≤ D * ((l^2-b*l) * x^2 + 2*p*l/r*x*y + q/r^2*y^2 +
        p/r*((z-y^2) / r + 4*K*B*r)) := by gcongr
    _ = _ := by field_simp; ring

/-- Intrinsic two-point test at a local maximum. The only inputs here are
a normal radius, curvature bound, scalar weight data, and the contact.
All endpoint data are constructed in the compact theorem below. -/
theorem cost_test (hn : ∀ x : M, IsNormalDomain I M x (ball 0 r))
    {K : ℝ} (hc : CurvatureBound I M K) (hK : 0 ≤ K)
    {x y : M} (hxy : dist x y < r) (hne : x ≠ y) (hs : K*(dist x y)^2 ≤ 1/2)
    {U : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I y} {e : TangentSpace I x}
    {P : ∀ t, TangentSpace I x →ₗ[ℝ] TangentSpace I (segment I r x y t)}
    (hP : Transport (x:=x) (I:=I) (segment I r x y) P)
    (h0 : ∀ Z, P 0 Z = Z) (h1 : ∀ Z, P 1 Z = U Z)
    (hvel : ∀ t ∈ Icc (0:ℝ) 1, P t (dist x y • e) = curveVelocity I (segment I r x y) t)
    (φ : M → ℝ) (Φ ψ : ℝ → ℝ) {L S b p q l D : ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (hS : dist x y < S) (hL : 0 ≤ L)
    (hΦ : ContDiffAt ℝ 2 Φ (φ x)) (hψ : ContDiffAt ℝ 2 ψ (dist x y))
    (hl : l = deriv Φ (φ x)) (hb : deriv (deriv Φ) (φ x) = -b * l)
    (hp : p = dist x y * deriv ψ (dist x y) / ψ (dist x y))
    (hq : q = (dist x y)^2 * deriv (deriv ψ) (dist x y) / ψ (dist x y))
    (hp' : 0 ≤ p) (hψpos : 0 < ψ (dist x y))
    (hD : D = L * Real.exp (Φ (φ x)) * ψ (dist x y))
    (hmax : IsLocalMax (TwoPoint.score φ (fun z ↦ Real.exp (Φ (φ z))) ψ L S) (x,y))
    (X Y : TangentSpace I x) :
    let u := φ ∘ maximalGeodesic I M x X
    let v := φ ∘ maximalGeodesic I M y (U Y)
    let δ := inner ℝ e Y - inner ℝ e X
    let d := dist x y
    deriv v 0 - (1 + l * D) * deriv u 0 = p * D / d * δ ∧
    deriv (deriv v) 0 - (1 + l * D) * deriv (deriv u) 0 ≤
      D / d^2 * (p * ‖Y-X‖^2 + (q-p) * δ^2 +
        2*p*l*d * deriv u 0 * δ + (l^2-b*l) * d^2 * (deriv u 0)^2) +
        4*p*K*D * (‖X‖^2 + ‖Y‖^2) := by
  intro u v δ d
  let a := maximalGeodesic I M x X
  let c := maximalGeodesic I M y (U Y)
  let f := fun t ↦ dist (a t) (c t)
  obtain ⟨hdf,hδ,hdd⟩ := distance_estimate hn hc hK hxy hne hs hP h0 h1 hvel X Y
  have ha : ContMDiffAt 𝓘(ℝ) I ∞ a 0 := geodesic_smooth X
  have hc' : ContMDiffAt 𝓘(ℝ) I ∞ c 0 := geodesic_smooth (U Y)
  have hu : ContDiffAt ℝ 2 u 0 :=
    contMDiffAt_iff_contDiffAt.mp (hφ.contMDiffAt.comp 0 (ha.of_le (by simp)))
  have hv : ContDiffAt ℝ 2 v 0 :=
    contMDiffAt_iff_contDiffAt.mp (hφ.contMDiffAt.comp 0 (hc'.of_le (by simp)))
  have hx : u 0 = φ x := by simp [u]
  have hd : f 0 = dist x y := by simp [f,a,c]
  have hmax' : IsLocalMax (v - u - Moving.cost L Φ ψ u f) 0 := by
    let g : ℝ → M × M := fun t ↦ (a t,c t)
    have hg : ContinuousAt g 0 := ha.continuousAt.prodMk_nhds hc'.continuousAt
    have hg0 : g 0 = (x,y) := by simp [g,a,c]
    rw [← hg0] at hmax
    apply (hmax.comp_continuous hg).congr
    have hs' : f 0 < S := hd.trans_lt hS
    filter_upwards [hdf.continuousAt.eventually (gt_mem_nhds hs')] with t ht
    change v t - u t - L*Real.exp (Φ (u t))*ψ (min (f t) S) =
      v t - u t - L*Real.exp (Φ (u t))*ψ (f t)
    rw [min_eq_left (show f t < S from ht).le]
  have hd0 := dist_pos.mpr hne
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hcost : D = Moving.cost L Φ ψ u f 0 := by rw [Moving.cost, hx,hd,hD]
  rw [← hd] at hψ hp hq hψpos
  rw [← hx] at hΦ hl hb
  obtain ⟨hfst,hsnd⟩ := Moving.cost_max (d:=f) hu hv (hdf.of_le (by simp)) hΦ hψ hl hb hp hq
    (lt_of_lt_of_eq hd0 hd.symm) hψpos hcost hmax'
  change deriv f 0 = δ at hδ
  change deriv (deriv f) 0 ≤ (‖Y-X‖^2-δ^2)/dist x y +
      4*K*(‖X‖^2+‖Y‖^2)*dist x y at hdd
  rw [hd,hδ] at hfst hsnd
  exact ⟨hfst,hsnd.trans (weighted_index_bound hD0 hp' hd0 hdd)⟩


/-- Compact moving-endpoint estimate. K and R are fixed before the
endpoints. Both U and e are fixed before the potential and the weights. -/
theorem uniform_cost [CompactSpace M] :
    ∃ K R : ℝ, 0 < K ∧ 0 < R ∧ CurvatureBound I M K ∧
      ∀ x y : M, 0 < dist x y → dist x y < R →
      ∃ (U : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I y) (e : TangentSpace I x),
      ‖e‖ = 1 ∧
      (∃ (r : ℝ) (P : ∀ t, TangentSpace I x →ₗ[ℝ] TangentSpace I (segment I r x y t)),
        dist x y < r ∧ (∀ p : M, IsNormalDomain I M p (ball 0 r)) ∧
        Transport (x:=x) (I:=I) (segment I r x y) P ∧
        (∀ Z, P 0 Z = Z) ∧ (∀ Z, P 1 Z = U Z) ∧
        ∀ t ∈ Icc (0:ℝ) 1, P t (dist x y • e) = curveVelocity I (segment I r x y) t) ∧
      ∀ (φ : M → ℝ) (Φ ψ : ℝ → ℝ) {L S b p q l D : ℝ}
        (_hφ : ContMDiff I 𝓘(ℝ) 2 φ)
        (_hS : dist x y < S) (_hL : 0 ≤ L)
        (_hΦ : ContDiffAt ℝ 2 Φ (φ x)) (_hψ : ContDiffAt ℝ 2 ψ (dist x y))
        (_hl : l = deriv Φ (φ x)) (_hb : deriv (deriv Φ) (φ x) = -b * l)
        (_hp : p = dist x y * deriv ψ (dist x y) / ψ (dist x y))
        (_hq : q = (dist x y)^2 * deriv (deriv ψ) (dist x y) / ψ (dist x y))
        (_hp' : 0 ≤ p) (_hψpos : 0 < ψ (dist x y))
        (_hD : D = L * Real.exp (Φ (φ x)) * ψ (dist x y))
        (_hmax : IsLocalMax (TwoPoint.score φ (fun z ↦ Real.exp (Φ (φ z))) ψ L S) (x,y))
        (X Y : TangentSpace I x),
        let u := φ ∘ maximalGeodesic I M x X
        let v := φ ∘ maximalGeodesic I M y (U Y)
        let δ := inner ℝ e Y - inner ℝ e X
        let d := dist x y
        deriv v 0 - (1 + l * D) * deriv u 0 = p * D / d * δ ∧
        deriv (deriv v) 0 - (1 + l * D) * deriv (deriv u) 0 ≤
          D / d^2 * (p * ‖Y-X‖^2 + (q-p) * δ^2 +
            2*p*l*d * deriv u 0 * δ + (l^2-b*l) * d^2 * (deriv u 0)^2) +
            4*p*K*D * (‖X‖^2 + ‖Y‖^2) := by
  obtain ⟨K, hK, hc⟩ := curvature_bound (I:=I) (M:=M)
  obtain ⟨r,hr,hn,_⟩ :=
    exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog (I:=I) (M:=M)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, K*t^2 < 1/2 := by
    have ht : ContinuousAt (fun t : ℝ ↦ K*t^2) 0 := by fun_prop
    exact (ht.eventually (gt_mem_nhds (show K*(0:ℝ)^2 < 1/2 by norm_num))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  refine ⟨K,min r δ,hK,lt_min hr hδ,hc,?_⟩
  intro x y hp hxy
  obtain ⟨hs,hl⟩ := lt_min_iff.mp hxy
  have hb : K * (dist x y)^2 < 1/2 := hd ⟨hp,hl⟩
  obtain ⟨U,e,hu,P,hP,h0,h1,hvel⟩ := parallel_data hn hs (dist_pos.mp hp)
  exact ⟨U,e,hu,⟨r,P,hs,hn,hP,h0,h1,hvel⟩,fun φ Φ ψ _ _ _ _ _ _ _ ↦
    cost_test hn hc hK.le hs (dist_pos.mp hp) hb.le hP h0 h1 hvel φ Φ ψ⟩

end MAKH.GeoPath
