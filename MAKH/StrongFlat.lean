module

public import MAKH.StrongChart
public import MAKH.TorusNorms
public import MAKH.WedgeFlat

@[expose] public section

noncomputable section

namespace MAKH.Flat

open Set
open scoped Manifold ContDiff

variable {n : ℕ} {u : Torus n → ℝ}

/-- Smoothness of order two passes to the universal covering. -/
theorem c2_cover (hu : ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) 2 u) :
    ContDiff ℝ 2 (u ∘ project) := by
  have hv (p : Torus n) : ContDiffAt ℝ 2 (inChart u p) 0 := by
    have h := hu p
    rw [contMDiffAt_iff_source] at h
    have he : range 𝓘(ℝ, Cover n) = univ := by simp
    rw [he, contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt] at h
    change ContDiffAt ℝ 2 (inChart u p) (sectionVec (p-p)) at h
    rwa [sub_self, section_zero] at h
  rw [contDiff_iff_contDiffAt]
  intro x
  have he : u ∘ project = inChart u (project x) ∘ (fun v => v-x) := by
    funext v
    simp [inChart_project]
  rw [he]
  exact ContDiffAt.comp _ (by simpa using hv (project x)) (contDiffAt_id.sub contDiffAt_const)

/-- The actual real Laplacian in the parallel coordinates is half the
Euclidean diagonal sum. Each complex index contributes two real axes. -/
theorem trace_laplacian (hu : ContDiff ℝ 2 (u ∘ project)) (x : Cover n) :
    2 * (trace (omega u (project x)) - n) =
      (∑ k : Fin n × Bool, Hess (u ∘ project) x (axis k) (axis k)) / 2 := by
  have hv : ContDiff ℝ 2 (inChart u (project x)) := by
    rw [inChart_project]
    exact hu.comp (contDiff_const.add contDiff_id)
  have htrans (v : Cover n) : Hess (inChart u (project x)) 0 v v = Hess (u ∘ project) x v v := by
    rw [inChart_project]
    simpa only [ContinuousLinearMap.id_apply, add_zero] using
      affine_Hess hu (ContinuousLinearMap.id ℝ (Cover n)) x 0 v v
  have hi (i : Fin n) : omega u (project x) (eX i) (eY i) / 2 =
      1 + (Hess (u ∘ project) x (eY i) (eY i) + Hess (u ∘ project) x (eX i) (eX i)) / 4 := by
    have hej : complexJ n (eX i) = eY i := by
      funext j
      by_cases h : j = i <;> simp [complexJ_apply, eX, eY, axisX, axisY, h]
    have h := Chart.real_projection (Γ := 0) (J := fun _ ↦ complexJ n)
      (fun _ _ ↦ rfl) complexJ_sq (hv.contDiffAt (x := 0)) (differentiableAt_const _)
      background (eX i)
    simp only [hej] at h
    simp [Chart.realHessian, Chart.drift, Chart.covJ, background, pair_xy] at h
    rw [omega, background, pair_xy, ite_eq_left rfl, ← htrans, ← htrans]
    unfold Hess
    linarith only [h]
  rw [trace, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, axis, ite_true, Bool.false_eq_true, ite_false, hi]
  rw [Finset.sum_add_distrib, ← Finset.sum_div]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

private abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n × Bool)

/-- The universal cover has the product norm in the atlas. We use the
unscaled Euclidean coordinates only to apply the real maximum principle. -/
private def pack (n : ℕ) : Coordinates n →L[ℝ] Cover n :=
  ContinuousLinearMap.pi fun i =>
    (PiLp.proj 2 (fun _ : Fin n × Bool ↦ ℝ) (i,false)).prod
      (PiLp.proj 2 (fun _ : Fin n × Bool ↦ ℝ) (i,true))

private theorem pack_surjective (n : ℕ) :
    Function.Surjective (fun x ↦ project (pack n x)) := by
  intro p
  let v : Coordinates n := WithLp.toLp 2 (fun k : Fin n × Bool ↦
    if k.2 then (sectionVec p k.1).2 else (sectionVec p k.1).1)
  have he : pack n v = sectionVec p := by
    funext i
    rfl
  exact ⟨v, by change project (pack n v) = p; rw [he, project_section]⟩

private theorem pack_axis (k : Fin n × Bool) :
    pack n (EuclideanSpace.basisFun (Fin n × Bool) ℝ k) = axis k := by
  funext i
  rw [EuclideanSpace.basisFun_apply]
  change ((EuclideanSpace.single k (1 : ℝ)) (i,false), (EuclideanSpace.single k (1 : ℝ)) (i,true)) = _
  rcases k with ⟨j,b⟩
  cases b <;> by_cases h : i = j <;>
    simp [EuclideanSpace.single, PiLp.single_apply, axis, eX, eY, axisX, axisY, h]

private theorem pack_hessian (hu : ContDiff ℝ 2 (u ∘ project)) (x : Coordinates n)
    (k : Fin n × Bool) :
    let e := EuclideanSpace.basisFun (Fin n × Bool) ℝ
    Hess (-((u ∘ project) ∘ pack n)) x (e k) (e k) =
      -Hess (u ∘ project) (pack n x) (axis k) (axis k) := by
  intro e
  have he : fderiv ℝ (-((u ∘ project) ∘ pack n)) =
      -fderiv ℝ ((u ∘ project) ∘ pack n) := funext fun _ ↦ fderiv_neg
  have ha := affine_Hess hu (pack n) 0 x (e k) (e k)
  simp only [zero_add, e, pack_axis] at ha
  unfold Hess
  rw [he, fderiv_neg, neg_apply, neg_apply]
  exact congrArg Neg.neg ha

/-- Endpoint in Corollary 5.2. The trace bound alone forces constancy.
This holds for any complex dimension and already for C² potentials. -/
theorem trace_endpoint (hu : ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) 2 u)
    (ht : ∀ p, trace (omega u p) ≤ n) : ∀ p q, u p = u q := by
  have hl := c2_cover hu
  let f := -((u ∘ project) ∘ pack n)
  have hf : ContDiff ℝ 2 f := (hl.comp (pack n).contDiff).neg
  have hop (z : Coordinates n) (_ : z ∈ (univ : Set (Coordinates n))) :
      Strong.SubsolutionAt f 1 (Fintype.card (Fin n × Bool)) 0 z := by
    apply Strong.SubsolutionAt.of_laplacian (EuclideanSpace.basisFun (Fin n × Bool) ℝ)
    change 0 ≤ ∑ k, Hess f z (EuclideanSpace.basisFun _ ℝ k)
      (EuclideanSpace.basisFun _ ℝ k)
    unfold f
    simp only [pack_hessian hl, Finset.sum_neg_distrib]
    linarith only [trace_laplacian hl (pack n z), ht (project (pack n z))]
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hu.continuous.continuousOn
  obtain ⟨x, hx⟩ := pack_surjective n p
  change project (pack n x) = p at hx
  have hmax (y : Coordinates n) (_ : y ∈ (univ : Set (Coordinates n))) : f y ≤ f x := by
    change -u (project (pack n y)) ≤ -u (project (pack n x))
    rw [hx]
    exact neg_le_neg (hp (mem_univ _))
  have he := Strong.strong_maximum isOpen_univ isPreconnected_univ hf.contDiffOn
    one_pos hop (mem_univ x) hmax
  intro q r
  obtain ⟨a,rfl⟩ := pack_surjective n q
  obtain ⟨b,rfl⟩ := pack_surjective n r
  exact neg_injective ((he a (mem_univ a)).trans (he b (mem_univ b)).symm)

end MAKH.Flat
