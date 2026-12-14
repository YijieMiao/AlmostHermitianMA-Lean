module
public import MAKH.QuotientRounds
public import TauCeti.Geometry.Manifold.MFDeriv.Constancy

@[expose] public section
noncomputable section
open Set Bundle Manifold
open scoped ContDiff Manifold
namespace MAKH.TwoPoint

/-- The coefficient and the complete normalized cost before absorbing
the frame error in (2.9). The last term records both curvature errors. -/
theorem contraction_coefficient {p q t b l D c x y s : ℝ}
    (hl : 0 < l) (hc : 0 < c) (ht : t = l*D/c) (hs : x^2+y^2 = s^2)
    (K r : ℝ) :
    (p+q)*t^2 - 2*p^2*t^2 + p^2*(l^2-b*l)*D^2/c^2 =
      (p+q-p^2)*t^2 - b*l*p^2*D^2/c^2 ∧
    cost K r p q t b l x (-t*x) (t*s) + cost K r p q t b l y (-t*y) (t*s) =
      ((p+q-p^2)*t^2 - b*l*p^2*D^2/c^2)*s^2 +
        4*p*t*s*K*r + 2*p*K^2*r^2 + 2*K*r^2 := by
  have he : cost K r p q t b l x (-t*x) (t*s) + cost K r p q t b l y (-t*y) (t*s) =
      2*p*(t*s+K*r)^2 + ((q-p)-2*p^2+(1-b/l)*p^2)*t^2*(x^2+y^2) + 2*K*r^2 := by
    unfold cost
    ring
  rw [he,hs,ht]
  constructor <;> field_simp <;> ring

/-- On a connected manifold the maximum appearing in the diagonal
test of the second quotient is strictly positive. -/
theorem diagonal_positive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [PreconnectedSpace M] {φ W : M → ℝ}
    (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ φ)
    (hw : ∀ x, 0 < W x) (hn : ∃ x y, φ x ≠ φ y)
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    {A : ℝ}
    (ha : IsGreatest (Set.range (fun x => ‖mvfderiv 𝓘(ℝ,E) φ x‖ / W x)) A) :
    0 < A := by
  by_contra! h
  have hz (x : M) : mfderiv 𝓘(ℝ,E) 𝓘(ℝ) φ x = 0 := by
    have hh : ‖mvfderiv 𝓘(ℝ,E) φ x‖ / W x ≤ 0 := (ha.2 ⟨x,rfl⟩).trans h
    rw [div_le_iff₀ (hw x),zero_mul] at hh
    ext v
    have he := ((mvfderiv 𝓘(ℝ,E) φ x).le_opNorm v).trans
      (mul_nonpos_of_nonpos_of_nonneg hh (norm_nonneg v))
    exact (NormedSpace.fromTangentSpace (φ x)).injective
      (by rw [zero_apply,map_zero];exact norm_le_zero_iff.mp he)
  obtain ⟨x,y,hxy⟩ := hn
  exact hxy ((hφ.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero hz x y)

end MAKH.TwoPoint
