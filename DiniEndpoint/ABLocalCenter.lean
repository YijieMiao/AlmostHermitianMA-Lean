module

public import DiniEndpoint.ABLocalChart

/-! Second jets of the normalized cutoff potentials and the expanding complex line. -/

@[expose] public section

noncomputable section
open Bundle Module Filter Topology Set Metric
open scoped Manifold ContDiff

namespace MAKH.ABSharp
open MAKH.AH MAKH.Intrinsic MAKH.Chart

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 140000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem line_jet {f : E → ℝ} {x X : E} {a b : ℝ}
    (h : ContDiffAt ℝ 2 f x)
    (he : (fun t : ℝ => f (x + t • X)) =ᶠ[𝓝 0] fun t => a * t^2 + b) :
    fderiv ℝ f x X = 0 ∧ fderiv ℝ (fderiv ℝ f) x X X = 2*a := by
  have hline : HasDerivAt (fun t : ℝ => x + t • X) X 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const X).const_add x
  have hd := (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline (by simp)
  have ha : deriv (fun t : ℝ => a * t^2 + b) = fun t : ℝ => (2*a)*t := by
    funext t
    have hh := (((hasDerivAt_id' t).pow 2).const_mul a).add_const b
    convert hh.deriv using 1
    norm_num
    ring
  constructor
  · rw [← hd.deriv]
    change deriv (fun t : ℝ => f (x + t • X)) 0 = 0
    rw [he.deriv_eq,ha]
    exact mul_zero _
  · rw [← deriv_deriv_line h X,he.deriv.deriv_eq,ha]
    simp

variable [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {o : M} {R : ℝ} {Q : ℕ → E → ℝ} {u F : M → ℝ} {b : ℝ}
local notation "I₀" => 𝓘(ℝ,E)

/-- The normalization constant disappears from both jets. In the convention
of the real two-form, a J-invariant quadratic contributes twice its value. -/
theorem center_value (hJ : IsComplexField J) (ωg : TwoField E M)
    (hR : 0 < R) (hf : Fits E o R) (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u)
    (hq : ∀ i, ContDiff ℝ ∞ (Q i))
    (hh : ∀ i (t : ℝ) X, Q i (t • X) = Q i X * t^2)
    (hj : ∀ i X, Q i (inFrame J o (chartAt E o o) X) = Q i X)
    (k : ℕ) (X : E) :
    let j := inFrame J o (chartAt E o o)
    potentialForm (normalized u o R Q k) (inFrame J) (atCenter ωg) o X (j X) =
      potentialForm u (inFrame J) (atCenter ωg) o X (j X) + 2 * (Q k X - Q 0 X) := by
  let z := chartAt E o o
  let j := inFrame J o z
  let v := normalized u o R Q k
  let f := fun y => localPotential E v o y - localPotential E u o y
  have h {w : M → ℝ} (hw' : ContMDiff I₀ 𝓘(ℝ) ∞ w) :
      ContDiffAt ℝ 2 (localPotential E w o) z :=
    (chartAt E o).open_target.contDiffOn_iff.mp
      (potential_smoothOn (hw'.of_le (by simp)) o (Subset.refl _)) (mem_chart_target E o)
  have hv := h (normalized_smooth hR hf hu hq k)
  have hc : ContDiffAt ℝ 2 f z := hv.sub (h hu)
  have he (Y : E) : fderiv ℝ f z Y = 0 ∧
      fderiv ℝ (fderiv ℝ f) z Y Y = 2 * (Q k Y - Q 0 Y) := by
    apply line_jet (b:= -sSup (range (raw u o R Q k))) hc
    have ht : Tendsto (fun t : ℝ => z + t • Y) (𝓝 0) (𝓝 z) := by
      have hcon : Continuous (fun t : ℝ => z + t • Y) := by fun_prop
      simpa only [zero_smul,add_zero] using hcon.tendsto 0
    filter_upwards [ht.eventually (closedBall_mem_nhds z (radius_pos hR k))] with t ht'
    have hh' := raw_coord hR hf u Q k ht'
    change localPotential E (raw u o R Q k) o (z + t • Y) =
      localPotential E u o (z + t • Y) + (Q k (z + t • Y - z) - Q 0 (z + t • Y - z)) at hh'
    change localPotential E (raw u o R Q k) o (z+t • Y) - sSup (range (raw u o R Q k)) -
      localPotential E u o (z+t • Y) = (Q k Y - Q 0 Y) * t^2 + _
    rw [hh',add_sub_cancel_left,hh,hh]
    ring
  have hsq : ∀ Y, j (j Y) = -Y := frame_square hJ o (mem_extChartAt_target o)
  have hp := ddc_diag (Γ:=0) (fun _ _ => rfl) hsq hc (frame_differentiable hJ o) X
  have hp' := complexHessian_diag (J:=inFrame J o) (x:=z) (u:=f) hsq X
  have he' : complexHessian (inFrame J o) f z X (j X) = 2 * (Q k X - Q 0 X) := by
    rw [← hp'] at hp
    unfold realHessian at hp
    rw [(he X).2,(he (j X)).2,(he _).1,(he _).1,(he _).1] at hp
    have h1 : Q k (j X) = Q k X := hj _ _
    have h2 : Q 0 (j X) = Q 0 X := hj _ _
    rw [h1,h2] at hp
    linarith only [hp]
  have hd := complexHessian_sub hv (h hu) (frame_differentiable hJ o) X (j X)
  change potentialForm v (inFrame J) (atCenter ωg) o X (j X) =
      potentialForm u (inFrame J) (atCenter ωg) o X (j X) + _
  rw [potentialForm_apply,potentialForm_apply,← he',hd]
  ring

section Model

variable {j : E →L[ℝ] E} {A : E →L[ℝ] E →L[ℝ] ℝ}

/-- A complex direction in the coordinate space. The metric of the
positive two-form need not be the auxiliary chart norm. -/
structure Plane (j : E →L[ℝ] E) (A : E →L[ℝ] E →L[ℝ] ℝ) where
  w : E
  γ : ℝ
  P : E →L[ℝ] ℝ
  unit : ‖w‖ = 1
  pos : 0 < γ
  length : A w (j w) = 2 * γ
  project : ∀ X, A w (j X) = 2 * γ * P X

theorem plane_exists (hd : 0 < finrank ℝ E) (j : E →L[ℝ] E)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (ha : ∀ X, X ≠ 0 → 0 < A X (j X)) :
    Nonempty (Plane j A) := by
  let _ : Nontrivial E := finrank_pos_iff.mp hd
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  let w := ‖x‖⁻¹ • x
  have hx' := norm_pos_iff.mpr hx
  have hw : ‖w‖ = 1 := by
    rw [show w = _ from rfl,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hx',inv_mul_cancel₀ hx'.ne']
  have hp := ha w (by intro he; simp [he] at hw)
  let P := (A w (j w))⁻¹ • ((A w).comp j)
  refine ⟨w,A w (j w) / 2,P,hw,half_pos hp,by ring,?_⟩
  intro X
  simp only [P,_root_.smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul]
  field_simp

variable (d : Plane j A)

def Plane.proj (d : Plane j A) (X : E) := (d.P X)^2 + (d.P (j X))^2

def Plane.model (d : Plane j A) (L T : ℕ → ℝ) (i : ℕ) (X : E) :=
  d.γ * L i * d.proj X + T i * (A X (j X)/2 - d.γ * d.proj X)

omit [FiniteDimensional ℝ E] in
theorem Plane.on_axis (hs : ∀ X Y, A X Y = -A Y X) (hj : ∀ X, j (j X) = -X) :
    d.P d.w = 1 ∧ d.P (j d.w) = 0 := by
  have hp := d.pos
  have h1 := d.project d.w
  rw [d.length] at h1
  have h2 := d.project (j d.w)
  rw [hj,map_neg] at h2
  constructor
  · apply mul_left_cancel₀ (show 2*d.γ ≠ 0 by positivity)
    linarith only [h1]
  · apply mul_left_cancel₀ (show 2*d.γ ≠ 0 by positivity)
    linarith only [h2,hs d.w d.w]

omit [FiniteDimensional ℝ E] in
theorem Plane.projection_le (hs : ∀ X Y, A X Y = -A Y X) (hj : ∀ X, j (j X) = -X)
    (ht : ∀ X Y, A (j X) (j Y) = A X Y) (ha : ∀ X, X ≠ 0 → 0 < A X (j X)) (X : E) :
    0 ≤ A X (j X) / 2 - d.γ * d.proj X := by
  let Y := X - d.P X • d.w + d.P (j X) • j d.w
  have hy : 0 ≤ A Y (j Y) := by
    by_cases h : Y = 0
    · simp [h]
    · exact (ha Y h).le
  have h1 : A d.w X = -(2*d.γ*d.P (j X)) := by
    have h := d.project (j X)
    rw [hj,map_neg] at h
    linarith only [h]
  have h2 : A d.w d.w = 0 := by linarith only [hs d.w d.w]
  have h3 : A X (j d.w) = A d.w (j X) := by
    have h := ht X (j d.w)
    rw [hj,map_neg] at h
    linarith only [h,hs d.w (j X)]
  simp only [Y,map_add,map_sub,map_smul,_root_.add_apply,
    _root_.sub_apply,_root_.smul_apply,smul_eq_mul,hj,
    map_neg,ht,h3,hs X d.w,hs (j d.w) d.w,h2,d.length,d.project,h1] at hy
  unfold Plane.proj
  linarith only [hy]

omit [FiniteDimensional ℝ E] in
theorem Plane.smooth (L T : ℕ → ℝ) (i : ℕ) : ContDiff ℝ ∞ (d.model L T i) := by
  unfold Plane.model Plane.proj
  fun_prop

omit [FiniteDimensional ℝ E] in
theorem Plane.homogeneous (L T : ℕ → ℝ) (i : ℕ) (s : ℝ) (X : E) :
    d.model L T i (s • X) = d.model L T i X * s^2 := by
  simp only [Plane.model,Plane.proj,map_smul,_root_.smul_apply,smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
theorem Plane.invariant (hj : ∀ X, j (j X) = -X)
    (ht : ∀ X Y, A (j X) (j Y) = A X Y) (L T : ℕ → ℝ) (i : ℕ) (X : E) :
    d.model L T i (j X) = d.model L T i X := by
  have h : d.proj (j X) = d.proj X := by
    simp only [Plane.proj,hj,map_neg,neg_sq,add_comm]
  rw [Plane.model,Plane.model,h,ht]

omit [FiniteDimensional ℝ E] in
theorem Plane.axis_value (hs : ∀ X Y, A X Y = -A Y X) (hj : ∀ X, j (j X) = -X)
    (L T : ℕ → ℝ) (i : ℕ) (s : ℝ) : d.model L T i (s • d.w) = d.γ * L i * s^2 := by
  obtain ⟨h1,h2⟩ := d.on_axis hs hj
  rw [d.homogeneous,Plane.model,d.length,Plane.proj,h1,h2]
  ring

end Model

def shrink (n : ℕ) (Ω : ℝ → ℝ) (R ε : ℝ) (i : ℕ) :=
  mass Ω R ε i ^ (-1 / (n:ℝ))

abbrev chartPlane (J : EndField E M) (ωg : TwoField E M) (u : M → ℝ) (o : M) :=
  Plane (inFrame J o (chartAt E o o)) (potentialForm u (inFrame J) (atCenter ωg) o)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem chartPlane_exists (hd : finrank ℝ E = 2*n) (hn : 2 ≤ n)
    (hu : solution n hw hχ u F b) (o : M) :
    Nonempty (chartPlane J ωg u o) :=
  plane_exists (by omega : 0 < finrank ℝ E) _ _ (hu.2.2.1 o)

variable {Ω : ℝ → ℝ} {ε : ℝ}

theorem mass_interval (hd : ∀ i, ε * Ω (radius R i) ∈ Icc 0 1) (i : ℕ) :
    mass Ω R ε i ∈ Icc 1 (1+(i:ℝ)) := by
  unfold mass
  rw [Finset.mul_sum]
  exact ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hd j).1),
    add_le_add le_rfl (by simpa using Finset.sum_le_sum (s:=Finset.range i) (fun j _ => (hd j).2))⟩

theorem center_identity (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hR : 0 < R) (hf : Fits E o R) (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u)
    (d : Plane (inFrame J o (chartAt E o o)) (potentialForm u (inFrame J) (atCenter ωg) o))
    (n : ℕ) (Ω : ℝ → ℝ) (ε : ℝ)
    (k : ℕ) (X : E) :
    let j := inFrame J o (chartAt E o o)
    let B := d.model (stretch n Ω R ε) (shrink n Ω R ε)
    potentialForm (normalized u o R B k) (inFrame J) (atCenter ωg) o X (j X) = 2 * B k X := by
  let j := inFrame J o (chartAt E o o)
  let A := potentialForm u (inFrame J) (atCenter ωg) o
  let B := d.model (stretch n Ω R ε) (shrink n Ω R ε)
  have hj : ∀ X, j (j X) = -X := frame_square hJ o (mem_extChartAt_target o)
  have ht := potentialForm_type u _ _ o (frame_square hJ o (mem_extChartAt_target o))
    (center_type hw o)
  have h0 : B 0 X = A X (j X)/2 := by
    simp [B,Plane.model,stretch,shrink,mass,A,j]
  have he := center_value hJ ωg hR hf hu (d.smooth (stretch n Ω R ε) (shrink n Ω R ε))
    (d.homogeneous _ _) (d.invariant hj ht _ _) k X
  change potentialForm (normalized u o R B k) (inFrame J) (atCenter ωg) o X (j X) =
    A X (j X) + 2 * (B k X - B 0 X) at he
  rw [h0] at he
  change potentialForm (normalized u o R B k) (inFrame J) (atCenter ωg) o X (j X) = _
  rw [he]
  change _ = 2 * B k X
  ring

theorem model_center (hJ : IsComplexField J) (hR : 0 < R) (hf : Fits E o R)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hs : solution n hw hχ u F b)
    (d : Plane (inFrame J o (chartAt E o o)) (potentialForm u (inFrame J) (atCenter ωg) o))
    (hd : ∀ i, ε * Ω (radius R i) ∈ Icc 0 1) :
    CenterLowerBound (normalized u o R (d.model (stretch n Ω R ε) (shrink n Ω R ε)))
      J ωg o d.P (fun i => d.γ * stretch n Ω R ε i) := by
  intro i X
  have hj : ∀ X, inFrame J o (chartAt E o o) (inFrame J o (chartAt E o o) X) = -X :=
    frame_square hJ o (mem_extChartAt_target o)
  have ht := potentialForm_type u _ _ o hj (center_type hw o)
  have he := d.projection_le (potentialForm_skew u _ _ o (center_skew hw o))
    hj ht (hs.2.2.1 o) X
  have hm := zero_lt_one.trans_le (mass_interval hd i).1
  have hp : 0 ≤ d.γ * stretch n Ω R ε i * d.proj X :=
    mul_nonneg (mul_nonneg d.pos.le (Real.rpow_nonneg hm.le _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hs' : 0 ≤ shrink n Ω R ε i := Real.rpow_nonneg hm.le _
  rw [center_identity hJ hw hR hf hu d n Ω ε i X]
  change d.γ * stretch n Ω R ε i * d.proj X ≤ 2 * d.model _ _ i X
  rw [Plane.model]
  linarith only [hp,mul_nonneg hs' he]

end MAKH.ABSharp
