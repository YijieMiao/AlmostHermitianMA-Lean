module

import MAKH

open Set Filter MeasureTheory Topology
variable {M ι : Type*} [MetricSpace M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]

example (f g : C(M, ℝ)) :
    dist (ContinuousMap.toLp 1 μ ℝ f) (ContinuousMap.toLp 1 μ ℝ g) =
      ∫ x, |f x - g x| ∂μ :=
  MAKH.dist_toL1_eq_integral μ f g

example (u : ℕ → C(M, ℝ)) (m : ℕ) (hm : 0 < m) (A : ℝ) (hA : 0 < A)
    (hstab : ∀ i j, ‖u i - u j‖ ^ m ≤ A * ∫ x, |u i x - u j x| ∂μ)
    (hl : CauchySeq (fun n => ContinuousMap.toLp 1 μ ℝ (u n))) :
    CauchySeq u :=
  MAKH.uniform_cauchy_of_L1 μ u hm hA hstab hl

-- MA L437–445. The application uses m = 2n+1 and the volume measure.
example (F : ι → C(M, ℝ)) (m : ℕ) (hm : 0 < m) (A : ℝ) (hA : 0 < A)
    (hstab : ∀ i j, ‖F i - F j‖ ^ m ≤ A * ∫ x, |F i x - F j x| ∂μ)
    (hseq : ∀ u : ℕ → ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      CauchySeq (fun n => ContinuousMap.toLp 1 μ ℝ (F (u (φ n))))) :
    UniformEquicontinuous (fun i x => F i x) ∧
      ∃ ω : ℝ → ℝ, (∀ r, 0 ≤ ω r) ∧ Monotone ω ∧ ω 0 = 0 ∧
        Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ ∀ i x y, |F i x - F i y| ≤ ω (dist x y) :=
  MAKH.common_modulus_of_L1_subseq μ F hm hA hstab hseq

-- L429–437. Here G represents |dφ|, L the real Laplacian, W the drift derivative.
example (u G L : C(M, ℝ)) (W : M → ℝ) (n : ℕ) (K Z : ℝ) (hK : 0 ≤ K)
    (hu : ∀ x, -K ≤ u x ∧ u x ≤ 0)
    (htr : ∀ x, -(n : ℝ) ≤ L x / 2 + W x)
    (hw : ∀ x, W x ≤ Z * G x)
    (hparts : (∫ x, (u x + K) * L x ∂μ) = -(∫ x, G x ^ 2 ∂μ)) :
    (∫ x, u x ^ 2 + G x ^ 2 ∂μ) ≤
      μ.real univ * (K ^ 2 + 4 * ((n : ℝ) * K + (K * Z) ^ 2)) :=
  MAKH.energy_of_trace_and_parts μ u G L W n hK hu htr hw hparts
