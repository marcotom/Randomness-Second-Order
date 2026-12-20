import RandomnessExtraction.FiniteProbability
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Finite probability vectors as measures

The Berry–Esseen and weak-convergence arguments use these identities to
pass between finite sums and Mathlib probability measures.
-/

open MeasureTheory Set
open scoped Classical ENNReal NNReal

namespace RandomnessExtraction

namespace FinProb

variable {A : Type*} [Fintype A]

/-- The probability mass function associated with a finite real-valued law. -/
noncomputable def toPMF (p : FinProb A) : PMF A :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
      (fun a _ ↦ p.nonneg a), p.sum_prob]
    norm_num)

@[simp]
theorem toPMF_apply (p : FinProb A) (a : A) :
    p.toPMF a = ENNReal.ofReal (p a) := rfl

@[simp]
theorem toPMF_apply_toReal (p : FinProb A) (a : A) :
    (p.toPMF a).toReal = p a := by
  simp [toPMF, p.nonneg a]

/-- The probability measure associated with a finite law. -/
noncomputable def toProbabilityMeasure (p : FinProb A)
    [MeasurableSpace A] : ProbabilityMeasure A :=
  ⟨p.toPMF.toMeasure, inferInstance⟩

theorem toProbabilityMeasure_apply_real (p : FinProb A)
    [MeasurableSpace A] [MeasurableSingletonClass A] (s : Set A) :
    ((p.toProbabilityMeasure s : ℝ≥0) : ℝ) = p.event s := by
  rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
  change (p.toPMF.toMeasure s).toReal = _
  rw [PMF.toMeasure_apply_fintype]
  rw [ENNReal.toReal_sum (fun a _ ↦ by
    simp only [Set.indicator]
    split_ifs <;> simp)]
  simp only [Set.indicator, ENNReal.toReal_zero, FinProb.event]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp [p.nonneg a]

theorem integral_toProbabilityMeasure (p : FinProb A)
    [MeasurableSpace A] [MeasurableSingletonClass A] (g : A → ℝ) :
    ∫ a, g a ∂(p.toProbabilityMeasure : Measure A) = p.expect g := by
  change ∫ a, g a ∂p.toPMF.toMeasure = _
  rw [PMF.integral_eq_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [toPMF_apply, ENNReal.toReal_ofReal (p.nonneg a)]
    rfl

end FinProb

end RandomnessExtraction
