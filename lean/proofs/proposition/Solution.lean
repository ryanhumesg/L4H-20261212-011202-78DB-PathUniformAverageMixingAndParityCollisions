/-
This proof package adapts Brett Kuprel’s A60 development at
11991b4ce883e5d8d55a98a7541c22ea18ed63f4.
The following MIT terms cover Kuprel’s original code.
PathMixingPath carries the notice for the Apache-2.0 material.

MIT License

Copyright (c) 2026 Brett Kuprel

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Target
import Bridges
import PathMixingClassification

open MeasureTheory

theorem wishpool_solution : wishpool_target_prop := by
  intro q hq
  change (∃ μ : Measure ℝ, μ Set.univ = 1 ∧
    ∀ j k : Fin (q - 1),
      (∫ t, FrozenPath.mixingEntry t j k ∂μ) = 1 / ((q - 1 : ℕ) : ℝ)) ↔
    FrozenPath.OrderedParity q
  have hμ : A60.BorelLaw (q - 1) ↔
      (∃ μ : Measure ℝ, μ Set.univ = 1 ∧
        ∀ j k : Fin (q - 1),
          (∫ t, FrozenPath.mixingEntry t j k ∂μ) = 1 / ((q - 1 : ℕ) : ℝ)) := by
    simp only [A60.BorelLaw, isProbabilityMeasure_iff, FrozenPath.mixingMatrix_eq q (by omega)]
  have hn : 2 ≤ q - 1 := by omega
  have hUniform : A60.BorelLaw (q-1) ↔ A60.NoCollision (q-1) :=
    ⟨A60.BorelLaw.noCollision, fun hc =>
      (A60.uniform_of_arithmetic A60.arithmetic (hc.admissible hn)).borel⟩
  exact hμ.symm.trans (hUniform.trans (FrozenPath.parity_iff q (by omega)))
