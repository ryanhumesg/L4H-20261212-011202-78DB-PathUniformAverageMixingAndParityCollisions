import PathMixingPath
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Matrix MeasureTheory
open scoped BigOperators

namespace FrozenPath

noncomputable section

def eigenvalue (q r : ℕ) : ℝ := 2 * Real.cos ((r : ℝ) * Real.pi / (q : ℝ))

def sine {q : ℕ} (r : ℕ) (j : Fin (q - 1)) : ℝ :=
  Real.sin ((r : ℝ) * ((j.val : ℝ) + 1) * Real.pi / (q : ℝ))

def mixingEntry {q : ℕ} (t : ℝ) (j k : Fin (q - 1)) : ℝ :=
  Complex.normSq (Finset.sum (Finset.range (q - 1)) (fun m =>
    let r := m + 1
    let projectorEntry : ℝ := (2 / (q : ℝ)) * sine r j * sine r k
    Complex.exp (Complex.I * (t : ℂ) * (eigenvalue q r : ℂ)) * (projectorEntry : ℂ)))

def OrderedParity (q : ℕ) : Prop :=
  ∀ r s u v : ℕ, 1 ≤ r → r < s → s < q → 1 ≤ u → u < v → v < q →
    eigenvalue q r - eigenvalue q s = eigenvalue q u - eigenvalue q v →
    (s - r) % 2 = (v - u) % 2

def FinParity (q : ℕ) : Prop :=
  ∀ r s u v : Fin (q - 1), r < s → u < v →
    A60.eigenvalue r - A60.eigenvalue s = A60.eigenvalue u - A60.eigenvalue v →
    (s.val - r.val) % 2 = (v.val - u.val) % 2

private theorem cast_denominator (q : ℕ) (hq : 1 ≤ q) :
    (((q - 1 : ℕ) : ℝ) + 1) = (q : ℝ) := by
  rw [Nat.cast_sub hq, Nat.cast_one, sub_add_cancel]

private theorem eigenvalue_fin (q : ℕ) (hq : 1 ≤ q) (i : Fin (q - 1)) :
    A60.eigenvalue i = eigenvalue q (i.val + 1) := by
  simp only [A60.eigenvalue, eigenvalue, cast_denominator q hq, Nat.cast_add, Nat.cast_one]

theorem mixingMatrix_eq (q : ℕ) (hq : 1 ≤ q) (t : ℝ) (j k : Fin (q - 1)) :
    A60.mixingMatrix (q - 1) t j k = mixingEntry t j k := by
  rw [A60.mixingMatrix, A60.walk_entry, mixingEntry, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eigenvalue_fin q hq, A60.projector, A60.sine, A60.pathLabel, sine,
    cast_denominator q hq, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast,
    Int.cast_one]
  rw [mul_comm (t : ℂ) Complex.I, ← mul_assoc]

theorem parity_iff (q : ℕ) (hq : 1 ≤ q) : FinParity q ↔ OrderedParity q := by
  constructor
  · intro h r s u v hr hrs hs hu huv hv he
    let label (x : ℕ) (hx : x < q) : Fin (q - 1) := ⟨x - 1, by omega⟩
    have elabel (x : ℕ) (hx : x < q) (hpos : 1 ≤ x) :
        A60.eigenvalue (label x hx) = eigenvalue q x := by
      rw [eigenvalue_fin q hq]
      congr 1
      change x - 1 + 1 = x
      omega
    have hg := h (label r (by omega)) (label s hs) (label u (by omega)) (label v hv)
      (by change r - 1 < s - 1; omega) (by change u - 1 < v - 1; omega) (by
        rw [elabel r (by omega) hr, elabel s hs (by omega),
          elabel u (by omega) hu, elabel v hv (by omega)]
        exact he)
    change ((s - 1) - (r - 1)) % 2 = ((v - 1) - (u - 1)) % 2 at hg
    omega
  · intro h r s u v hrs huv he
    simp only [eigenvalue_fin q hq] at he
    have hg := h (r.val + 1) (s.val + 1) (u.val + 1) (v.val + 1)
      (by omega) (by simpa only [Fin.lt_def, Nat.add_lt_add_iff_right] using hrs)
      (by have := s.isLt; omega) (by omega)
      (by simpa only [Fin.lt_def, Nat.add_lt_add_iff_right] using huv)
      (by have := v.isLt; omega) he
    omega

end

end FrozenPath
