import FormalConjectures.Wikipedia.BealConjecture

/-! Beal's conjecture for every exponent triple sharing a factor `n` for which Fermat's Last
Theorem is known; instantiated with Mathlib's `fermatLastTheoremThree` and
`fermatLastTheoremFour`. In these cases the equation has no positive solution at all. -/

namespace BealFamilies

open BealConjecture

/-- If FLT holds for exponent `n` and `n` divides `x`, `y`, `z`, then `A^x + B^y = C^z` has no
solution in positive integers. -/
theorem no_solution_of_flt {n A B C x y z : ℕ} (hn : FermatLastTheoremFor n)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hx : n ∣ x) (hy : n ∣ y) (hz : n ∣ z) :
    A ^ x + B ^ y ≠ C ^ z := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  obtain ⟨k, rfl⟩ := hz
  have h := hn (A ^ i) (B ^ j) (C ^ k) (pow_ne_zero _ hA) (pow_ne_zero _ hB) (pow_ne_zero _ hC)
  simpa only [← pow_mul, mul_comm] using h

/-- Beal's conjecture holds for every exponent triple whose members share a factor `n` with
FLT known for `n`. -/
theorem beal_of_flt {n A B C x y z : ℕ} (hn : FermatLastTheoremFor n)
    (hx : n ∣ x) (hy : n ∣ y) (hz : n ∣ z) :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A ^ x + B ^ y = C ^ z → 1 < Finset.gcd {A, B, C} id := by
  intro hA hB hC _ _ _ h
  exact absurd h (no_solution_of_flt hn hA hB hC hx hy hz)

/-- **Beal for all exponents divisible by 3.** -/
theorem beal_of_three_dvd {A B C x y z : ℕ} (hx : 3 ∣ x) (hy : 3 ∣ y) (hz : 3 ∣ z) :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A ^ x + B ^ y = C ^ z → 1 < Finset.gcd {A, B, C} id :=
  beal_of_flt fermatLastTheoremThree hx hy hz

/-- **Beal for all exponents divisible by 4.** -/
theorem beal_of_four_dvd {A B C x y z : ℕ} (hx : 4 ∣ x) (hy : 4 ∣ y) (hz : 4 ∣ z) :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A ^ x + B ^ y = C ^ z → 1 < Finset.gcd {A, B, C} id :=
  beal_of_flt fermatLastTheoremFour hx hy hz

/-- Combined: Beal holds whenever `3 ∣ gcd(x, y, z)` or `4 ∣ gcd(x, y, z)`. -/
theorem beal_of_gcd {A B C x y z : ℕ} (h : 3 ∣ Nat.gcd x (Nat.gcd y z) ∨ 4 ∣ Nat.gcd x (Nat.gcd y z)) :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A ^ x + B ^ y = C ^ z → 1 < Finset.gcd {A, B, C} id := by
  rcases h with h | h
  · exact beal_of_three_dvd (h.trans (Nat.gcd_dvd_left _ _))
      (h.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))
      (h.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
  · exact beal_of_four_dvd (h.trans (Nat.gcd_dvd_left _ _))
      (h.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))
      (h.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))

end BealFamilies
