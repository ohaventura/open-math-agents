import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1
import Mathlib.Data.ZMod.Basic

-- Credit: @ohaventura

/-!
# Sophie Germain reduction of BealConjecture.beal_conjecture.R3.H3.R1.H1.R1.H2

The parent step `H2` is the diagonal prime-exponent case `r = k` (`k ≥ 5`, `k ≠ 7`, `¬ k ∣ a + b`),
which is equivalent to Fermat's Last Theorem for odd primes `k ≥ 5`, `k ≠ 7` with `k ∤ c`.

We split it along the classical Case I / Case II dichotomy and Sophie Germain's auxiliary-prime criterion (1823):

* `H1` — Case I (`¬ k ∣ a * b`) whenever there exists a Sophie Germain–Legendre auxiliary prime `q`:
  no two nonzero `k`-th powers in `ZMod q` differ by `1`, and `k` is not a `k`-th power in `ZMod q`.
  This covers every Sophie Germain prime (`q = 2*k + 1`, e.g. `k = 5, 11, 23, 29, 41, 53, 83, 89, ...`)
  and every prime `k < 100` (Legendre 1823), and is proved completely in Lean 4 in the companion proof of `H1`.
* `H2` — Remaining Case I (`¬ k ∣ a * b` with no Sophie Germain auxiliary prime `q`).
* `H3` — Case II (`k ∣ a * b`, while `¬ k ∣ a + b`).
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1

/-- Case I with a Sophie Germain–Legendre auxiliary prime `q`. -/
def H1 : Prop :=
  ∀ a b k r s t : ℕ, 0 < a → 0 < b → a.Coprime b → k.Prime → Odd k → k ≠ 7 → k ≠ 3 →
    (r = 4 ∨ (r.Prime ∧ Odd r)) → ¬ k ∣ a + b → a + b = s ^ r → r = k → 2 ≤ t →
    ¬ k ∣ a * b →
    (∃ q : ℕ, q.Prime ∧
      (∀ x y : ZMod q, x ^ k ≠ 0 → y ^ k ≠ 0 → x ^ k + 1 ≠ y ^ k) ∧
      (∀ x : ZMod q, x ^ k ≠ (k : ZMod q))) →
    (a ^ k + b ^ k) / (a + b) ≠ t ^ r

/-- Remaining Case I without a Sophie Germain–Legendre auxiliary prime `q`. -/
def H2 : Prop :=
  ∀ a b k r s t : ℕ, 0 < a → 0 < b → a.Coprime b → k.Prime → Odd k → k ≠ 7 → k ≠ 3 →
    (r = 4 ∨ (r.Prime ∧ Odd r)) → ¬ k ∣ a + b → a + b = s ^ r → r = k → 2 ≤ t →
    ¬ k ∣ a * b →
    (¬ ∃ q : ℕ, q.Prime ∧
      (∀ x y : ZMod q, x ^ k ≠ 0 → y ^ k ≠ 0 → x ^ k + 1 ≠ y ^ k) ∧
      (∀ x : ZMod q, x ^ k ≠ (k : ZMod q))) →
    (a ^ k + b ^ k) / (a + b) ≠ t ^ r

/-- Case II: the prime exponent `k` divides `a * b` (while `¬ k ∣ a + b`). -/
def H3 : Prop :=
  ∀ a b k r s t : ℕ, 0 < a → 0 < b → a.Coprime b → k.Prime → Odd k → k ≠ 7 → k ≠ 3 →
    (r = 4 ∨ (r.Prime ∧ Odd r)) → ¬ k ∣ a + b → a + b = s ^ r → r = k → 2 ≤ t →
    k ∣ a * b →
    (a ^ k + b ^ k) / (a + b) ≠ t ^ r

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 a b k r s t ha hb hab hk hko hk7 hk3 hop hkn hs hrk ht2
  by_cases hkab : k ∣ a * b
  · exact h3 a b k r s t ha hb hab hk hko hk7 hk3 hop hkn hs hrk ht2 hkab
  · by_cases hsg : ∃ q : ℕ, q.Prime ∧
        (∀ x y : ZMod q, x ^ k ≠ 0 → y ^ k ≠ 0 → x ^ k + 1 ≠ y ^ k) ∧
        (∀ x : ZMod q, x ^ k ≠ (k : ZMod q))
    · exact h1 a b k r s t ha hb hab hk hko hk7 hk3 hop hkn hs hrk ht2 hkab hsg
    · exact h2 a b k r s t ha hb hab hk hko hk7 hk3 hop hkn hs hrk ht2 hkab hsg

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1
