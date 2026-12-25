module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Ben Green's Open Problem 44 (`less_than_sqrt` Variant) — Challenge

Formal statement of `Green44.green_44.variants.less_than_sqrt` from
`FormalConjectures/GreensOpenProblems/44.lean`.
-/

@[expose] public section

namespace Green44

/-- The answer is affirmative if the primes are all less than `N^{1/2}`, by the large sieve. -/
theorem green_44.variants.less_than_sqrt :
    ∀ (N : ℕ) (p : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (p i))),
      let remaining := (Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i)
      (∀ i, (p i).Prime) →
      StrictMono p →
      (p 999) ^ 2 < N →
      (∀ i, (A i).card = (p i) / 2) →
      10 * remaining.card ≤ N := by
  sorry

end Green44
