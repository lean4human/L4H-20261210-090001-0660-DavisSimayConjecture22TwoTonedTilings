import Mathlib

/-- A red unit tile is represented by none. A white tile of length k + 1 is some k. -/
def davisSimayTilings (s r n : ℕ) :=
  {tiles : List (Option ℕ) //
    (tiles.map (fun
      | none => 1
      | some k => k + 1)).sum = n + r + s ∧
    tiles.count none = r ∧
    s ≤ tiles.length ∧
    (tiles.drop (tiles.length - s)).all Option.isSome = true}

/-- Davis–Simay Conjecture 2.2 with its printed range of parameters. -/
def wishpool_target_prop : Prop :=
  ∀ s r n : ℕ, 1 ≤ s → 1 ≤ r → 1 ≤ n →
    let m : ℤ := (r : ℤ) + 1 - (s : ℤ)
    (Nat.card (davisSimayTilings s r n) : ℚ) =
      (2 : ℚ) ^ ((n : ℤ) - m) *
        (Finset.Icc (0 : ℤ) m).sum (fun j =>
          (m.toNat.choose j.toNat : ℚ) *
            (((n : ℤ) + (r : ℤ) - j).toNat.choose n : ℚ))
