-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target

/-
The five rows are the falsifier in the fixed Trureturing dossier,
Problems/davis-simay-2020-conjecture-2-2.md, lines 85–108
(revision 1161e97e2525bf5f234321685d4420c8c52f30a4).
-/

namespace DavisSimayCounterexample

private def tileLength : Option ℕ → ℕ
  | none => 1
  | some k => k + 1

/-- Enumerate boards of length `n` with at most `fuel` tiles. -/
private def boards : ℕ → ℕ → List (List (Option ℕ))
  | 0, n => if n = 0 then [[]] else []
  | fuel + 1, n =>
      if n = 0 then [[]]
      else (none :: (List.range n).map some).flatMap (fun tile =>
        (boards fuel (n - tileLength tile)).map (List.cons tile))

private theorem mem_boards (tiles : List (Option ℕ)) (fuel n : ℕ)
    (hbound : n ≤ fuel) (hsum : (tiles.map tileLength).sum = n) :
    tiles ∈ boards fuel n := by
  induction tiles generalizing fuel n with
  | nil =>
      have hn : n = 0 := hsum.symm
      subst n
      cases fuel <;> simp [boards]
  | cons tile rest ih =>
      simp only [List.map_cons, List.sum_cons] at hsum
      have hpositive : 0 < tileLength tile := by
        cases tile <;> simp [tileLength]
      have hn : n ≠ 0 := by omega
      cases fuel with
      | zero => omega
      | succ fuel =>
          have htile : tile ∈ none :: (List.range n).map some := by
            cases tile with
            | none => simp
            | some k =>
                change k + 1 + (rest.map tileLength).sum = n at hsum
                have hk : k < n := by omega
                exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
          have hrest : rest ∈ boards fuel (n - tileLength tile) :=
            ih fuel (n - tileLength tile) (by omega) (by omega)
          rw [boards, if_neg hn]
          exact List.mem_flatMap.mpr ⟨tile, htile, List.mem_map.mpr ⟨rest, hrest, rfl⟩⟩

private def qualifies (tiles : List (Option ℕ)) : Prop :=
  (tiles.map tileLength).sum = 1 + 1 + 3 ∧
    tiles.count none = 1 ∧ 3 ≤ tiles.length ∧
    (tiles.drop (tiles.length - 3)).all Option.isSome = true

private instance (tiles : List (Option ℕ)) : Decidable (qualifies tiles) := by
  unfold qualifies
  infer_instance

private def boardOf (i : Fin 5) : List (Option ℕ) :=
  match i.val with
  | 0 => [none, some 0, some 0, some 0, some 0]
  | 1 => [none, some 0, some 0, some 1]
  | 2 => [none, some 0, some 1, some 0]
  | 3 => [none, some 1, some 0, some 0]
  | _ => [some 0, none, some 0, some 0, some 0]

private def fiveBoards : List (List (Option ℕ)) :=
  [boardOf 0, boardOf 1, boardOf 2, boardOf 3, boardOf 4]

set_option maxRecDepth 4096 in
private theorem boardCertificate :
    (boards 5 5).filter (fun tiles => decide (qualifies tiles)) = fiveBoards := by
  decide

private def witness (i : Fin 5) : davisSimayTilings 3 1 1 :=
  ⟨boardOf i, by fin_cases i <;> decide⟩

private theorem boardOf_injective : Function.Injective boardOf := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private theorem witness_surjective : Function.Surjective witness := by
  intro tiling
  have hweight : (tiling.val.map tileLength).sum = 5 := tiling.property.1
  have hvalid : qualifies tiling.val := tiling.property
  have hmem : tiling.val ∈ (boards 5 5).filter (fun tiles => decide (qualifies tiles)) :=
    List.mem_filter.mpr ⟨mem_boards tiling.val 5 5 (by decide) hweight, decide_eq_true hvalid⟩
  have hrows : tiling.val = boardOf 0 ∨ tiling.val = boardOf 1 ∨
      tiling.val = boardOf 2 ∨ tiling.val = boardOf 3 ∨ tiling.val = boardOf 4 := by
    simpa only [boardCertificate, fiveBoards, List.mem_cons, List.not_mem_nil, or_false] using hmem
  rcases hrows with h | h | h | h | h
  · exact ⟨0, Subtype.ext h.symm⟩
  · exact ⟨1, Subtype.ext h.symm⟩
  · exact ⟨2, Subtype.ext h.symm⟩
  · exact ⟨3, Subtype.ext h.symm⟩
  · exact ⟨4, Subtype.ext h.symm⟩

theorem counterexample_card : Nat.card (davisSimayTilings 3 1 1) = 5 := by
  have hinjective : Function.Injective witness := by
    intro i j h
    exact boardOf_injective (congrArg Subtype.val h)
  let e := Equiv.ofBijective witness ⟨hinjective, witness_surjective⟩
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

end DavisSimayCounterexample

theorem wishpool_target_disproof : ¬ wishpool_target_prop := by
  intro conjecture
  unfold wishpool_target_prop at conjecture
  have h := conjecture 3 1 1 (by decide) (by decide) (by decide)
  dsimp only at h
  have hm : (1 : ℤ) + 1 - (3 : ℤ) = -1 := by decide
  have hempty : Finset.Icc (0 : ℤ) (-1 : ℤ) = ∅ := by decide
  rw [DavisSimayCounterexample.counterexample_card, hm, hempty, Finset.sum_empty, mul_zero] at h
  norm_num at h
