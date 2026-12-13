import Target

private def dsTileLength : Option ℕ → ℕ
  | none => 1
  | some k => k + 1

private theorem dsLength_le_sum (tiles : List (Option ℕ)) :
    tiles.length ≤ (tiles.map dsTileLength).sum := by
  have h := List.length_le_sum_of_one_le (tiles.map dsTileLength) (by
    intro x hx
    obtain ⟨tile, _, rfl⟩ := List.mem_map.mp hx
    cases tile <;> simp [dsTileLength])
  simpa using h

private theorem dsMember_le_sum {tiles : List (Option ℕ)} {tile : Option ℕ}
    (h : tile ∈ tiles) : dsTileLength tile ≤ (tiles.map dsTileLength).sum := by
  induction tiles with
  | nil => cases h
  | cons x xs ih =>
      rcases List.mem_cons.mp h with rfl | hmem
      · simp only [List.map_cons, List.sum_cons]
        omega
      · have hle := ih hmem
        simp only [List.map_cons, List.sum_cons]
        omega

private def dsPack : Option ℕ → Option (Fin 5)
  | none => none
  | some k => if h : k < 5 then some ⟨k, h⟩ else none

private theorem dsUnpack_pack (tile : Option ℕ) (h : dsTileLength tile ≤ 5) :
    (dsPack tile).map Fin.val = tile := by
  cases tile with
  | none => rfl
  | some k =>
      have hk : k < 5 := by simp [dsTileLength] at h; omega
      simp [dsPack, hk]

private theorem dsUnpack_list (tiles : List (Option ℕ))
    (h : ∀ tile ∈ tiles, dsTileLength tile ≤ 5) :
    ((tiles.map dsPack).map (Option.map Fin.val)) = tiles := by
  induction tiles with
  | nil => rfl
  | cons x xs ih =>
      have hx : dsTileLength x ≤ 5 := h x (by simp)
      have hxs : ∀ y ∈ xs, dsTileLength y ≤ 5 := by
        intro y hy
        exact h y (by simp [hy])
      simpa [dsUnpack_pack x hx] using ih hxs

private theorem dsFinite_five :
    Set.Finite {tiles : List (Option ℕ) | (tiles.map dsTileLength).sum = 5} := by
  let decode : List (Option (Fin 5)) → List (Option ℕ) :=
    List.map (Option.map Fin.val)
  have hfinite : Set.Finite {tiles : List (Option (Fin 5)) | tiles.length ≤ 5} :=
    List.finite_length_le _ _
  apply (hfinite.image decode).subset
  intro tiles hsum
  change (tiles.map dsTileLength).sum = 5 at hsum
  have hlength : tiles.length ≤ 5 := by
    have h := dsLength_le_sum tiles
    omega
  have htile : ∀ tile ∈ tiles, dsTileLength tile ≤ 5 := by
    intro tile hmem
    have h := dsMember_le_sum hmem
    omega
  refine ⟨tiles.map dsPack, ?_, ?_⟩
  · simpa using hlength
  · exact dsUnpack_list tiles htile

private theorem dsTilings_finite : Finite (davisSimayTilings 3 1 1) := by
  letI : Finite {tiles : List (Option ℕ) // (tiles.map dsTileLength).sum = 5} :=
    dsFinite_five.to_subtype
  have hfun : dsTileLength =
      (fun x : Option ℕ => match x with | none => 1 | some k => k + 1) := by
    funext x
    cases x <;> rfl
  refine Finite.of_injective
    (fun t : davisSimayTilings 3 1 1 =>
      (⟨t.val, ?_⟩ : {tiles : List (Option ℕ) // (tiles.map dsTileLength).sum = 5})) ?_
  · have h := t.property.1
    change (t.val.map (fun x : Option ℕ => match x with
      | none => 1 | some k => k + 1)).sum = 1 + 1 + 3 at h
    rw [← hfun] at h
    norm_num at h
    exact h
  · intro a b hab
    apply Subtype.ext
    exact congrArg
      (fun t : {tiles : List (Option ℕ) // (tiles.map dsTileLength).sum = 5} => t.val)
      hab

private def dsWitness : davisSimayTilings 3 1 1 :=
  ⟨[none, some 1, some 0, some 0], by decide⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  haveI : Finite (davisSimayTilings 3 1 1) := dsTilings_finite
  haveI : Nonempty (davisSimayTilings 3 1 1) := ⟨dsWitness⟩
  have hcard : 0 < Nat.card (davisSimayTilings 3 1 1) := Nat.card_pos
  have heq := h 3 1 1 (by decide) (by decide) (by decide)
  norm_num at heq
  exact (Nat.ne_of_gt hcard) (by exact_mod_cast heq)
