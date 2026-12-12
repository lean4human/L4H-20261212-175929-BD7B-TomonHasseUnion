import Target

private theorem between_in_box {flip : Bool} {a b x : TomonPoint}
    (hab : TomonComparable flip a b) :
    TomonInBox a b x ↔ TomonComparable flip a x ∧ TomonComparable flip x b := by
  cases flip
  · simp only [TomonComparable, Bool.false_eq_true, ↓reduceIte] at hab ⊢
    simp only [TomonInBox, min_eq_left hab.1, max_eq_right hab.1, min_eq_left hab.2,
      max_eq_right hab.2]
    tauto
  · simp only [TomonComparable, ↓reduceIte] at hab ⊢
    simp only [TomonInBox, min_eq_right hab.2, max_eq_left hab.2, min_eq_left hab.1,
      max_eq_right hab.1]
    tauto

private theorem cover_iff_cover_box {n : ℕ} {p : Fin n → TomonPoint} {i j : Fin n}
    {flip : Bool} (hab : TomonComparable flip (p i) (p j)) :
    TomonIsCover flip p i j ↔ TomonBoxAdj p i j := by
  constructor
  · rintro ⟨hne, _, avoid⟩
    exact ⟨hne, fun a hai haj hbox => avoid a hai haj ((between_in_box hab).mp hbox)⟩
  · rintro ⟨hne, avoid⟩
    exact ⟨hne, hab, fun a hai haj hin => avoid a hai haj ((between_in_box hab).mpr hin)⟩

private theorem box_adj_comm {n : ℕ} {p : Fin n → TomonPoint} {i j : Fin n} :
    TomonBoxAdj p i j ↔ TomonBoxAdj p j i := by
  simp only [TomonBoxAdj, TomonInBox]
  constructor
  · rintro ⟨hne, avoid⟩
    exact ⟨hne.symm, fun a haj hai hbox => avoid a hai haj (by simpa [min_comm, max_comm] using hbox)⟩
  · rintro ⟨hne, avoid⟩
    exact ⟨hne.symm, fun a hai haj hbox => avoid a haj hai (by simpa [min_comm, max_comm] using hbox)⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n p _ i j
  constructor
  · intro h
    rcases le_total (p i).1 (p j).1 with hx | hx
    · rcases le_total (p i).2 (p j).2 with hy | hy
      · exact Or.inl (Or.inl ((cover_iff_cover_box (flip := false) ⟨hx, hy⟩).mpr h))
      · exact Or.inr (Or.inl ((cover_iff_cover_box (flip := true) ⟨hx, hy⟩).mpr h))
    · have h' := box_adj_comm.mp h
      rcases le_total (p j).2 (p i).2 with hy | hy
      · exact Or.inl (Or.inr ((cover_iff_cover_box (flip := false) ⟨hx, hy⟩).mpr h'))
      · exact Or.inr (Or.inr ((cover_iff_cover_box (flip := true) ⟨hx, hy⟩).mpr h'))
  · intro h
    rcases h with h | h
    · rcases h with h | h
      · exact (cover_iff_cover_box h.2.1).mp h
      · exact box_adj_comm.mpr ((cover_iff_cover_box h.2.1).mp h)
    · rcases h with h | h
      · exact (cover_iff_cover_box h.2.1).mp h
      · exact box_adj_comm.mpr ((cover_iff_cover_box h.2.1).mp h)
