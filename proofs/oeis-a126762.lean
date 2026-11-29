import OMAStatements.S_oeis_a126762
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a126762.main) := by
  intro h
  obtain ⟨a, ⟨⟨l, r⟩, u⟩, ⟨-, s⟩, -⟩ := h 363 (by decide)
  have : a ≤ 366 := u ⟨by decide, by decide +kernel⟩
  obtain rfl | rfl | rfl : a = 364 ∨ a = 365 ∨ a = 366 := by omega
  all_goals revert r s; decide +kernel
