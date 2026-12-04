import OMAStatements.S_mo_275666

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_275666.main := by
  intro n h h'
  rw [show (∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a * (a + 1) / 2 + b * (b + 1) / 2 + c * (c + 1) / 2 = n) ↔
      ∃ a < 21, ∃ b < 21, ∃ c < 21, 0 < a ∧ 0 < b ∧ 0 < c ∧
        a * (a + 1) / 2 + b * (b + 1) / 2 + c * (c + 1) / 2 = n by
    have k (a) (e : a * (a + 1) / 2 ≤ n) : a < 21 := by
      by_contra! g; have := Nat.mul_le_mul g (Nat.add_le_add_right g 1); omega
    exact ⟨fun ⟨a, b, c, e⟩ => ⟨a, k a (by omega), b, k b (by omega), c, k c (by omega), e⟩,
      fun ⟨a, _, b, _, c, _, e⟩ => ⟨a, b, c, e⟩⟩]
  revert n; decide +kernel
