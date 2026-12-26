/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.
-/
import Q11.Equation

namespace Q11

private def weight (n : ℕ) : ℕ :=
  ((Nat.digits 3 n).filter (· ≠ 0)).length

private theorem weight_step {n : ℕ} (hn : 0 < n) :
    weight n = if n % 3 = 0 then weight (n/3) else weight (n/3)+1 := by
  unfold weight
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 3) hn.ne']
  by_cases h : n % 3 = 0 <;> simp [h]

private theorem weight_zero {n : ℕ} (h : weight n = 0) : n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · exact hn
    rw [weight_step (Nat.pos_of_ne_zero hn)] at h
    split at h
    · have := ih (n/3) (by omega) h
      omega
    · omega

/-- Drop the initial zero digits, then extract the next nonzero digit. -/
private theorem peel {n k : ℕ} (h : weight n = k+1) :
    ∃ a s m : ℕ, (a = 1 ∨ a = 2) ∧ n = 3^s * (a + 3*m) ∧ weight m = k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn, weight] at h
    rw [weight_step (Nat.pos_of_ne_zero hn)] at h
    split at h
    · obtain ⟨a, s, m, ha, he, hw⟩ := ih (n/3) (by omega) h
      refine ⟨a, s+1, m, ha, ?_, hw⟩
      rw [pow_succ', mul_assoc, ← he]
      omega
    · exact ⟨n % 3, 0, n/3, by omega, by simp; omega, by omega⟩

/-- Read the four nonzero ternary positions of a square prime to 3. -/
theorem decode {Y : ℕ} (h : ¬ 3 ∣ Y)
    (hw : ((Nat.digits 3 (Y^2)).filter (· ≠ 0)).length = 4) :
    ∃ a b c x u v : ℕ, Quad Y a b c x u v := by
  have he : Y^2 % 3 = 1 := by
    rw [Nat.pow_mod]
    rcases (show Y % 3 = 1 ∨ Y % 3 = 2 from by omega) with h1 | h2
    · rw [h1]
    · rw [h2]
  have hpos : 0 < Y^2 := by omega
  change weight (Y^2) = 4 at hw
  rw [weight_step hpos, ite_eq_right (by omega)] at hw
  have hh : weight (Y^2 / 3) = 3 := by omega
  obtain ⟨a, i, A, ha, hA, wA⟩ := peel hh
  obtain ⟨b, j, B, hb, hB, wB⟩ := peel wA
  obtain ⟨c, k, C, hc, hC, wC⟩ := peel wB
  refine ⟨a, b, c, i+1, i+1+(j+1), i+1+(j+1)+(k+1), ha, hb, hc,
    by omega, by omega, by omega, ?_⟩
  have h0 : Y^2 = 1 + 3 * (Y^2 / 3) := by omega
  rw [h0, hA, hB, hC, weight_zero wC]
  simp only [pow_add, pow_one]
  ring

private theorem weight_prepend {a : ℕ} (ha : a = 1 ∨ a = 2) (m : ℕ) :
    weight (a + 3*m) = weight m + 1 := by
  rw [weight_step (by omega), ite_eq_right (by omega), show (a + 3*m) / 3 = m by omega]

private theorem weight_shift (j m : ℕ) : weight (3^j*m) = weight m := by
  by_cases hm : m = 0
  · simp [hm]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, weight_step (by positivity), ite_eq_left (by omega),
        Nat.mul_div_cancel_left _ (by decide : 0 < 3), ih]

/-- The arithmetic equation implies the original four-digit condition. -/
theorem encode {Y a b c x u v : ℕ} (h : Quad Y a b c x u v) :
    ¬ 3 ∣ Y ∧ ((Nat.digits 3 (Y^2)).filter (· ≠ 0)).length = 4 := by
  obtain ⟨ha, hb, hc, hx, hu, hv, he⟩ := h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ x by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 1 + i + 1 ≤ u by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 + i + 1 + j + 1 ≤ v by omega)
  have he' : Y^2 = 1 + 3 * (3^i * (a + 3 * (3^j * (b + 3 * (3^k * (c + 3*0)))))) := by
    rw [he]
    simp only [pow_add, pow_one]
    ring
  constructor
  · intro hY
    have := dvd_pow hY (by decide : 2 ≠ 0)
    omega
  · change weight (Y^2) = 4
    rw [he', weight_prepend (Or.inl rfl), weight_shift, weight_prepend ha, weight_shift,
      weight_prepend hb, weight_shift, weight_prepend hc]
    simp [weight]

/-- Exact equivalence between the equation and the digit formulation of Question 11. -/
theorem quad_iff {Y : ℕ} :
    (∃ a b c x u v : ℕ, Quad Y a b c x u v) ↔
      ¬ 3 ∣ Y ∧ ((Nat.digits 3 (Y^2)).filter (· ≠ 0)).length = 4 := by
  constructor
  · rintro ⟨a, b, c, x, u, v, h⟩
    exact encode h
  · exact fun ⟨h, hw⟩ => decode h hw

/-- The ten known roots in OEIS A336797 all satisfy the original digit condition. -/
theorem known_examples :
    ∀ Y ∈ ([7, 14, 16, 17, 26, 35, 47, 68, 350, 3788] : List ℕ),
      ¬ 3 ∣ Y ∧ ((Nat.digits 3 (Y^2)).filter (· ≠ 0)).length = 4 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  decide

end Q11
