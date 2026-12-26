/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.
-/
import Q11.Equation

/-!
# Excluding a fixed finite collection of rational relations

If the ratio of the two auxiliary powers of 3 tends to infinity and the
nonzero approximation error tends to zero, no fixed nonzero rational row
can vanish on the three coordinates indefinitely.
-/

namespace Q11

private lemma eventually_large {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ N : ℕ, ∀ t : ℕ, N ≤ t → b < a * 3^t := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (b / a) (by norm_num : (1 : ℝ) < 3)
  refine ⟨N, fun t ht ↦ ?_⟩
  rw [mul_comm, ← div_lt_iff₀ ha]
  exact hN.trans_le (pow_le_pow_right₀ (by norm_num) ht)

private lemma bound_row (A B c : ℝ) (hne : A ≠ 0 ∨ B ≠ 0 ∨ c ≠ 0) :
    ∃ N : ℕ, ∀ {t : ℕ} {D Z F : ℝ}, N ≤ t → 1 ≤ Z → (3 : ℝ)^t * Z ≤ D →
      0 < F → F * (3 : ℝ)^t ≤ 1 → |A * D + B * Z| = |c| * F → False := by
  by_cases ha : A = 0
  · subst A
    by_cases hb : B = 0
    · subst B
      have hc : c ≠ 0 := by simpa using hne
      refine ⟨0, fun _ _ _ hf _ he ↦ ?_⟩
      have hz : 0 < |c| * _ := mul_pos (abs_pos.mpr hc) hf
      rw [← he] at hz
      simp at hz
    obtain ⟨N, hN⟩ := eventually_large (abs_pos.mpr hb) |c|
    refine ⟨N, fun {t D Z F} ht hZ _ _ hF he ↦ ?_⟩
    rw [zero_mul, zero_add, abs_mul, abs_of_nonneg (zero_le_one.trans hZ)] at he
    apply (hN t ht).not_ge
    calc |B| * 3^t ≤ |B| * Z * 3^t := by
           exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg _) hZ)
             (by positivity)
         _ = |c| * (F * 3^t) := by rw [he, mul_assoc]
         _ ≤ |c| := mul_le_of_le_one_right (abs_nonneg _) hF
  obtain ⟨N, hN⟩ := eventually_large (abs_pos.mpr ha) (|c| + |B|)
  refine ⟨N, fun {t D Z F} ht hZ hD hf hF he ↦ ?_⟩
  have hz : 0 < Z := zero_lt_one.trans_le hZ
  have hd : 0 ≤ D := le_trans (by positivity) hD
  have hfz : F ≤ Z :=
    ((le_mul_of_one_le_right hf.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))).trans hF).trans hZ
  apply (hN t ht).not_ge
  apply le_of_mul_le_mul_right _ hz
  calc |A| * 3^t * Z = |A| * (3^t * Z) := mul_assoc _ _ _
       _ ≤ |A| * D := mul_le_mul_of_nonneg_left hD (abs_nonneg _)
       _ = |A * D + B * Z - B * Z| := by rw [add_sub_cancel_right, abs_mul, abs_of_nonneg hd]
       _ ≤ |A * D + B * Z| + |B * Z| := abs_sub _ _
       _ = |c| * F + |B| * Z := by rw [he, abs_mul, abs_of_pos hz]
       _ ≤ (|c| + |B|) * Z := by
         rw [add_mul]
         exact add_le_add_left (mul_le_mul_of_nonneg_left hfz (abs_nonneg _)) _

private lemma one_row (α β : ℝ) (r : Fin 3 → ℚ) (hr : r ≠ 0) :
    ∃ N : ℕ, ∀ {Y m j n t : ℕ}, N ≤ t → t+n ≤ j →
      0 < |(Y : ℝ)*3^m - α*3^j - β*3^n| →
      |(Y : ℝ)*3^m - α*3^j - β*3^n| * (3 : ℝ)^t ≤ 1 →
      r 0 * (Y : ℚ)*3^m + r 1 * 3^j + r 2 * 3^n = 0 → False := by
  let c : ℝ := r 0
  let A : ℝ := c * α + r 1
  let B : ℝ := c * β + r 2
  have hne : A ≠ 0 ∨ B ≠ 0 ∨ c ≠ 0 := by
    by_contra! h
    obtain ⟨ha,hb,hc⟩ := h
    have h0 : r 0 = 0 := by simpa [c] using hc
    have h1 : r 1 = 0 := by simpa [A, hc] using ha
    have h2 : r 2 = 0 := by simpa [B, hc] using hb
    apply hr
    ext i
    fin_cases i <;> simp [h0, h1, h2]
  obtain ⟨N, hN⟩ := bound_row A B c hne
  refine ⟨N, fun {Y m j n t} ht hj hf hs he ↦ ?_⟩
  have hd : (3 : ℝ)^t * 3^n ≤ 3^j := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hj
  apply hN ht (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := n)) hd hf hs
  have hq : (r 0 : ℝ) * (Y : ℝ)*3^m + (r 1 : ℝ)*3^j + (r 2 : ℝ)*3^n = 0 := by
    exact_mod_cast he
  have hlin : A*3^j + B*3^n = -(c * ((Y : ℝ)*3^m - α*3^j - β*3^n)) := by
    unfold A B c
    linear_combination hq
  rw [hlin, abs_neg, abs_mul]

/-- A finite collection of nonzero rational rows cannot persist in the
separated, small positive error range. -/
theorem relations (α β : ℝ) (T : Finset (Fin 3 → ℚ)) (ht : ∀ r ∈ T, r ≠ 0) :
    ∃ N : ℕ, ∀ {Y m j n t : ℕ}, N ≤ t → t+n ≤ j →
      0 < |(Y : ℝ)*3^m - α*3^j - β*3^n| →
      |(Y : ℝ)*3^m - α*3^j - β*3^n| * (3 : ℝ)^t ≤ 1 →
      (∃ r ∈ T, r 0 * (Y : ℚ)*3^m + r 1 * 3^j + r 2 * 3^n = 0) → False := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert r T _ ih =>
    obtain ⟨N, hN⟩ := ih (fun s hs ↦ ht s (Finset.mem_insert_of_mem hs))
    obtain ⟨M, hM⟩ := one_row α β r (ht r (Finset.mem_insert_self _ _))
    refine ⟨max N M, ?_⟩
    rintro Y m j n t h hj hf hs ⟨s, hmem, he⟩
    rcases Finset.mem_insert.mp hmem with rfl | hm
    · exact hM ((le_max_right _ _).trans h) hj hf hs he
    · exact hN ((le_max_left _ _).trans h) hj hf hs ⟨s, hm, he⟩

#print axioms relations

end Q11
