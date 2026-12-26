/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.
-/
import Q11.Finish

namespace Q11

/-- Translating the roots version into the literal squares version of the question. -/
theorem finite_squares_of_finite_roots
    (hr : Set.Finite {Y : ℕ | ¬ 3 ∣ Y ∧ ((Nat.digits 3 (Y^2)).filter (· ≠ 0)).length = 4}) :
    Set.Finite {n : ℕ | IsSquare n ∧ ¬ 3 ∣ n ∧
      ((Nat.digits 3 n).filter (· ≠ 0)).length = 4} := by
  apply (hr.image (fun Y ↦ Y^2)).subset
  rintro n ⟨⟨Y, rfl⟩, h, hw⟩
  refine ⟨Y, ⟨?_, ?_⟩, ?_⟩
  · exact fun hd ↦ h (dvd_mul_of_dvd_left hd _)
  · simpa only [sq] using hw
  · exact sq Y

end Q11
