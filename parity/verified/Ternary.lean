/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.

  The polynomial obstruction in the proof of finiteness for OEIS A336797.
  Only the Lean standard library is needed.
-/
import Std

namespace TernarySquares

/-- Number of nonzero base-three digits. -/
def weight (n : Nat) : Nat :=
  if h : 0 < n then (if n % 3 = 0 then 0 else 1) + weight (n/3) else 0
termination_by n
decreasing_by exact Nat.div_lt_self h (by decide)

theorem weight_zero : weight 0 = 0 := by rw [weight]; simp

theorem step (n : Nat) :
    weight n = (if n % 3 = 0 then 0 else 1) + weight (n/3) := by
  by_cases hn : 0 < n
  · rw [weight, dif_pos hn]
  · have : n = 0 := by omega
    simp [this]

theorem times_three (n : Nat) : weight (3*n) = weight n := by
  rw [step, Nat.mul_div_cancel_left _ (by decide)]
  simp

theorem times_power (k n : Nat) : weight (3^k*n) = weight n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ, Nat.mul_comm _ 3, Nat.mul_assoc, times_three, ih]

theorem weight_zero_iff (n : Nat) : weight n = 0 ↔ n = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn, weight_zero]
    have := ih (n/3) (Nat.div_lt_self (by omega) (by decide))
    rw [step]
    split <;> omega

/-- All factors of a power of three are powers of three. -/
def pureThree (n : Nat) : Prop := ∃ k : Nat, n = 3^k

theorem pure_product {x y : Nat} (hx : pureThree x) (hy : pureThree y) :
    pureThree (x*y) := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact ⟨i+j,(Nat.pow_add ..).symm⟩

private theorem next_pure {x : Nat} (hx : pureThree x) : pureThree (3*x) :=
  pure_product ⟨1,by decide⟩ hx

theorem prime_three {x y : Nat} (h : x*y % 3 = 0) : x % 3 = 0 ∨ y % 3 = 0 := by
  rw [Nat.mul_mod] at h
  have hx : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  have hy : y%3=0 ∨ y%3=1 ∨ y%3=2 := by omega
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    simp [hx,hy] at h ⊢

theorem split_pure {x y : Nat} (h : pureThree (x*y)) : pureThree x ∧ pureThree y := by
  obtain ⟨k,h⟩ := h
  induction k generalizing x y with
  | zero =>
    rw [Nat.pow_zero] at h
    have hx : x ≤ 1 := Nat.le_of_dvd (by decide) ⟨y,h.symm⟩
    have hy : y ≤ 1 := Nat.le_of_dvd (by decide) ⟨x,by rw [Nat.mul_comm]; exact h.symm⟩
    have hx0 : x ≠ 0 := by intro h0; simp [h0] at h
    have hy0 : y ≠ 0 := by intro h0; simp [h0] at h
    exact ⟨⟨0,by omega⟩,⟨0,by omega⟩⟩
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm _ 3] at h
    rcases prime_three (x:=x) (y:=y) (by rw [h]; simp) with hx | hy
    · have he : x = 3*(x/3) := by omega
      obtain ⟨ha,hb⟩ := ih (x:=x/3) (y:=y) (Nat.mul_left_cancel (by decide : 0 < 3)
        (by rw [← Nat.mul_assoc, ← he, h]))
      exact ⟨he ▸ next_pure ha,hb⟩
    · have he : y = 3*(y/3) := by omega
      obtain ⟨ha,hb⟩ := ih (x:=x) (y:=y/3) (Nat.mul_left_cancel (by decide : 0 < 3)
        (by rw [Nat.mul_left_comm, ← he,h]))
      exact ⟨ha, he ▸ next_pure hb⟩

theorem pure_odd {n : Nat} (h : pureThree n) : n % 2 = 1 := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem digit_iff (n : Nat) : weight n = 1 ↔ pureThree n ∨ ∃ k : Nat, n = 2*3^k := by
  constructor
  · induction n using Nat.strongRecOn with
    | ind n ih =>
      intro h
      by_cases hn : n = 0
      · simp [hn, weight_zero] at h
      rw [step] at h
      split at h
      · rename_i h0
        have he : n = 3*(n/3) := by omega
        rcases ih (n/3) (Nat.div_lt_self (by omega) (by decide)) (by omega) with hp | ⟨k,hk⟩
        · exact Or.inl (he ▸ next_pure hp)
        · exact Or.inr ⟨k+1,by rw [Nat.pow_succ]; omega⟩
      · have : n/3 = 0 := (weight_zero_iff _).mp (by omega)
        rcases (show n = 1 ∨ n = 2 by omega) with h1 | h2
        · exact Or.inl ⟨0, by omega⟩
        · exact Or.inr ⟨0, by omega⟩
  · rintro (⟨k,rfl⟩ | ⟨k,rfl⟩)
    · simpa using (times_power k 1).trans (show weight 1 = 1 by rw [step]; simp [weight_zero])
    · rw [Nat.mul_comm, times_power, step]
      simp [weight_zero]

theorem four_cost {n : Nat} (h : weight n = 1) : ¬ 4 ∣ n := by
  rcases (digit_iff _).mp h with hp | ⟨k,rfl⟩
  · have := pure_odd hp
    omega
  · have := pure_odd (n:=3^k) ⟨k,rfl⟩
    omega

theorem square_pure {n : Nat} (h : weight (n*n) = 1) : pureThree n := by
  rcases (digit_iff _).mp h with hp | ⟨k,hk⟩
  · exact (split_pure hp).1
  · have hh := four_cost h
    have : n%2=0 := by
      have hn : n*n % 2 = 0 := by omega
      rw [Nat.mul_mod] at hn
      rcases (show n%2=0 ∨ n%2=1 by omega) with h | h <;> simp [h] at hn ⊢
    have he : n = 2*(n/2) := by omega
    exact False.elim (hh ⟨(n/2)*(n/2),by rw [he]; grind⟩)

theorem mixed_pure {x y : Nat} (h : weight (2*(x*y)) = 1) : pureThree x ∧ pureThree y := by
  rcases (digit_iff _).mp h with hp | ⟨k,hk⟩
  · have := pure_odd hp
    omega
  · exact split_pure ⟨k,by omega⟩

theorem binomial {x y : Nat} (hx : x ≠ 0) (hy : y ≠ 0) :
    weight (x*x) + weight (2*(x*y)) + weight (y*y) ≠ 4 := by
  intro h
  have e1 : weight (x*x) ≠ 0 := by simp [Nat.mul_eq_zero,weight_zero_iff,hx]
  have e2 : weight (2*(x*y)) ≠ 0 := by simp [Nat.mul_eq_zero,weight_zero_iff,hx,hy]
  have e3 : weight (y*y) ≠ 0 := by simp [Nat.mul_eq_zero,weight_zero_iff,hy]
  have pp : pureThree x ∧ pureThree y := by
    by_cases hh : weight (2*(x*y)) = 1
    · exact mixed_pure hh
    · exact ⟨square_pure (by omega),square_pure (by omega)⟩
  have w1 := (digit_iff _).mpr (Or.inl (pure_product pp.1 pp.1))
  have w2 := (digit_iff _).mpr (Or.inr (show ∃ k, 2*(x*y)=2*3^k by
    obtain ⟨k,hk⟩ := pure_product pp.1 pp.2
    exact ⟨k,by rw [hk]⟩))
  have w3 := (digit_iff _).mpr (Or.inl (pure_product pp.2 pp.2))
  omega

#print axioms binomial
end TernarySquares
