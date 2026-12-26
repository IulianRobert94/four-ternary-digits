/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.
-/
import Polynomial

namespace TernarySquares

/-- Adding a digit above a base-three block does not change the low digits. -/
theorem append (t x y : Nat) (hx : x < 3 ^ t) :
    weight (x + 3 ^ t * y) = weight x + weight y := by
  induction t generalizing x with
  | zero =>
    simp only [Nat.pow_zero] at hx ⊢
    have : x = 0 := by omega
    simp [this, weight_zero]
  | succ t ih =>
    rw [Nat.pow_succ, Nat.mul_comm _ 3] at hx ⊢
    have hdiv : x / 3 < 3 ^ t := by omega
    rw [Nat.mul_assoc, step, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide),
      ih (x/3) hdiv, step x, Nat.add_assoc]

/-- At position i of the exponent vector store a single digit in position h. -/
def atom (i h a k : Nat) : Nat := if i = k then 3^h * a else 0

def insert (C : Nat → Nat) (i h a k : Nat) : Nat := C k + atom i h a k

def light (C : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => light C n + weight (C n)

theorem low_block {C : Nat → Nat} {h h' a : Nat} (i : Nat)
    (low : ∀ k, C k < 3^h) (ha : a ≤ 2) (hh : h < h') :
    ∀ k, insert C i h a k < 3^h' := by
  intro k
  have b := low k
  have p := Nat.pow_le_pow_right (n:=3) (by decide) (Nat.succ_le_of_lt hh)
  rw [Nat.pow_succ] at p
  have le := Nat.mul_le_mul_left (3^h) ha
  unfold insert atom
  split <;> omega

theorem light_insert {C : Nat → Nat} {h a : Nat} (i n : Nat)
    (low : ∀ k, C k < 3^h) (ha : a=1 ∨ a=2) :
    light (insert C i h a) n = light C n + if i<n then 1 else 0 := by
  have one : weight a = 1 := by rcases ha with rfl | rfl <;> rw [step] <;> simp [weight_zero]
  induction n with
  | zero => simp [light]
  | succ n ih =>
    rw [light,ih,light]
    by_cases he : i=n
    · subst n
      simp [insert, atom,Nat.add_assoc]
      rw [append h _ _ (low i), one]
    · simp only [insert,atom,if_neg he,Nat.add_zero]
      simp only [show (i < n+1) ↔ (i < n) by omega]
      omega

def empty : Nat → Nat := fun _ => 0

theorem empty_light (n : Nat) : light empty n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [light,ih,show empty n = 0 by rfl,weight_zero]

def digits (x u v a b c i j k l : Nat) : Nat → Nat :=
  insert (insert (insert (insert empty i 0 1) j x a) k u b) l v c

theorem digit_count {x u v a b c i j k l N : Nat}
    (hx : 0 < x) (hu : x < u) (hv : u < v)
    (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) (hc : c = 1 ∨ c = 2)
    (hi : i < N) (hj : j < N) (hk : k < N) (hl : l < N) :
    light (digits x u v a b c i j k l) N = 4 := by
  have e : ∀ n, empty n < 3^0 := fun _ => by simp [empty]
  have f := low_block (a:=1) i e (by decide) hx
  have g := low_block (a:=a) j f (by omega) hu
  have h := low_block (a:=b) k g (by omega) hv
  unfold digits
  rw [light_insert _ _ h hc, light_insert _ _ g hb, light_insert _ _ f ha,
    light_insert _ _ e (by omega),empty_light,if_pos hi,if_pos hj,if_pos hk,if_pos hl]

theorem light_agree {P : Nat → Int} {C : Nat → Nat}
    (he : ∀ n, sq P n = (C n : Int)) (N : Nat) : count P N = light C N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [count,light,ih,cost,he,Int.natAbs_natCast]

/-- The four labelled terms may collide in arbitrary degrees. No such
    integral polynomial square exists when its degree is positive. -/
theorem no_four_digit_square {x u v a b c i j k l : Nat}
    (hx : 0 < x) (hu : x < u) (hv : u < v)
    (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) (hc : c = 1 ∨ c = 2)
    (P : Nat → Int) (D : Nat) (hD : 0 < D) (h0 : P 0 ≠ 0) (hd : degree P D)
    (hi : i ≤ 2*D) (hj : j ≤ 2*D) (hk : k ≤ 2*D) (hl : l ≤ 2*D)
    (he : ∀ n, sq P n = (digits x u v a b c i j k l n : Int)) : False := by
  apply polynomial_obstruction P D hD h0 hd
  rw [light_agree he]
  exact digit_count hx hu hv ha hb hc (by omega) (by omega) (by omega) (by omega)

#print axioms digit_count
#print axioms no_four_digit_square
end TernarySquares
