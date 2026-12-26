/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.
-/
import Mathlib

namespace Q11

/-- A square with exactly four nonzero ternary digits, the lowest one at position zero. -/
structure Quad (Y a b c x u v : ℕ) : Prop where
  ha : a = 1 ∨ a = 2
  hb : b = 1 ∨ b = 2
  hc : c = 1 ∨ c = 2
  hx : 0 < x
  hu : x < u
  hv : u < v
  eq : Y^2 = 1 + a * 3^x + b * 3^u + c * 3^v

end Q11
