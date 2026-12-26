/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.
-/
import Q11.High
import Q11.Low
import Q11.Relations
import Q11.Problem

/-!
# Putting the two ranges together

The dependence of the subspace argument on the coefficients and parity
is uniformized by an explicit maximum over finitely many possibilities.
-/

namespace Q11

def BridgeBound : Prop := ∀ (α β : ℝ), IsAlgebraic ℚ α → IsAlgebraic ℚ β →
    ∃ T : Finset (Fin 3 → ℚ), (∀ r ∈ T, r ≠ 0) ∧
      ∀ (Y m j n : ℕ), Y % 3 ≠ 0 → (m = 0 ∨ n = 0) →
      |(Y : ℝ)*3^m - α*3^j - β*3^n| ≤ (3 : ℝ)^m *
        (max ((Y : ℝ)*3^m) (max ((3 : ℝ)^j) (3^n))) ^ (-(1/100 : ℝ)) →
      ∃ r ∈ T, r 0 * (Y : ℚ)*3^m + r 1 * 3^j + r 2 * 3^n = 0

def GapBound : Prop := ∃ N : ℕ, ∀ {Y a b c x u v : ℕ}, Quad Y a b c x u v → N ≤ v →
    100*x ≤ 51*v ∧ 49*v ≤ 100*u ∧ 100*(u-x) ≤ 51*v

private lemma fixed_digits (hs : BridgeBound) (b c ρ : ℕ) :
    ∃ N : ℕ, ∀ {Y a x u v : ℕ}, Quad Y a b c x u v → v%2 = ρ → N ≤ v →
      49*v ≤ 100*u → 100*(u-x) ≤ 51*v → 5*x < v → False := by
  obtain ⟨T, ht, hT⟩ := hs (lead c ρ) (corr b c ρ) (lead_alg c ρ) (corr_alg b c ρ)
  obtain ⟨M, hM⟩ := relations (lead c ρ) (corr b c ρ) T ht
  refine ⟨max 10000 (50*M), ?_⟩
  intro Y a x u v h hp hv h₂ h₃ hx
  obtain ⟨m, j, n, hm, hj, hpos, herr, hsmall⟩ := high_approx h (by omega) h₂ h₃ hx
  rw [hp] at hpos herr hsmall
  exact hM (by omega : M ≤ v/50) hj hpos herr (hT Y m j n h.mod3 hm hsmall)

/-- A bound for the largest nonzero position of a primitive ternary square of weight four. -/
theorem bounded_of (hs : BridgeBound) (hg : GapBound) :
    ∃ N : ℕ, ∀ {Y a b c x u v : ℕ}, Quad Y a b c x u v → v < N := by
  obtain ⟨L, hL⟩ := hg
  choose N hN using fixed_digits hs
  let f : Fin 3 × Fin 3 × Fin 2 → ℕ := fun p ↦ N p.1 p.2.1 p.2.2
  let M := Finset.univ.sup f
  refine ⟨max (max L 10000) M, ?_⟩
  intro Y a b c x u v h
  by_contra! hbig
  obtain ⟨h₁, h₂, h₃⟩ := hL h (by omega)
  rcases le_or_gt v (5*x) with hx | hx
  · exact low_impossible h (by omega) h₁ h₂ hx
  · have hb := h.hb
    have hc := h.hc
    let p : Fin 3 × Fin 3 × Fin 2 := (⟨b, by omega⟩, ⟨c, by omega⟩, ⟨v%2, by omega⟩)
    have hM : N b c (v%2) ≤ M := Finset.le_sup (f := f) (Finset.mem_univ p)
    exact hN b c (v%2) h rfl (by omega) h₂ h₃ hx

theorem finite_of (hs : BridgeBound) (hg : GapBound) :
    Set.Finite {Y : ℕ | ¬ 3 ∣ Y ∧ ((Nat.digits 3 (Y^2)).filter (· ≠ 0)).length = 4} := by
  obtain ⟨N, hN⟩ := bounded_of hs hg
  apply (Set.finite_Iic (3^N : ℕ)).subset
  intro Y hY
  obtain ⟨a, b, c, x, u, v, h⟩ := quad_iff.mpr hY
  have hv := hN h
  exact h.bound.trans (Nat.pow_le_pow_right (by decide) (by omega))

#print axioms finite_of

end Q11
