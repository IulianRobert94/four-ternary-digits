/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.
-/
import Ternary

namespace TernarySquares

/-- The first t terms of the convolution at degree k. -/
def cross (P : Nat → Int) (k : Nat) : Nat → Int
  | 0 => 0
  | t+1 => cross P k t + P t * P (k-t)

/-- Coefficient at degree k of P squared, pairing (i,j) and (j,i). -/
def sq (P : Nat → Int) (k : Nat) : Int :=
  2 * cross P k ((k+1)/2) + if k%2=0 then P (k/2)*P (k/2) else 0

def degree (P : Nat → Int) (D : Nat) : Prop :=
  P D ≠ 0 ∧ ∀ i, D < i → P i = 0

def cost (P : Nat → Int) (k : Nat) : Nat := weight (sq P k).natAbs

def count (P : Nat → Int) : Nat → Nat
  | 0 => 0
  | t+1 => count P t + cost P t

private theorem cross_zero (P : Nat → Int) (k t : Nat)
    (h : ∀ i, i < t → P i = 0 ∨ P (k-i) = 0) : cross P k t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [cross, ih (fun i hi => h i (by omega))]
    rcases h t (by omega) with hz | hz <;> simp [hz]

private theorem cross_single (P : Nat → Int) (k t u : Nat) (hu : u < t)
    (h : ∀ i, i < t → i ≠ u → P i = 0 ∨ P (k-i) = 0) :
    cross P k t = P u * P (k-u) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [cross]
    by_cases ht : u=t
    · subst u
      rw [cross_zero P k t (fun i hi => h i (by omega) (by omega)), Int.zero_add]
    · rw [ih (by omega) (fun i hi => h i (by omega))]
      rcases h t (by omega) (by omega) with hz | hz <;> simp [hz]

theorem sq_zero (P : Nat → Int) : sq P 0 = P 0 * P 0 := by simp [sq,cross]

theorem sq_top {P : Nat → Int} {D : Nat} (hd : degree P D) :
    sq P (2*D) = P D * P D := by
  have hh : cross P (2*D) D = 0 := cross_zero P (2*D) D
    (fun i hi => Or.inr (hd.2 _ (by omega)))
  simp [sq,show (2*D+1)/2 = D by omega,hh]

theorem sq_first {P : Nat → Int} {i : Nat} (hi : 0 < i)
    (h : ∀ b, 0 < b → b < i → P b = 0) :
    sq P i = 2 * (P 0 * P i) := by
  have hh := cross_single P i ((i+1)/2) 0 (by omega)
    (fun b hb hn => Or.inl (h b (by omega) (by omega)))
  rw [sq,hh,Nat.sub_zero]
  split
  · rw [h (i/2) (by omega) (by omega)]
    simp
  · simp

theorem sq_last {P : Nat → Int} {D j : Nat} (hd : degree P D) (hj : j < D)
    (h : ∀ b, j < b → b < D → P b = 0) :
    sq P (D+j) = 2 * (P j * P D) := by
  have hh := cross_single P (D+j) ((D+j+1)/2) j (by omega) (by
    intro b hb hn
    by_cases hs : b < j
    · exact Or.inr (hd.2 _ (by omega))
    · exact Or.inl (h b (by omega) (by omega)))
  rw [sq, hh, show D+j-j = D by omega]
  split
  · rw [h ((D+j)/2) (by omega) (by omega)]
    simp
  · simp

theorem sq_diagonal {P : Nat → Int} {i : Nat} (hz : sq P (2*i) = 0) :
    2 ∣ P i := by
  simp [sq] at hz
  have hh : P i*P i % 2 = 0 := by omega
  rw [Int.mul_emod] at hh
  rcases (show P i % 2 = 0 ∨ P i % 2 = 1 by omega) with he | he
  · omega
  · simp [he] at hh

theorem cost_pos {P : Nat → Int} {k : Nat} (h : sq P k ≠ 0) : 0 < cost P k := by
  have : cost P k ≠ 0 := by simp [cost,weight_zero_iff,h]
  omega

theorem count_step {P : Nat → Int} {a b : Nat} (h : a < b) :
    count P a + cost P a ≤ count P b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases e : a=b
    · subst b
      exact Nat.le_refl _
    · rw [count]
      have := ih (by omega)
      omega

/-- With an interior monomial, four forced slots exhaust the budget.
    A fifth location, twice the first interior degree, then gives a parity contradiction. -/
theorem interior {P : Nat → Int} {D i j : Nat} (h0 : P 0 ≠ 0) (hd : degree P D)
    (hi : 0 < i) (hij : i ≤ j) (hj : j < D)
    (fi : P i ≠ 0) (fj : P j ≠ 0) (low : ∀ b, 0 < b → b < i → P b = 0)
    (high : ∀ b, j < b → b < D → P b = 0) :
    count P (2*D+1) ≠ 4 := by
  intro total
  have e0 : 0 < cost P 0 := cost_pos (by rw [sq_zero]; exact Int.mul_ne_zero h0 h0)
  have e1 : 0 < cost P i := cost_pos (by
    rw [sq_first hi low]
    exact Int.mul_ne_zero (by decide) (Int.mul_ne_zero h0 fi))
  have e2 : 0 < cost P (D+j) := cost_pos (by
    rw [sq_last hd hj high]
    exact Int.mul_ne_zero (by decide) (Int.mul_ne_zero fj hd.1))
  have e3 : 0 < cost P (2*D) := cost_pos (by rw [sq_top hd]; exact Int.mul_ne_zero hd.1 hd.1)
  have := count_step (P:=P) hi
  have := count_step (P:=P) (show i < 2*i by omega)
  have := count_step (P:=P) (show 2*i < D+j by omega)
  have := count_step (P:=P) (show D+j < 2*D by omega)
  rw [count] at total
  have one : cost P i = 1 := by omega
  have miss : cost P (2*i) = 0 := by omega
  simp only [cost,weight_zero_iff,Int.natAbs_eq_zero] at miss
  obtain ⟨z,hz⟩ := sq_diagonal miss
  apply four_cost one
  apply (Int.natAbs_dvd_natAbs (a:=4) (b:=sq P i)).mpr
  rw [sq_first hi low,hz]
  exact ⟨P 0*z,by grind⟩

private theorem flat_count (P : Nat → Int) (a b : Nat) (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → sq P i = 0) : count P b = count P a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    rw [this]
  | succ b ih =>
    by_cases he : a=b+1
    · rw [he]
    rw [count, ih (by omega) (fun i hi hj => h i hi (by omega))]
    simp [cost, h b (by omega) (by omega), weight_zero]

theorem no_interior {P : Nat → Int} {D : Nat} (hD : 0 < D)
    (h0 : P 0 ≠ 0) (hd : degree P D) (h : ∀ b, 0 < b → b < D → P b = 0) :
    count P (2*D+1) ≠ 4 := by
  have vanish : ∀ k, 0 < k → k < 2*D → k ≠ D → sq P k = 0 := by
    intro k hk hk' hne
    have hh := cross_zero P k ((k+1)/2) (by
      intro i hi
      by_cases hi0 : i=0
      · by_cases hlt : k < D
        · exact Or.inr (h (k-i) (by omega) (by omega))
        · exact Or.inr (hd.2 (k-i) (by omega))
      · exact Or.inl (h i (by omega) (by omega)))
    rw [sq,hh]
    split
    · rw [h (k/2) (by omega) (by omega)]
      simp
    · simp
  have l := flat_count P 1 D (by omega) (fun i hi hi' => vanish i (by omega) (by omega) (by omega))
  have r := flat_count P (D+1) (2*D) (by omega)
    (fun i hi hi' => vanish i (by omega) (by omega) (by omega))
  rw [count,r,count,l,count]
  simp only [count, Nat.zero_add, cost, sq_zero, sq_first hD h, sq_top hd, Int.natAbs_mul]
  exact binomial (by simpa using h0) (by simpa using hd.1)

private theorem minimum (p : Nat → Prop) (h : ∃ a, p a) :
    ∃ a, p a ∧ ∀ b, b < a → ¬ p b := by
  classical
  obtain ⟨a,ha⟩ := h
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases he : ∃ b, b<a ∧ p b
    · obtain ⟨b,hb,hp⟩ := he
      exact ih b hb hp
    · exact ⟨a,ha,fun b hb hp => he ⟨b,hb,hp⟩⟩

/-- No nonconstant integral polynomial with nonzero constant coefficient
    has a square of total ternary weight four. Negative coefficients are allowed.
    We even allow negative coefficients of the square and count absolute values. -/
theorem polynomial_obstruction (P : Nat → Int) (D : Nat) (hD : 0 < D)
    (h0 : P 0 ≠ 0) (hd : degree P D) : count P (2*D+1) ≠ 4 := by
  classical
  by_cases he : ∃ i, 0 < i ∧ i < D ∧ P i ≠ 0
  · obtain ⟨i,⟨hi,hiD,fi⟩,lo⟩ := minimum _ he
    obtain ⟨r,⟨hr,hrD,fj⟩,up⟩ := minimum
      (fun r => 0 < r ∧ r < D ∧ P (D-r) ≠ 0) ⟨D-i,by omega,by omega,by rwa [show D-(D-i)=i by omega]⟩
    have hij : i ≤ D-r := by
      by_cases hh : D-r < i
      · exact False.elim (lo _ hh ⟨by omega,by omega,fj⟩)
      · omega
    apply interior h0 hd hi hij (by omega) fi fj
    · intro b hb hbi
      by_cases hh : P b = 0
      · exact hh
      · exact False.elim (lo b hbi ⟨hb,by omega,hh⟩)
    · intro b hb hbD
      by_cases hh : P b = 0
      · exact hh
      · exact False.elim (up (D-b) (by omega)
          ⟨by omega,by omega,by rwa [show D-(D-b)=b by omega]⟩)
  · apply no_interior hD h0 hd
    intro b hb hbD
    by_cases hh : P b = 0
    · exact hh
    · exact False.elim (he ⟨b,hb,hbD,hh⟩)

#print axioms polynomial_obstruction
end TernarySquares
