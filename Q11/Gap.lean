/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.
-/
import Q11.Equation
import Theorems.Abc

open UniqueFactorizationMonoid

namespace Q11

/-- Raising the rational abc inequality to power 200 clears its real exponent. -/
private def NaturalBound (M : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    c ^ 200 ≤ 3 ^ M * radical (a * b * c) ^ 201

set_option maxRecDepth 4096 in
private theorem natural_bound
    (abc : ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      c ≤ K * (radical (a * b * c) : ℕ) ^ (1 + (1 / 200 : ℝ))) :
    ∃ M : ℕ, NaturalBound M := by
  obtain ⟨K, hK⟩ := abc
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (K ^ 200) (by norm_num : (1 : ℝ) < 3)
  refine ⟨M, ?_⟩
  intro a b c ha hb hab hc
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) (hK a b c ha hb hab hc) 200
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
      show (1 + (1 / 200 : ℝ)) * (↑(200 : ℕ) : ℝ) = (↑(201 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at hp
  have h := hp.trans (mul_le_mul_of_nonneg_right hM.le (by positivity))
  exact_mod_cast h

/-- Cut a square across a digit gap. The gcd removed when applying abc is
    absorbed by the low digit block, and only the base survives from 3^e. -/
private theorem square_bound {M : ℕ} (hM : NaturalBound M)
    {Y L H e : ℕ} (hL : 0 < L) (hH : 0 < H) (hY : Y^2 = L + 3^e * H) :
    (Y^2)^199 ≤ 3^(2*M) * (3*L*H)^402 := by
  let R := 3^e * H
  have hR : 0 < R := by unfold R; positivity
  have hy : 0 < Y := Nat.pos_of_ne_zero fun hz => by
    rw [hz] at hY
    simp at hY
    omega
  let G := L.gcd R
  let A := L / G
  let B := R / G
  let C := A + B
  have hg : 0 < G := Nat.gcd_pos_of_pos_left R hL
  have gl : G ∣ L := Nat.gcd_dvd_left L R
  have gr : G ∣ R := Nat.gcd_dvd_right L R
  have ga : G * A = L := Nat.mul_div_cancel' gl
  have gb : G * B = R := Nat.mul_div_cancel' gr
  have gc : G * C = Y^2 := by
    change G * (A+B) = Y^2
    rw [mul_add, ga, gb]
    exact hY.symm
  have ha : 0 < A := Nat.div_pos (Nat.le_of_dvd hL gl) hg
  have hb : 0 < B := Nat.div_pos (Nat.le_of_dvd hR gr) hg
  have hp := hM A B C ha hb (Nat.coprime_div_gcd_div_gcd hg) rfl
  have br : radical B ∣ 3 * H := by
    have hr : radical B ∣ radical R := radical_dvd_radical (Nat.div_dvd_of_dvd gr) hR.ne'
    exact hr.trans (radical_mul_dvd.trans
      (Nat.mul_dvd_mul (radical_pow_dvd.trans radical_dvd_self) radical_dvd_self))
  have cr : radical C ∣ Y := by
    have hcy : C ∣ Y^2 := ⟨G, by rw [mul_comm, gc]⟩
    exact (radical_dvd_radical hcy (by positivity)).trans (radical_pow_dvd.trans radical_dvd_self)
  have hr : radical (A * B * C) ∣ A * (3*H) * Y :=
    radical_mul_dvd.trans (Nat.mul_dvd_mul
      (radical_mul_dvd.trans (Nat.mul_dvd_mul radical_dvd_self br)) cr)
  have hr' : G * radical (A*B*C) ≤ 3*L*H*Y := by
    calc
      _ ≤ G * (A * (3*H) * Y) := Nat.mul_le_mul_left G (Nat.le_of_dvd (by positivity) hr)
      _ = 3 * (G*A) * H * Y := by ac_rfl
      _ = _ := by rw [ga]
  have hmul : Y^201 * Y^199 ≤ Y^201 * (3^M * (3*L*H)^201) := by
    calc
      _ = (Y^2)^200 := by rw [← pow_add, ← pow_mul]
      _ = G^200 * C^200 := by rw [← gc, mul_pow]
      _ ≤ G^201 * (3^M * radical (A*B*C)^201) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hg (by decide)) hp
      _ = 3^M * (G * radical (A*B*C))^201 := by rw [mul_pow G _, mul_left_comm]
      _ ≤ 3^M * (3*L*H*Y)^201 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr' _)
      _ = _ := by rw [mul_pow (3*L*H) Y, ← mul_assoc, mul_comm _ (Y^201)]
  have hc := Nat.le_of_mul_le_mul_left hmul (pow_pos hy _)
  calc
    (Y^2)^199 = (Y^199)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 199]
    _ ≤ (3^M * (3*L*H)^201)^2 := Nat.pow_le_pow_left hc _
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm M 2]

set_option exponentiation.threshold 512 in
/-- Every gap between successive nonzero positions costs at most 51% of v. -/
private theorem gap_bound {M : ℕ} (hM : NaturalBound M)
    {Y L H e l v : ℕ} (hN : 2*M + 2010 ≤ v) (hev : e ≤ v)
    (hy : 3^v ≤ Y^2) (hL : 0 < L) (hH : 0 < H)
    (hl : L ≤ 3^(l+2)) (hh : H ≤ 3^(v-e+2))
    (hY : Y^2 = L + 3^e * H) :
    100 * e ≤ 100 * l + 51 * v := by
  have hb : 3*L*H ≤ 3^(1+(l+2)+(v-e+2)) := by
    rw [pow_add, pow_add _ 1, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) hh
  have hbig : 3^(v*199) ≤ 3^(2*M+(1+(l+2)+(v-e+2))*402) := by
    rw [pow_mul, pow_add, pow_mul _ (1+(l+2)+(v-e+2))]
    exact (Nat.pow_le_pow_left hy _).trans ((square_bound hM hL hH hY).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 402)))
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < (3 : ℕ))).mp hbig
  omega

private theorem digit_estimate {a i n : ℕ} (ha : a = 1 ∨ a = 2) (hi : i ≤ n) :
    a * 3^i ≤ 2 * 3^n :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hi)

private theorem extract {a e j : ℕ} (he : e ≤ j) :
    3^e * (a * 3^(j-e)) = a * 3^j := by
  rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le he]

/-- Every gap in a sufficiently long four-digit square fits into 51% of the
    top exponent. The three cuts use the same constant from abc. -/
theorem gap_window_of_abc
    (abc : ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      c ≤ K * (radical (a * b * c) : ℕ) ^ (1 + (1 / 200 : ℝ))) :
    ∃ N : ℕ, ∀ {Y a b c x u v : ℕ}, Quad Y a b c x u v → N ≤ v →
      100*x ≤ 51*v ∧ 49*v ≤ 100*u ∧ 100*(u-x) ≤ 51*v := by
  obtain ⟨M, hM⟩ := natural_bound abc
  refine ⟨2*M + 2010, ?_⟩
  intro Y a b c x u v h hN
  obtain ⟨ha, hb, hc, hx, hu, hv, hY⟩ := h
  have ha' : 0 < a := by omega
  have hb' : 0 < b := by omega
  have hc' : 0 < c := by omega
  have lower : 3^v ≤ Y^2 := by
    have := Nat.mul_le_mul_right (3^v) (show 1 ≤ c from hc')
    rw [one_mul] at this
    omega
  have left : 100*x ≤ 100*0 + 51*v := by
    apply gap_bound hM (Y := Y) (L := 1) (H := a + b * 3^(u-x) + c * 3^(v-x))
      hN (by omega) lower (by decide) (by positivity) (by decide)
    · have h1 := Nat.one_le_pow (v-x) 3 (by decide)
      have h2 := digit_estimate (n := v-x) (i := u-x) hb (by omega)
      have h3 := digit_estimate (n := v-x) hc le_rfl
      rw [pow_add]
      norm_num
      omega
    · rw [mul_add, mul_add, extract (by omega : x ≤ u), extract (by omega : x ≤ v),
          mul_comm (3^x) a]
      omega
  have right : 100*v ≤ 100*u + 51*v := by
    apply gap_bound hM (Y := Y) (L := 1 + a * 3^x + b * 3^u) (H := c)
      hN le_rfl lower (by positivity) hc'
    · have h1 := Nat.one_le_pow u 3 (by decide)
      have h2 := digit_estimate (n := u) (i := x) ha hu.le
      have h3 := digit_estimate (n := u) hb le_rfl
      rw [pow_add]
      norm_num
      omega
    · rw [Nat.sub_self]
      norm_num
      omega
    · rw [mul_comm (3^v) c]
      exact hY
  have middle : 100*u ≤ 100*x + 51*v := by
    apply gap_bound hM (Y := Y) (L := 1 + a * 3^x) (H := b + c * 3^(v-u))
      hN hv.le lower (by positivity) (by positivity)
    · have h1 := Nat.one_le_pow x 3 (by decide)
      have h2 := digit_estimate (n := x) ha le_rfl
      rw [pow_add]
      norm_num
      omega
    · have h1 := Nat.one_le_pow (v-u) 3 (by decide)
      have h2 := digit_estimate (n := v-u) hc le_rfl
      rw [pow_add]
      norm_num
      omega
    · rw [mul_add, extract hv.le, mul_comm (3^u) b]
      omega
  omega

/-- The gap window for ternary squares, using the proved rational abc
    inequality from the pinned Sernau development at ε = 1/200. -/
theorem gap_window :
    ∃ N : ℕ, ∀ {Y a b c x u v : ℕ}, Quad Y a b c x u v → N ≤ v →
      100*x ≤ 51*v ∧ 49*v ≤ 100*u ∧ 100*(u-x) ≤ 51*v :=
  gap_window_of_abc (Theorems.abc (ε := 1/200) (by norm_num))

end Q11
