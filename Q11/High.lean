/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.
-/
import Q11.Equation

/-!
# Approximation from the two leading digits

When the first gap is small and the other gaps are bounded by the gap
window, the two leading terms approximate the root very closely. We
remove denominators by a power of three and keep the error nonzero.
-/

namespace Q11

lemma Quad.mod3 {Y a b c x u v : ℕ} (h : Quad Y a b c x u v) : Y % 3 ≠ 0 := by
  have hx := h.hx
  have hu := h.hu
  have hv := h.hv
  have h₁ := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 3 (show x ≠ 0 by omega))
  have h₂ := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 3 (show u ≠ 0 by omega))
  have h₃ := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 3 (show v ≠ 0 by omega))
  intro hY
  have ht := congrArg (· % 3) h.eq
  rw [Nat.pow_mod, hY] at ht
  rw [Nat.add_mod _ (c*3^v), Nat.add_mod _ (b*3^u), Nat.add_mod _ (a*3^x),
    Nat.mul_mod a, Nat.mul_mod b, Nat.mul_mod c,
    h₁, h₂, h₃] at ht
  norm_num at ht

lemma low_part_le {a x : ℕ} (ha : a = 1 ∨ a = 2) :
    1 + a * 3^x ≤ 3^(x+1) := by
  have hp : 0 < 3^x := by positivity
  rw [pow_succ]
  rcases ha with rfl | rfl <;> omega

lemma Quad.bound {Y a b c x u v : ℕ} (h : Quad Y a b c x u v) :
    Y ≤ 3^(v/2+1) := by
  have h₁ := (low_part_le h.ha).trans (Nat.pow_le_pow_right (by decide) h.hu)
  have h₂ : 1 + a * 3^x + b * 3^u ≤ 3^(u+1) := by
    rw [pow_succ]
    rcases h.hb with rfl | rfl <;> omega
  have h₃ := h₂.trans (Nat.pow_le_pow_right (by decide) h.hv)
  apply (pow_le_pow_iff_left₀ (Nat.zero_le Y) (Nat.zero_le _) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [h.eq, ← pow_mul]
  apply le_trans _ (Nat.pow_le_pow_right (by decide) (show v+1 ≤ (v/2+1)*2 by omega))
  rw [pow_succ]
  rcases h.hc with rfl | rfl <;> omega

private lemma no_match {a b c x i j : ℕ} (ha : a = 1 ∨ a = 2)
    (hb : b = 1 ∨ b = 2) (hc : c = 1 ∨ c = 2) (hx : 0 < x) :
    4*c*(1+a*3^x)*3^i ≠ b^2 * 3^j := by
  have hL : 4 < 4*c*(1+a*3^x) := by
    have hp : 0 < 3^x := by positivity
    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> omega
  have hs : b^2 ≤ 4 := by rcases hb with rfl | rfl <;> decide
  intro he
  rcases le_or_gt j i with hij | hij
  · have hlo := mul_lt_mul_of_pos_right (hs.trans_lt hL) (by positivity : 0 < 3^j)
    have hhi := Nat.mul_le_mul_left (4*c*(1+a*3^x)) (Nat.pow_le_pow_right (n := 3) (by decide) hij)
    exact (hlo.trans_le hhi).ne he.symm
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1+i ≤ j by omega)
    rw [hk, show 1+i+k = (1+k)+i by omega, pow_add, ← mul_assoc] at he
    have he' := Nat.mul_right_cancel (by positivity : 0 < 3^i) he
    have hdiv : 3 ∣ 4*c*(1+a*3^x) := by
      rw [he']
      exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
    have ht := Nat.dvd_iff_mod_eq_zero.mp hdiv
    have hmod := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 3 hx.ne')
    rw [Nat.mul_mod, Nat.add_mod, Nat.mul_mod a, hmod] at ht
    rcases hc with rfl | rfl <;> norm_num at ht

noncomputable section

def lead (c ρ : ℕ) : ℝ := Real.sqrt (c * (3 : ℝ)^ρ)
def corr (b c ρ : ℕ) : ℝ := b / (2 * lead c ρ)

theorem lead_alg (c ρ : ℕ) : IsAlgebraic ℚ (lead c ρ) := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [lead, Real.sq_sqrt (by positivity)]
  exact (isAlgebraic_natCast c).mul ((show IsAlgebraic ℚ (3 : ℝ) by
    exact_mod_cast (isAlgebraic_natCast (R := ℚ) (A := ℝ) 3)).pow ρ)

theorem corr_alg (b c ρ : ℕ) : IsAlgebraic ℚ (corr b c ρ) := by
  rw [corr, div_eq_mul_inv]
  have htwo : IsAlgebraic ℚ (2 : ℝ) := by
    exact_mod_cast (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2)
  exact (isAlgebraic_natCast b).mul (htwo.mul (lead_alg c ρ)).inv

private lemma lead_bounds {b c : ℕ} (ρ : ℕ) (hb : b = 1 ∨ b = 2)
    (hc : c = 1 ∨ c = 2) :
    1 ≤ lead c ρ ∧ 0 ≤ corr b c ρ ∧ corr b c ρ ≤ 1 ∧
    (lead c ρ)^2 = c * (3 : ℝ)^ρ ∧ 2 * lead c ρ * corr b c ρ = b := by
  have hone : 1 ≤ lead c ρ := by
    rw [lead, Real.one_le_sqrt]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ c by omega))
      (one_le_pow₀ (by norm_num))
  have hp : 0 < 2 * lead c ρ := by linarith
  have hble : (b : ℝ) ≤ 2 := by exact_mod_cast (show b ≤ 2 by omega)
  refine ⟨hone, div_nonneg (by positivity) hp.le, (div_le_iff₀ hp).mpr (by linarith), ?_, ?_⟩
  · exact Real.sq_sqrt (by positivity)
  · exact mul_div_cancel₀ _ hp.ne'

/-- The first two terms of the square-root expansion have a strictly
positive absolute error, bounded in terms of its two discarded terms. -/
private lemma analytic_estimate {W D Z α β E R : ℝ} (hw : 0 ≤ W) (hd : 0 < D)
    (hz : 0 ≤ Z) (ha : 1 ≤ α) (hb : 0 ≤ β) (hb' : β ≤ 1) (he : 0 ≤ E)
    (hr : 0 < R) (heq : W^2 = α^2 * D^2 + 2 * α * β * D * Z + E)
    (hne : E ≠ β^2 * Z^2) (herr : E*R*3 ≤ D) (hzr : Z^2*R*3 ≤ D) :
    0 < |W - α*D - β*Z| ∧ |W - α*D - β*Z| * R ≤ 1 := by
  have hid : (W - α*D - β*Z) * (W + α*D + β*Z) = E - β^2 * Z^2 := by
    linear_combination heq
  have hsum : D ≤ W + α * D + β * Z := by
    linarith [mul_le_mul_of_nonneg_right ha hd.le, mul_nonneg hb hz]
  have hne' : W - α*D - β*Z ≠ 0 := by
    intro ht
    rw [ht, zero_mul] at hid
    exact hne (sub_eq_zero.mp hid.symm)
  refine ⟨abs_pos.mpr hne', ?_⟩
  apply (mul_le_mul_iff_left₀ hd).mp
  have hβ : β^2 ≤ 1 := by nlinarith
  calc |W - α*D - β*Z| * R * D
      = |W - α*D - β*Z| * D * R := by ring
    _ ≤ |W - α*D - β*Z| * |W + α*D + β*Z| * R := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hsum.trans (le_abs_self _)) (abs_nonneg _)) hr.le
    _ = |E - β^2 * Z^2| * R := by rw [← abs_mul, hid]
    _ ≤ (E + Z^2) * R := by
      apply mul_le_mul_of_nonneg_right _ hr.le
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg he, abs_of_nonneg (by positivity : 0 ≤ β^2 * Z^2)]
      exact add_le_add (by rfl) (mul_le_of_le_one_left (sq_nonneg Z) hβ)
    _ ≤ 1 * D := by linarith

private lemma scaled {Y a b c x u v m j n ρ : ℕ} (h : Quad Y a b c x u v)
    (hj : ρ + j*2 = v + 2*m) (hn : j+n = u + 2*m) :
    ((Y:ℝ) * 3^m)^2 = (lead c ρ)^2 * ((3:ℝ)^j)^2 +
      2 * lead c ρ * corr b c ρ * 3^j * 3^n + (1+a*(3:ℝ)^x)*3^(2*m) := by
  obtain ⟨_, _, _, hs, hb⟩ := lead_bounds ρ h.hb h.hc
  have hY : (Y:ℝ)^2 = 1 + a*(3:ℝ)^x + b*3^u + c*3^v := by exact_mod_cast h.eq
  rw [hs, hb, mul_pow, hY, ← pow_mul, mul_comm m 2, ← pow_mul, mul_assoc (c:ℝ),
    ← pow_add, hj, mul_assoc (b:ℝ), ← pow_add, hn, pow_add, pow_add]
  ring

private lemma unequal {a b c x m n ρ : ℕ} (ha : a = 1 ∨ a = 2)
    (hb : b = 1 ∨ b = 2) (hc : c = 1 ∨ c = 2) (hx : 0 < x) :
    (1+a*(3:ℝ)^x)*3^(2*m) ≠ (corr b c ρ)^2 * ((3:ℝ)^n)^2 := by
  obtain ⟨_, _, _, hs, he⟩ := lead_bounds ρ hb hc
  intro ht
  have hbad : 4*(c:ℝ)*(1+a*3^x)*3^(ρ+2*m) = (b:ℝ)^2 * 3^(2*n) := by
    calc 4*(c:ℝ)*(1+a*3^x)*3^(ρ+2*m)
        = 4*(lead c ρ)^2 * ((1+a*(3:ℝ)^x)*3^(2*m)) := by rw [hs, pow_add]; ring
      _ = (2 * lead c ρ * corr b c ρ)^2 * ((3:ℝ)^n)^2 := by rw [ht]; ring
      _ = _ := by rw [he, ← pow_mul, mul_comm n 2]
  apply no_match (i := ρ+2*m) (j := 2*n) ha hb hc hx
  exact_mod_cast hbad

private lemma height_error {F H R : ℝ} (m : ℕ) (hf : 0 ≤ F) (hh : 0 < H)
    (hr : 0 < R) (he : F * R ≤ 1) (hH : H ≤ R^100) :
    F ≤ (3:ℝ)^m * H ^ (-(1/100 : ℝ)) := by
  have he' : H ^ (1/100 : ℝ) ≤ R := by
    apply (Real.rpow_le_rpow hh.le hH (by norm_num : (0:ℝ) ≤ 1/100)).trans
    rw [← Real.rpow_natCast_mul hr.le]
    norm_num
  have hp := Real.rpow_pos_of_pos hh (1/100:ℝ)
  rw [Real.rpow_neg hh.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ hp).mpr
  exact (mul_le_mul_of_nonneg_left he' hf).trans (he.trans (one_le_pow₀ (by norm_num)))

private lemma high_estimate {Y a b c x u v m j n ρ t : ℕ} (h : Quad Y a b c x u v)
    (hj : ρ + j*2 = v + 2*m) (hn : j+n = u + 2*m)
    (hl : x+1+2*m+t+1 ≤ j) (hz : n*2+t+1 ≤ j) :
    0 < |(Y:ℝ)*3^m - lead c ρ*3^j - corr b c ρ*3^n| ∧
    |(Y:ℝ)*3^m - lead c ρ*3^j - corr b c ρ*3^n| * (3:ℝ)^t ≤ 1 := by
  obtain ⟨ha, hb, hb', _, _⟩ := lead_bounds ρ h.hb h.hc
  apply analytic_estimate (E := (1+a*(3:ℝ)^x)*3^(2*m)) (by positivity)
    (by positivity) (by positivity) ha hb hb' (by positivity) (by positivity)
    (scaled h hj hn) (unequal h.ha h.hb h.hc h.hx)
  · calc (1+a*(3:ℝ)^x)*3^(2*m)*3^t*3
        ≤ (3:ℝ)^(x+1)*3^(2*m)*3^t*3 := by
          have hlow : 1 + (a:ℝ)*3^x ≤ 3^(x+1) := by exact_mod_cast low_part_le h.ha
          gcongr
      _ = (3:ℝ)^(x+1+2*m+t+1) := by rw [← pow_add, ← pow_add, ← pow_succ]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hl
  · rw [← pow_mul, ← pow_add, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hz

/-- The upper expansion yields a primitive approximation, with large separation
between the second and third coordinates. The lower bound excludes equality. -/
theorem high_approx {Y a b c x u v : ℕ} (h : Quad Y a b c x u v) (hv : 10000 ≤ v)
    (h₂ : 49*v ≤ 100*u) (h₃ : 100*(u-x) ≤ 51*v) (hx : 5*x < v) :
    ∃ m j n : ℕ, (m = 0 ∨ n = 0) ∧ v/50+n ≤ j ∧
    0 < |(Y:ℝ)*3^m - lead c (v%2)*3^j - corr b c (v%2)*3^n| ∧
    |(Y:ℝ)*3^m - lead c (v%2)*3^j - corr b c (v%2)*3^n| * (3:ℝ)^(v/50) ≤ 1 ∧
    |(Y:ℝ)*3^m - lead c (v%2)*3^j - corr b c (v%2)*3^n| ≤
      (3:ℝ)^m * (max ((Y:ℝ)*3^m) (max ((3:ℝ)^j) (3^n))) ^ (-(1/100:ℝ)) := by
  let k := v / 2
  let m := k - u
  let j := k + m
  let n := u + m - k
  let t := v / 50
  have hj : v%2 + j*2 = v + 2*m := by omega
  have hn : j+n = u + 2*m := by omega
  have hl : x+1+2*m+t+1 ≤ j := by omega
  have hz : n*2+t+1 ≤ j := by omega
  obtain ⟨hpos, herr⟩ := high_estimate h hj hn hl hz
  refine ⟨m, j, n, by omega, by omega, hpos, herr, ?_⟩
  let H := max ((Y:ℝ)*3^m) (max ((3:ℝ)^j) (3^n))
  have hH : 0 < H := by unfold H; positivity
  apply height_error m hpos.le hH (by positivity) herr
  rw [← pow_mul]
  have hY : (Y:ℝ) ≤ 3^(v/2+1) := by exact_mod_cast h.bound
  apply max_le
  · apply (mul_le_mul_of_nonneg_right hY (by positivity : 0 ≤ (3:ℝ)^m)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · exact max_le (pow_le_pow_right₀ (by norm_num) (by omega))
      (pow_le_pow_right₀ (by norm_num) (by omega))

#print axioms high_approx

end
end Q11
