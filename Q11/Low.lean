/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.
-/
import Q11.Equation

namespace Q11

namespace Low

private lemma vanish {m z : ℤ} (hdiv : m ∣ z) (lo : -m < z) (hi : z < m) : z = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
  omega

private lemma same_order {p q t : ℕ} {a b : ℤ}
    (ha : ¬ (3 : ℤ) ∣ a) (hb : ¬ (3 : ℤ) ∣ b)
    (ht : p < t ∨ q < t)
    (hd : (3 : ℤ)^t ∣ a * 3^p + b * 3^q) : p = q := by
  rcases lt_trichotomy p q with hp | hp | hp
  · have hh := (pow_dvd_pow (3 : ℤ) (show p+1 ≤ t by omega)).trans hd
    have hh' := (dvd_add_left (dvd_mul_of_dvd_right
      (pow_dvd_pow (3 : ℤ) (show p+1 ≤ q by omega)) b)).mp hh
    rw [pow_succ, mul_comm a] at hh'
    exact False.elim (ha (Int.dvd_of_mul_dvd_mul_left (by positivity) hh'))
  · exact hp
  · have hh := (pow_dvd_pow (3 : ℤ) (show q+1 ≤ t by omega)).trans hd
    have hh' := (dvd_add_right (dvd_mul_of_dvd_right
      (pow_dvd_pow (3 : ℤ) (show q+1 ≤ p by omega)) a)).mp hh
    rw [pow_succ, mul_comm b] at hh'
    exact False.elim (hb (Int.dvd_of_mul_dvd_mul_left (by positivity) hh'))

private lemma cancel_pair {p q t : ℕ} {a b : ℤ}
    (ha : ¬ (3 : ℤ) ∣ a) (hb : ¬ (3 : ℤ) ∣ b)
    (ht : p+5 ≤ t ∨ q+5 ≤ t)
    (lo : -243 < a+b) (hi : a+b < 243)
    (hd : (3 : ℤ)^t ∣ a * 3^p + b * 3^q) : p = q ∧ a+b = 0 := by
  have he := same_order ha hb (by omega) hd
  refine ⟨he, ?_⟩
  subst q
  have hh := (pow_dvd_pow (3 : ℤ) (show p+5 ≤ t by omega)).trans hd
  rw [pow_add, ←add_mul, mul_comm (a+b)] at hh
  exact vanish (Int.dvd_of_mul_dvd_mul_left (by positivity) hh)
    (by norm_num; exact lo) (by norm_num; exact hi)

private lemma cutoff {v x u : ℕ} (hv : 10000 ≤ v) (hx : 100*x ≤ 51*v) :
    ∃ d : ℕ, v+2 ≤ d*2 ∧ x ≤ d ∧ 100*(d+10) ≤ 52*v ∧
      (u ≤ d ∨ d+10 ≤ u) ∧ (x*2 ≤ d ∨ d+10 ≤ x*2) := by
  let m := 51*v/100 + 1
  by_cases h : (u ≤ m ∨ m+10 ≤ u) ∧ (x*2 ≤ m ∨ m+10 ≤ x*2)
  · exact ⟨m, by omega, by omega, by omega, h⟩
  by_cases h' : (u ≤ m+10 ∨ m+20 ≤ u) ∧ (x*2 ≤ m+10 ∨ m+20 ≤ x*2)
  · exact ⟨m+10, by omega, by omega, by omega, by omega⟩
  exact ⟨m+20, by omega, by omega, by omega, by omega⟩

private lemma pow3_mono {i j : ℕ} (h : i ≤ j) : (3 : ℤ)^i ≤ 3^j :=
  pow_le_pow_right₀ (by norm_num) h

private lemma digit_bounds {a : ℤ} (ha : a = 1 ∨ a = 2) (x : ℕ) :
    (3 : ℤ)^x ≤ a * 3^x ∧ a * 3^x ≤ 2 * 3^x := by
  have hp : (0 : ℤ) < 3^x := by positivity
  rcases ha with rfl | rfl <;> omega

private lemma root_small {Y A B C : ℤ} {v d : ℕ}
    (hY : 0 ≤ Y) (eq : Y^2 = 1+A+B+C)
    (ha : A ≤ 2 * 3^v) (hb : B ≤ 2 * 3^v) (hc : C ≤ 2 * 3^v)
    (hv : v+2 ≤ d*2) : Y < 3^d := by
  apply (sq_lt_sq₀ hY (by positivity : (0 : ℤ) ≤ 3^d)).mp
  have hh := pow3_mono hv
  rw [pow_add, pow_mul] at hh
  have hp : (0 : ℤ) < 3^v := by positivity
  linarith

private lemma square_close {Y P : ℤ} {d : ℕ}
    (hY0 : 0 ≤ Y) (hY : Y < 3^d)
    (hP0 : -20*3^d ≤ P) (hP : P ≤ 30*3^d)
    (hu : ¬ (3 : ℤ) ∣ P) (hd : (3 : ℤ)^(d+10) ∣ P^2-(8*Y)^2) :
    P^2 = (8*Y)^2 := by
  have hp : Prime (3 : ℤ) := by norm_num
  have hmag : (3 : ℤ)^(d+10) = 59049*3^d := by rw [pow_add]; ring
  have hpos : (0 : ℤ) < 3^d := by positivity
  rw [sq_sub_sq] at hd
  by_cases hk : (3 : ℤ) ∣ P + 8*Y
  · have hn : ¬ (3 : ℤ) ∣ P - 8*Y := by omega
    have he := vanish (hp.pow_dvd_of_dvd_mul_right _ hn hd) (by omega) (by omega)
    rw [show P = -(8*Y) by omega, neg_sq]
  · have he := vanish (hp.pow_dvd_of_dvd_mul_left _ hk hd) (by omega) (by omega)
    rw [show P = 8*Y by omega]

private lemma full_approximation {Y a b c : ℤ} {x u v t : ℕ}
    (eq : Y^2 = 1 + a * 3^x + b * 3^u + c * 3^v)
    (ht1 : t ≤ x*3) (ht2 : t ≤ x+u) (ht3 : t ≤ u*2) (ht4 : t ≤ v) :
    (3 : ℤ)^t ∣ (8 + 4*(a*3^x) + 4*(b*3^u) - (a*3^x)^2)^2 - (8*Y)^2 := by
  let A := a * 3^x
  let B := b * 3^u
  let C := c * 3^v
  have ha : (3 : ℤ)^t ∣ A^3 := by
    have hh := pow_dvd_pow (3 : ℤ) ht1
    rw [pow_mul] at hh
    dsimp [A]
    rw [mul_pow]
    exact dvd_mul_of_dvd_right hh _
  have hb : (3 : ℤ)^t ∣ B^2 := by
    have hh := pow_dvd_pow (3 : ℤ) ht3
    rw [pow_mul] at hh
    dsimp [B]
    rw [mul_pow]
    exact dvd_mul_of_dvd_right hh _
  have hab : (3 : ℤ)^t ∣ A*B := by
    have hh := pow_dvd_pow (3 : ℤ) ht2
    rw [pow_add] at hh
    rw [show A*B = (a*b)*(3^x*3^u) by dsimp [A,B]; ring]
    exact dvd_mul_of_dvd_right hh _
  have hc : (3 : ℤ)^t ∣ C := dvd_mul_of_dvd_right (pow_dvd_pow _ ht4) _
  change (3 : ℤ)^t ∣ (8+4*A+4*B-A^2)^2 - (8*Y)^2
  change Y^2 = 1+A+B+C at eq
  rw [show (8+4*A+4*B-A^2)^2 - (8*Y)^2 =
       (A-8)*A^3 + (32-8*A)*(A*B) + 16*B^2 - 64*C by rw [mul_pow (8 : ℤ) Y, eq]; ring]
  exact dvd_sub (dvd_add (dvd_add (dvd_mul_of_dvd_right ha _)
    (dvd_mul_of_dvd_right hab _)) (dvd_mul_of_dvd_right hb _)) (dvd_mul_of_dvd_right hc _)

private lemma simplify_approximation {Y A B P : ℤ} {d : ℕ}
    (hY0 : 0 ≤ Y) (hY : Y < 3^d)
    (hP0 : -20*3^d ≤ P) (hP : P ≤ 30*3^d)
    (ha : (3 : ℤ) ∣ A) (hb : (3 : ℤ) ∣ B)
    (hfull : (3 : ℤ)^(d+10) ∣ (8+4*A+4*B-A^2)^2 - (8*Y)^2)
    (hdiff : (3 : ℤ)^(d+10) ∣ (8+4*A+4*B-A^2) - P) :
    P^2 = (8*Y)^2 := by
  have hc := (pow_dvd_pow (3 : ℤ) (show 1 ≤ d+10 by omega)).trans hdiff
  rw [pow_one] at hc
  have ha2 : (3 : ℤ) ∣ A^2 := by rw [sq]; exact dvd_mul_of_dvd_left ha _
  apply square_close hY0 hY hP0 hP (by omega)
  have he : (3 : ℤ)^(d+10) ∣ (8+4*A+4*B-A^2)^2 - P^2 := by
    rw [sq_sub_sq]
    exact dvd_mul_of_dvd_right hdiff _
  simpa only [sub_sub_sub_cancel_left] using dvd_sub hfull he

private lemma unit_a {a : ℤ} (ha : a = 1 ∨ a = 2) : ¬ (3 : ℤ) ∣ a^2 := by
  rcases ha with rfl | rfl <;> norm_num

private lemma neither {a b c : ℤ} {x u v : ℕ}
    (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) (hc : c = 1 ∨ c = 2) (hu : u < v)
    (he : (a*3^x)^2 = 4*(b*3^u + c*3^v)) : False := by
  have hd : (3 : ℤ)^v ∣ a^2 * 3^(x*2) + (-4*b) * 3^u := by
    rw [pow_mul, ←mul_pow, he]
    exact ⟨4*c, by ring⟩
  have hov := same_order (unit_a ha) (by omega) (Or.inr hu) hd
  rw [mul_pow, ←pow_mul, hov] at he
  have hv : (0 : ℤ) < 3^v := by positivity
  have hu' : (0 : ℤ) < 3^u := by positivity
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    norm_num at he <;> omega

private lemma only_b {a b c : ℤ} {x u v : ℕ}
    (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) (hc : c = 1 ∨ c = 2) (hxu : x < u)
    (he : (a*3^x + b*3^u)^2 = 4*(c*3^v)) : False := by
  have hd : (3 : ℤ)^(x+u) ∣ a^2 * 3^(x*2) + (-4*c)*3^v := by
    rw [pow_mul, ←mul_pow]
    have hb2 := pow_dvd_pow (3 : ℤ) (show x+u ≤ u*2 by omega)
    rw [pow_mul] at hb2
    have hab := pow_dvd_pow (3 : ℤ) (le_refl (x+u))
    rw [pow_add] at hab
    rw [show (a*3^x)^2 + (-4*c)*3^v =
        (-2*a*b)*(3^x*3^u) + (-b^2)*(3^u)^2 by linear_combination he]
    rw [pow_add]
    exact dvd_add (dvd_mul_of_dvd_right hab _) (dvd_mul_of_dvd_right
      (by rw [←pow_add]; exact hb2) _)
  have hov := same_order (unit_a ha) (by omega) (Or.inl (by omega)) hd
  have h1 := (digit_bounds ha x).1
  have h2 := (digit_bounds hb u).1
  have h3 := (digit_bounds hc v).2
  have hg := pow3_mono (show x+1 ≤ u by omega)
  rw [pow_succ] at hg
  have hx : (0 : ℤ) < 3^x := by positivity
  have hh : 4*(3 : ℤ)^x ≤ a*3^x + b*3^u := by omega
  have hs := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow, ←pow_mul, hov, he] at hs
  have hv : (0 : ℤ) < 3^v := by positivity
  norm_num at hs
  omega

private lemma only_a {a b c : ℤ} {x u v : ℕ}
    (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2)
    (hx : 5 ≤ x) (hxv : x*3+5 ≤ v)
    (he : 64*(b*3^u+c*3^v) = (a*3^x)^3*(a*3^x-8)) : False := by
  let t := min (x*4) v
  have hd : (3 : ℤ)^t ∣ (64*b) * 3^u + (8*a^3) * 3^(x*3) := by
    have hh := pow_dvd_pow (3 : ℤ) (show t ≤ x*4 by exact min_le_left _ _)
    have hv := pow_dvd_pow (3 : ℤ) (show t ≤ v by exact min_le_right _ _)
    rw [show (64*b) * 3^u + (8*a^3) * 3^(x*3) =
       (a^4)*3^(x*4) - (64*c)*3^v by rw [pow_mul, pow_mul]; linear_combination he]
    exact dvd_sub (dvd_mul_of_dvd_right hh _) (dvd_mul_of_dvd_right hv _)
  have heq := cancel_pair (by omega) (by rcases ha with rfl | rfl <;> norm_num)
    (Or.inr (show x*3+5 ≤ t by dsimp [t]; omega))
    (by rcases ha with rfl | rfl <;> norm_num <;> omega)
    (by rcases ha with rfl | rfl <;> norm_num <;> omega) hd
  rcases ha with rfl | rfl <;> norm_num at heq <;> omega

private lemma both {a b c : ℤ} {x u v : ℕ}
    (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) (hc : c = 1 ∨ c = 2)
    (hx : 5 ≤ x) (hxu : x+5 ≤ u) (hxv : x*3+5 ≤ v)
    (he : 64*(c*3^v) =
      (4*(b*3^u)-(a*3^x)^2)*(8*(a*3^x)+4*(b*3^u)-(a*3^x)^2)) : False := by
  let m := min u (x*2)
  let t := min (m*2) v
  have hd : (3 : ℤ)^t ∣ (32*a*b) * 3^(x+u) + (-8*a^3) * 3^(x*3) := by
    have hf : (3 : ℤ)^m ∣ 4*(b*3^u)-(a*3^x)^2 := by
      have hh := pow_dvd_pow (3 : ℤ) (show m ≤ x*2 by exact min_le_right _ _)
      rw [pow_mul] at hh
      rw [mul_pow]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (pow_dvd_pow _ (min_le_left _ _)) _) _) (dvd_mul_of_dvd_right hh _)
    have hd2 : (3 : ℤ)^t ∣ (4*(b*3^u)-(a*3^x)^2)^2 := by
      have hh := pow_dvd_pow (3 : ℤ) (show t ≤ m*2 by exact min_le_left _ _)
      rw [pow_mul] at hh
      exact hh.trans (pow_dvd_pow_of_dvd hf 2)
    rw [show (32*a*b) * 3^(x+u) + (-8*a^3) * 3^(x*3) =
        (64*c)*3^v - (4*(b*3^u)-(a*3^x)^2)^2 by
          rw [pow_add, pow_mul]; linear_combination -he]
    exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow _ (min_le_right _ _)) _) hd2
  have ht : x+u+5 ≤ t ∨ x*3+5 ≤ t := by dsimp [t,m]; omega
  have heq := cancel_pair
    (by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num)
    (by rcases ha with rfl | rfl <;> norm_num) ht
    (by rcases ha with rfl | rfl <;> norm_num <;> omega)
    (by rcases ha with rfl | rfl <;> norm_num <;> omega) hd
  have hux : u = x*2 := by omega
  have hab : 4*b = a^2 := by
    rcases ha with rfl | rfl <;> norm_num at heq ⊢ <;> omega
  have hzero : 4*(b*3^u) - (a*3^x)^2 = 0 := by
    rw [←mul_assoc, hab, hux, pow_mul, mul_pow, sub_self]
  rw [hzero, zero_mul] at he
  have hc' : 0 < c := by omega
  exact (ne_of_gt (by positivity : 0 < 64*(c*3^v))) he

/-- For the middle range of x/v a short expansion at the units digit suffices.
    A gap of ten base-three places turns its congruence into a square identity. -/
private lemma obstruction {Y a b c : ℤ} {x u v : ℕ}
    (hY : 0 ≤ Y) (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) (hc : c = 1 ∨ c = 2)
    (hu : x < u) (huv : u < v)
    (eq : Y^2 = 1 + a * 3^x + b * 3^u + c * 3^v)
    (hv : 10000 ≤ v) (h1 : 100*x ≤ 51*v) (h2 : 49*v ≤ 100*u)
    (hx : v ≤ 5*x) : False := by
  obtain ⟨d, hvd, hxd, hd, hu', hx'⟩ := cutoff (u := u) hv h1
  let A := a * 3^x
  let B := b * 3^u
  let C := c * 3^v
  change Y^2 = 1 + A + B + C at eq
  have ha0 : 0 < A := lt_of_lt_of_le (by positivity) (digit_bounds ha x).1
  have hb0 : 0 < B := lt_of_lt_of_le (by positivity) (digit_bounds hb u).1
  have ha1 : A ≤ 2*3^d := (digit_bounds ha x).2.trans
    (mul_le_mul_of_nonneg_left (pow3_mono hxd) (by norm_num))
  have hs : Y < 3^d := root_small hY eq
    (ha1.trans (mul_le_mul_of_nonneg_left (pow3_mono (by omega)) (by norm_num)))
    ((digit_bounds hb u).2.trans (mul_le_mul_of_nonneg_left
      (pow3_mono huv.le) (by norm_num))) (digit_bounds hc v).2 hvd
  have ha3 : (3 : ℤ) ∣ A := by
    have hh := pow_dvd_pow (3 : ℤ) (show 1 ≤ x by omega)
    rw [pow_one] at hh
    exact dvd_mul_of_dvd_right hh _
  have hb3 : (3 : ℤ) ∣ B := by
    have hh := pow_dvd_pow (3 : ℤ) (show 1 ≤ u by omega)
    rw [pow_one] at hh
    exact dvd_mul_of_dvd_right hh _
  have hf : (3 : ℤ)^(d+10) ∣ (8+4*A+4*B-A^2)^2 - (8*Y)^2 :=
    full_approximation (a:=a) (b:=b) (c:=c) (x:=x) (u:=u) (v:=v) eq
      (by omega) (by omega) (by omega) (by omega)
  have hp : (0 : ℤ) < 3^d := by positivity
  have hna : 0 ≤ A^2 := sq_nonneg A
  have hm : ∀ P : ℤ, -20*3^d ≤ P → P ≤ 30*3^d →
      (3 : ℤ)^(d+10) ∣ (8+4*A+4*B-A^2) - P → P^2 = (8*Y)^2 :=
    fun _ lo hi hdiff => simplify_approximation hY hs lo hi ha3 hb3 hf hdiff
  rcases hx' with hax | hax
  · have hAs : A^2 ≤ 4*3^d := by
      have hh := pow3_mono hax
      rw [pow_mul] at hh
      dsimp [A]
      rw [mul_pow]
      have hpos : (0 : ℤ) ≤ (3^x)^2 := by positivity
      rcases ha with rfl | rfl <;> norm_num <;> omega
    rcases hu' with hbu | hbu
    · have hBs : B ≤ 2*3^d := (digit_bounds hb u).2.trans
        (mul_le_mul_of_nonneg_left (pow3_mono hbu) (by norm_num))
      have he := hm (8+4*A+4*B-A^2) (by omega) (by omega) (by rw [sub_self]; exact dvd_zero _)
      apply both (x:=x) (u:=u) (v:=v) ha hb hc (by omega) (by omega) (by omega)
      change 64*C = (4*B-A^2)*(8*A+4*B-A^2)
      linear_combination -he - 64*eq
    · have hbD : (3 : ℤ)^(d+10) ∣ B := dvd_mul_of_dvd_right (pow_dvd_pow _ hbu) _
      have he := hm (8+4*A-A^2) (by omega) (by omega) (by
        rw [show (8+4*A+4*B-A^2)-(8+4*A-A^2) = 4*B by ring]
        exact dvd_mul_of_dvd_right hbD _)
      apply only_a (x:=x) (u:=u) (v:=v) (c:=c) ha hb (by omega) (by omega)
      change 64*(B+C) = A^3*(A-8)
      linear_combination -he - 64*eq
  · have haD : (3 : ℤ)^(d+10) ∣ A^2 := by
      have hh := pow_dvd_pow (3 : ℤ) hax
      rw [pow_mul] at hh
      dsimp [A]
      rw [mul_pow]
      exact dvd_mul_of_dvd_right hh _
    rcases hu' with hbu | hbu
    · have hBs : B ≤ 2*3^d := (digit_bounds hb u).2.trans
        (mul_le_mul_of_nonneg_left (pow3_mono hbu) (by norm_num))
      have he := hm (8+4*A+4*B) (by omega) (by omega) (by
        rw [show (8+4*A+4*B-A^2)-(8+4*A+4*B) = -(A^2) by ring]
        exact dvd_neg.mpr haD)
      apply only_b (x:=x) (u:=u) (v:=v) ha hb hc hu
      change (A+B)^2 = 4*C
      apply mul_left_cancel₀ (show (16:ℤ) ≠ 0 by norm_num)
      linear_combination he + 64*eq
    · have hbD : (3 : ℤ)^(d+10) ∣ B := dvd_mul_of_dvd_right (pow_dvd_pow _ hbu) _
      have he := hm (8+4*A) (by omega) (by omega) (by
        rw [show (8+4*A+4*B-A^2)-(8+4*A) = 4*B - A^2 by ring]
        exact dvd_sub (dvd_mul_of_dvd_right hbD _) haD)
      apply neither (x:=x) (u:=u) (v:=v) ha hb hc huv
      change A^2 = 4*(B+C)
      apply mul_left_cancel₀ (show (16:ℤ) ≠ 0 by norm_num)
      linear_combination he + 64*eq

end Low

theorem low_impossible {Y a b c x u v : ℕ} (h : Quad Y a b c x u v) (hv : 10000 ≤ v)
    (h1 : 100*x ≤ 51*v) (h2 : 49*v ≤ 100*u) (hx : v ≤ 5*x) : False := by
  exact Low.obstruction (Y:=Y) (a:=a) (b:=b) (c:=c) (by positivity)
    (by exact_mod_cast h.ha) (by exact_mod_cast h.hb) (by exact_mod_cast h.hc)
    h.hu h.hv (by exact_mod_cast h.eq) hv h1 h2 hx

end Q11
