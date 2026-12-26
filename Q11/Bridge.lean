/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.
-/
import Mathlib
import Theorems.Bridge.Subspace

/-!
# A ternary specialization of the Subspace Theorem

The coordinates are Y·3^m, 3^j, 3^n. They are primitive whenever 3 ∤ Y and
either m or n is zero. The first linear form at infinity measures the error.
Coordinate forms at the finite places over 3 cancel all the powers of 3.
-/

namespace Q11

open NumberField Height Module

noncomputable section

namespace TernaryBridge

variable {K : Type} [Field K] [NumberField K]

def point (R : Type) [Semiring R] (Y m j n : ℕ) : Fin 3 → R :=
  ![(Y : R) * 3^m, 3^j, 3^n]

def size (Y m j n : ℕ) : ℝ :=
  max ((Y : ℝ) * 3^m) (max ((3 : ℝ)^j) (3^n))

def err (α β : ℝ) (Y m j n : ℕ) : ℝ :=
  |(Y : ℝ) * 3^m - α * 3^j - β * 3^n|

def forms (a b : K) : Fin 3 → Fin 3 → K :=
  ![![1,-a,-b], ![0,1,0], ![0,0,1]]

omit [NumberField K] in
lemma independent (a b : K) : LinearIndependent K (forms a b) := by
  apply Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of (forms a b))
  simp [forms, Matrix.det_fin_three]

lemma size_pos (Y m j n : ℕ) : 0 < size Y m j n := by
  unfold size
  exact lt_of_lt_of_le (by positivity : 0 < (3 : ℝ)^n)
    ((le_max_right _ _).trans (le_max_right _ _))

lemma point_ne (Y m j n : ℕ) : point K Y m j n ≠ 0 := by
  intro h
  have hh : (3 : K)^n = 0 := congrFun h 2
  exact (pow_ne_zero _ (by norm_num : (3 : K) ≠ 0)) hh

lemma coprime {Y m n : ℕ} (hy : Y % 3 ≠ 0) (hm : m = 0 ∨ n = 0) :
    Nat.Coprime (Y * 3^m) (3^n) := by
  rcases hm with rfl | rfl
  · rw [pow_zero, mul_one]
    have h : Nat.Coprime 3 Y :=
      (Nat.prime_three.coprime_iff_not_dvd).2 (fun hd ↦ hy (Nat.mod_eq_zero_of_dvd hd))
    exact h.symm.pow_right n
  · simp

lemma norm_nat (v : FinitePlace K) (Y : ℕ) : v (Y : K) ≤ 1 := by
  have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
  exact hv.apply_natCast_le_one (map_zero_le v 1) (map_one v)

lemma primitive_max (v : FinitePlace K) {x y : ℕ} (h : Nat.Coprime x y) :
    1 ≤ max (v (x : K)) (v (y : K)) := by
  obtain ⟨a, b, hab⟩ := h.isCoprime
  have hK : (a : K) * x + (b : K) * y = 1 := by exact_mod_cast hab
  have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
  have hint (z : ℤ) : v (z : K) ≤ 1 :=
    hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)
  calc 1 = v ((a : K) * x + (b : K) * y) := by rw [hK, map_one]
       _ ≤ max (v ((a : K) * x)) (v ((b : K) * y)) := v.add_le _ _
       _ ≤ _ := by
         rw [map_mul, map_mul]
         exact max_le_max (mul_le_of_le_one_left (apply_nonneg v _) (hint a))
           (mul_le_of_le_one_left (apply_nonneg v _) (hint b))

lemma finite_norm (v : FinitePlace K) (Y m j n : ℕ) (hy : Y % 3 ≠ 0) (hm : m = 0 ∨ n = 0) :
    (⨆ i, v (point K Y m j n i)) = 1 := by
  refine le_antisymm (Real.iSup_le (fun i ↦ ?_) zero_le_one) ?_
  · have hc : point K Y m j n i = (point ℕ Y m j n i : K) := by
      fin_cases i <;> simp [point]
    rw [hc]
    exact norm_nat v _
  · have h : 1 ≤ max (v (point K Y m j n 0)) (v (point K Y m j n 2)) := by
      simpa [point] using primitive_max v (coprime hy hm)
    have hle (i : Fin 3) : v (point K Y m j n i) ≤ ⨆ l, v (point K Y m j n l) :=
      le_ciSup (f := fun l ↦ v (point K Y m j n l)) (Finite.bddAbove_range _) i
    exact h.trans (max_le (hle 0) (hle 2))

omit [NumberField K] in
lemma map_three (w : InfinitePlace K) : w 3 = 3 := by
  simpa using w.map_natCast 3

omit [NumberField K] in
lemma infinite_norm (w : InfinitePlace K) (Y m j n : ℕ) :
    (⨆ i, w (point K Y m j n i)) = size Y m j n := by
  have hle (i : Fin 3) : w (point K Y m j n i) ≤ ⨆ l, w (point K Y m j n l) :=
    le_ciSup (f := fun l ↦ w (point K Y m j n l)) (Finite.bddAbove_range _) i
  refine le_antisymm (Real.iSup_le (fun i ↦ ?_) (size_pos _ _ _ _).le) ?_
  · fin_cases i <;> simp [point, size, map_three, map_mul, map_pow,
      InfinitePlace.map_natCast, le_max_iff]
  · simpa [point, size, map_three, map_mul, map_pow, InfinitePlace.map_natCast] using
      max_le (hle 0) (max_le (hle 1) (hle 2))

lemma height (Y m j n : ℕ) (hy : Y % 3 ≠ 0) (hm : m = 0 ∨ n = 0) :
    mulHeight (point K Y m j n) = size Y m j n ^ finrank ℚ K := by
  rw [NumberField.mulHeight_eq (point_ne _ _ _ _)]
  simp only [infinite_norm, finite_norm _ _ _ _ _ hy hm, Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq, finprod_one, mul_one]

lemma places_three (K : Type) [Field K] [NumberField K] :
    ∃ S : Finset (FinitePlace K), (3 : ℝ) ^ finrank ℚ K * ∏ v ∈ S, v (3 : K) = 1 := by
  have h3 : (3 : K) ≠ 0 := by norm_num
  have hs := FinitePlace.hasFiniteMulSupport h3
  refine ⟨hs.toFinset, ?_⟩
  have h := NumberField.prod_abs_eq_one h3
  rw [finprod_eq_prod _ hs] at h
  simpa only [map_three, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq] using h

lemma finite_product (S : Finset (FinitePlace K)) (Y m j n : ℕ)
    (hy : Y % 3 ≠ 0) (hm : m = 0 ∨ n = 0) :
    (∏ v ∈ S, ∏ i : Fin 3, v ((Pi.basisFun K (Fin 3)) i ⬝ᵥ point K Y m j n) /
      ⨆ l, v (point K Y m j n l)) ≤ (∏ v ∈ S, v (3 : K)) ^ (m+j+n) := by
  simp only [finite_norm _ _ _ _ _ hy hm, Pi.basisFun_apply, single_dotProduct, one_mul,
    div_one]
  rw [← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun v _ ↦ Finset.prod_nonneg (fun _ _ ↦ apply_nonneg v _))
    (fun v _ ↦ ?_)
  rw [Fin.prod_univ_three]
  change v ((Y : K) * 3^m) * v (3^j) * v (3^n) ≤ v (3 : K) ^ (m+j+n)
  simp only [map_mul, map_pow, pow_add, mul_assoc]
  exact mul_le_of_le_one_left
    (mul_nonneg (pow_nonneg (apply_nonneg v _) _)
      (mul_nonneg (pow_nonneg (apply_nonneg v _) _) (pow_nonneg (apply_nonneg v _) _)))
    (norm_nat v Y)

omit [NumberField K] in
lemma error_at_place (w : InfinitePlace K) (α β : ℝ) (a b : K)
    (ha : w.embedding a = (α : ℂ)) (hb : w.embedding b = (β : ℂ)) (Y m j n : ℕ) :
    w (forms a b 0 ⬝ᵥ point K Y m j n) = err α β Y m j n := by
  have he : w.embedding (forms a b 0 ⬝ᵥ point K Y m j n) =
      (((Y : ℝ) * 3^m - α * 3^j - β * 3^n : ℝ) : ℂ) := by
    have h3 : w.embedding 3 = 3 := by simpa using map_natCast w.embedding 3
    simp [dotProduct, Fin.sum_univ_three, forms, point, ha, hb, h3, sub_eq_add_neg]
  rw [← w.norm_embedding_eq, he, Complex.norm_real, Real.norm_eq_abs]
  rfl

lemma infinite_product (α β : ℝ) (a b : InfinitePlace K → K)
    (ha : ∀ w : InfinitePlace K, w.embedding (a w) = (α : ℂ))
    (hb : ∀ w : InfinitePlace K, w.embedding (b w) = (β : ℂ)) (Y m j n : ℕ) :
    (∏ w : InfinitePlace K, ∏ i : Fin 3,
      (w (forms (a w) (b w) i ⬝ᵥ point K Y m j n) / ⨆ l, w (point K Y m j n l)) ^ w.mult) =
      (err α β Y m j n * 3^j * 3^n / size Y m j n ^ 3) ^ finrank ℚ K := by
  rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [Finset.prod_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fin.prod_univ_three, infinite_norm, error_at_place w α β _ _ (ha w) (hb w)]
  simp [forms, dotProduct, Fin.sum_univ_three, point, map_pow, map_three]

lemma scalar {H E D : ℝ} (m j n d : ℕ) (hH : 0 < H) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hp : (3 : ℝ)^d * D = 1) (hb : E ≤ 3^m * H ^ (-(1/100 : ℝ))) :
    (E * 3^j * 3^n / H^3)^d * D^(m+j+n) ≤ (H^d) ^ (-(3 + 1/100 : ℝ)) := by
  calc _ ≤ (3^m * H ^ (-(1/100 : ℝ)) * 3^j * 3^n / H^3)^d * D^(m+j+n) := by gcongr
       _ = (H ^ (-(1/100 : ℝ)) / H ^ 3)^d * (3^d * D)^(m+j+n) := by
         rw [mul_pow (3^d : ℝ) D, ← pow_mul, mul_comm d (m+j+n), pow_mul, pow_add, pow_add]
         ring
       _ = _ := by
         rw [hp, one_pow, mul_one, ← Real.rpow_sub_natCast hH.ne', Real.rpow_pow_comm hH.le]
         norm_num

lemma small (α β : ℝ) (a b : InfinitePlace K → K)
    (ha : ∀ w : InfinitePlace K, w.embedding (a w) = (α : ℂ))
    (hb : ∀ w : InfinitePlace K, w.embedding (b w) = (β : ℂ))
    (S : Finset (FinitePlace K))
    (hS : (3 : ℝ) ^ finrank ℚ K * ∏ v ∈ S, v (3 : K) = 1)
    (Y m j n : ℕ) (hy : Y % 3 ≠ 0) (hm : m = 0 ∨ n = 0)
    (h : err α β Y m j n ≤ 3^m * size Y m j n ^ (-(1/100 : ℝ))) :
    (∏ w : InfinitePlace K, ∏ i : Fin 3,
      (w (forms (a w) (b w) i ⬝ᵥ point K Y m j n) / ⨆ l, w (point K Y m j n l)) ^ w.mult) *
    (∏ v ∈ S, ∏ i : Fin 3, v ((Pi.basisFun K (Fin 3)) i ⬝ᵥ point K Y m j n) /
      ⨆ l, v (point K Y m j n l)) ≤ mulHeight (point K Y m j n) ^ (-(3 + 1/100 : ℝ)) := by
  rw [infinite_product α β a b ha hb, height _ _ _ _ hy hm]
  have hH := size_pos Y m j n
  have hE : 0 ≤ err α β Y m j n := abs_nonneg _
  exact (mul_le_mul_of_nonneg_left (finite_product S Y m j n hy hm) (by positivity)).trans
    (scalar m j n _ hH hE (Finset.prod_nonneg (fun v _ ↦ apply_nonneg v _)) hS h)

/-- Choose a nonzero row vanishing on a proper rational subspace. -/
lemma row (V : Submodule ℚ (Fin 3 → ℚ)) (hV : V ≠ ⊤) :
    ∃ r : Fin 3 → ℚ, r ≠ 0 ∧ ∀ x ∈ V, r ⬝ᵥ x = 0 := by
  obtain ⟨f, hf, hker⟩ := V.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hV)
  let r : Fin 3 → ℚ := fun i ↦ f ((Pi.basisFun ℚ (Fin 3)) i)
  have he (x : Fin 3 → ℚ) : r ⬝ᵥ x = f x := by
    have hg := congrArg f ((Pi.basisFun ℚ (Fin 3)).sum_repr x)
    simpa [dotProduct, r, map_sum, map_smul, smul_eq_mul, mul_comm] using hg
  refine ⟨r, fun h ↦ hf ?_, fun x hx ↦ (he x).trans (LinearMap.mem_ker.mp (hker hx))⟩
  ext x
  simp [← he, h]

lemma rows (T : Finset (Submodule ℚ (Fin 3 → ℚ))) (ht : ∀ V ∈ T, V ≠ ⊤) :
    ∃ R : Finset (Fin 3 → ℚ), (∀ r ∈ R, r ≠ 0) ∧
      ∀ x : Fin 3 → ℚ, (∃ V ∈ T, x ∈ V) → ∃ r ∈ R, r ⬝ᵥ x = 0 := by
  choose r hr hzero using fun V : ↥T ↦ row V.val (ht V.val V.property)
  refine ⟨T.attach.image r, ?_, ?_⟩
  · intro l hl
    obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hl
    exact hr V
  · rintro x ⟨V, hV, hx⟩
    exact ⟨r ⟨V, hV⟩, Finset.mem_image_of_mem _ (T.mem_attach _), hzero ⟨V, hV⟩ x hx⟩

lemma algebraic_complex (α : ℝ) (ha : IsAlgebraic ℚ α) : IsAlgebraic ℚ (α : ℂ) :=
  ha.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)

lemma cast_point (Y m j n : ℕ) :
    (fun i ↦ (point ℚ Y m j n i : K)) = point K Y m j n := by
  ext i
  fin_cases i <;> norm_num [point]

lemma relation (Y m j n : ℕ) (r : Fin 3 → ℚ) (hr : r ⬝ᵥ point ℚ Y m j n = 0) :
    r 0 * (Y : ℚ) * 3^m + r 1 * 3^j + r 2 * 3^n = 0 := by
  simpa [dotProduct, Fin.sum_univ_three, point, mul_assoc] using hr

end TernaryBridge

open TernaryBridge

/-- A rational hyperplane for a sufficiently good real approximation with two
auxiliary powers of 3. The finite set depends on the coefficients alone. -/
theorem bridge (α β : ℝ) (ha : IsAlgebraic ℚ α) (hb : IsAlgebraic ℚ β) :
    ∃ T : Finset (Fin 3 → ℚ), (∀ r ∈ T, r ≠ 0) ∧
      ∀ (Y m j n : ℕ), Y % 3 ≠ 0 → (m = 0 ∨ n = 0) →
      |(Y : ℝ)*3^m - α*3^j - β*3^n| ≤ (3 : ℝ)^m *
        (max ((Y : ℝ)*3^m) (max ((3 : ℝ)^j) (3^n))) ^ (-(1/100 : ℝ)) →
      ∃ r ∈ T, r 0 * (Y : ℚ)*3^m + r 1 * 3^j + r 2 * 3^n = 0 := by
  let c : Fin 2 → ℂ := ![(α : ℂ), (β : ℂ)]
  have alg (i : Fin 2) : IsAlgebraic ℚ (c i) := by
    fin_cases i
    · exact algebraic_complex α ha
    · exact algebraic_complex β hb
  obtain ⟨K, _, _, hr⟩ := Theorems.Bridge.exists_numberField_forall_mem_range alg
  choose a ha' using fun w : InfinitePlace K ↦ hr w.embedding 0
  choose b hb' using fun w : InfinitePlace K ↦ hr w.embedding 1
  obtain ⟨S, hS⟩ := places_three K
  obtain ⟨T, ht, hn, hT⟩ :=
    Theorems.Bridge.exists_finite_subspaces (S := S) (L := fun w ↦ forms (a w) (b w))
    (M := fun _ ↦ Pi.basisFun K (Fin 3)) (fun w ↦ independent _ _)
    (fun _ _ ↦ (Pi.basisFun K (Fin 3)).linearIndependent)
    (by norm_num : (0 : ℝ) < 1 / 100) (by decide)
  obtain ⟨V, hv, hV⟩ := Theorems.Bridge.exists_finset_submodule_rat ht hn
  obtain ⟨R, hR, hrel⟩ := rows V hv
  refine ⟨R, hR, fun Y m j n hy hm h ↦ ?_⟩
  have pres : ∃ W ∈ T, (fun i ↦ (point ℚ Y m j n i : K)) ∈ W := by
    rw [cast_point]
    apply hT _ (point_ne _ _ _ _)
    simpa only [Nat.cast_ofNat] using small α β a b ha' hb' S hS Y m j n hy hm h
  obtain ⟨r, hr, hz⟩ := hrel _ (hV (point ℚ Y m j n) pres)
  exact ⟨r, hr, relation Y m j n r hz⟩

#print axioms bridge

end

end Q11
