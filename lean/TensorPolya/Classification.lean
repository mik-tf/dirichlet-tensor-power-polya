import Mathlib

/-!
# Functional equations behind the classification of the asymptotic spectrum

A monotone semiring homomorphism `φ` on the measures of polynomial growth restricts to
* `c ↦ φ(c δ_0)`, additive and monotone on `[0, ∞)`, hence linear;
* `a ↦ φ(δ_a)`, multiplicative, non-increasing, with values in `[0, 1]`, hence
  `exp(-t a)` for some `t ≥ 0`, or `0` on `(0, ∞)`.
-/

namespace TensorPolya

/-- A monotone additive function on `[0, ∞)` is linear. -/
theorem additive_monotone_linear {g : ℝ → ℝ}
    (hadd : ∀ x y, 0 ≤ x → 0 ≤ y → g (x + y) = g x + g y)
    (hmono : ∀ x y, 0 ≤ x → x ≤ y → g x ≤ g y) {x : ℝ} (hx : 0 ≤ x) :
    g x = x * g 1 := by
  have h0 : g 0 = 0 := by have := hadd 0 0 le_rfl le_rfl; simp at this; linarith
  have hnat : ∀ (n : ℕ) (z : ℝ), 0 ≤ z → g (n * z) = n * g z := by
    intro n z hz
    induction n with
    | zero => simp [h0]
    | succ m ih =>
      have e : ((m + 1 : ℕ) : ℝ) * z = m * z + z := by push_cast; ring
      rw [e, hadd _ _ (by positivity) hz, ih]; push_cast; ring
  have h1 : 0 ≤ g 1 := by rw [← h0]; exact hmono 0 1 le_rfl zero_le_one
  have key : ∀ n : ℕ, (n : ℝ) * |g x - x * g 1| ≤ g 1 := by
    intro n
    have hnx : 0 ≤ (n : ℝ) * x := by positivity
    have lo := hmono (⌊(n : ℝ) * x⌋₊ : ℝ) (n * x) (by positivity) (Nat.floor_le hnx)
    have hi := hmono (n * x) ((⌊(n : ℝ) * x⌋₊ + 1 : ℕ) : ℝ) hnx
      (by push_cast; exact (Nat.lt_floor_add_one _).le)
    have a1 := hnat ⌊(n : ℝ) * x⌋₊ 1 zero_le_one
    have a2 := hnat (⌊(n : ℝ) * x⌋₊ + 1) 1 zero_le_one
    rw [mul_one] at a1 a2
    rw [a1, hnat n x hx] at lo
    rw [a2, hnat n x hx] at hi
    push_cast at hi
    have f1 : (⌊(n : ℝ) * x⌋₊ : ℝ) * g 1 ≤ n * x * g 1 :=
      mul_le_mul_of_nonneg_right (Nat.floor_le hnx) h1
    have f2 : (n : ℝ) * x * g 1 ≤ ((⌊(n : ℝ) * x⌋₊ : ℝ) + 1) * g 1 :=
      mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le h1
    have e : (n : ℝ) * |g x - x * g 1| = |n * g x - n * x * g 1| := by
      rw [← abs_of_nonneg (show (0 : ℝ) ≤ n by positivity), ← abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ n by positivity)]
      congr 1; ring
    rw [e, abs_le]
    constructor <;> linarith
  by_contra hne
  have hpos : 0 < |g x - x * g 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (g 1 / |g x - x * g 1|)
  rw [div_lt_iff₀ hpos] at hn
  exact absurd (key n) (not_le.mpr hn)

/-- Classification of monotone characters of the half-line. -/
theorem character_classification {f : ℝ → ℝ}
    (hmul : ∀ x y, 0 ≤ x → 0 ≤ y → f (x + y) = f x * f y)
    (hanti : ∀ x y, 0 ≤ x → x ≤ y → f y ≤ f x)
    (hnn : ∀ x, 0 ≤ x → 0 ≤ f x) (h0 : f 0 = 1) :
    (∀ x, 0 < x → f x = 0) ∨ ∃ t : ℝ, 0 ≤ t ∧ ∀ x, 0 ≤ x → f x = Real.exp (-t * x) := by
  have hpow : ∀ (n : ℕ) (z : ℝ), 0 ≤ z → f (n * z) = f z ^ n := by
    intro n z hz
    induction n with
    | zero => simp [h0]
    | succ m ih =>
      have e : ((m + 1 : ℕ) : ℝ) * z = m * z + z := by push_cast; ring
      rw [e, hmul _ _ (by positivity) hz, ih, pow_succ]
  by_cases hz : ∃ a, 0 < a ∧ f a = 0
  · left
    obtain ⟨a, ha, hfa⟩ := hz
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (a / x)
    rw [div_lt_iff₀ hx] at hn
    have h1 := hanti a (n * x) ha.le hn.le
    rw [hpow n x hx.le, hfa] at h1
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hn
      linarith
    exact (pow_eq_zero_iff hn0).mp (le_antisymm h1 (pow_nonneg (hnn x hx.le) n))
  · right
    push Not at hz
    have hpos : ∀ x, 0 ≤ x → 0 < f x := by
      intro x hx
      rcases hx.eq_or_lt with h | h
      · rw [← h, h0]; exact one_pos
      · exact lt_of_le_of_ne (hnn x hx) (hz x h).symm
    have hlin := @additive_monotone_linear (fun x => -Real.log (f x))
      (fun x y hx hy => by
        simp only [hmul x y hx hy, Real.log_mul (hpos x hx).ne' (hpos y hy).ne']; ring)
      (fun x y hx hxy => by
        have := Real.log_le_log (hpos y (hx.trans hxy)) (hanti x y hx hxy)
        linarith)
    refine ⟨-Real.log (f 1), ?_, fun x hx => ?_⟩
    · have := Real.log_le_log (hpos 1 zero_le_one) (hanti 0 1 le_rfl zero_le_one)
      rw [h0, Real.log_one] at this; linarith
    · have h := hlin hx
      have : -(-Real.log (f 1)) * x = Real.log (f x) := by linarith
      rw [this, Real.exp_log (hpos x hx)]

/-- The case `t = 0` is excluded: a value `V` with `V ≥ M` for every `M` does not exist.
(`φ_0` would send Lebesgue measure on `[0, ∞)`, which dominates `M δ_M` for all `M`,
to a real number at least `M`.) -/
theorem no_total_mass : ¬ ∃ V : ℝ, ∀ M : ℝ, 0 ≤ M → M ≤ V := by
  rintro ⟨V, h⟩
  have h1 := h (|V| + 1) (by positivity)
  linarith [le_abs_self V]

/-- Growth bound used for the tail estimate. -/
theorem add_pow_le_two_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) :
    (a + b) ^ d ≤ 2 ^ d * (a ^ d + b ^ d) := by
  have hm : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hmax : (max a b) ^ d ≤ a ^ d + b ^ d := by
    rcases max_choice a b with h | h <;> rw [h]
    · linarith [pow_nonneg hb d]
    · linarith [pow_nonneg ha d]
  calc (a + b) ^ d ≤ (2 * max a b) ^ d := pow_le_pow_left₀ (by linarith) hm d
    _ = 2 ^ d * (max a b) ^ d := mul_pow _ _ _
    _ ≤ _ := by gcongr

end TensorPolya
