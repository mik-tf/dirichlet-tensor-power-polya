import Mathlib

/-!
# The two shifted-integer spectra

`μ_a = ∑_{k ≥ 1} δ_{k-a}`. Its `n`-th convolution power gives `[0, L]` the mass
`choose M n` with `M = ⌊L + n a⌋`, and the Weyl side is `L^n / n!`.
So the sharp Polya inequality for the `n`-th power is
`M (M-1) ... (M-n+1) ≤ L^n`, i.e. `(M.descFactorial n : ℝ) ≤ L^n`.
-/

namespace TensorPolya

open Finset

/-- AM-GM bound: `M(M-1)...(M-n+1) ≤ (M - (n-1)/2)^n` when `n ≤ M`. -/
theorem descFactorial_le_pow {M n : ℕ} (hn : 1 ≤ n) (hM : n ≤ M) :
    (M.descFactorial n : ℝ) ≤ ((M : ℝ) - ((n : ℝ) - 1) / 2) ^ n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hcast : (M.descFactorial n : ℝ) = ∏ i ∈ range n, ((M : ℝ) - i) := by
    rw [Nat.descFactorial_eq_prod_range]
    push_cast
    refine prod_congr rfl fun i hi => ?_
    have : i ≤ M := by have := mem_range.mp hi; omega
    push_cast [Nat.cast_sub this]
    ring
  have hnn : ∀ i ∈ range n, 0 ≤ (M : ℝ) - i := fun i hi => by
    have h1 : i ≤ M := by have := mem_range.mp hi; omega
    have : (i : ℝ) ≤ M := by exact_mod_cast h1
    linarith
  have key := Real.geom_mean_le_arith_mean_weighted (range n)
    (fun _ => (1 : ℝ) / n) (fun i => (M : ℝ) - i)
    (fun _ _ => by positivity) (by simp [hn0]) hnn
  have hsum : ∑ i ∈ range n, (1 : ℝ) / n * ((M : ℝ) - i) = (M : ℝ) - ((n : ℝ) - 1) / 2 := by
    rw [← mul_sum, sum_sub_distrib]
    have hg : (∑ i ∈ range n, (i : ℝ)) = n * ((n : ℝ) - 1) / 2 := by
      clear key hnn hcast hM
      induction n with
      | zero => simp
      | succ m ih =>
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0; simp
        · rw [sum_range_succ, ih h0 (by positivity)]; push_cast; ring
    rw [hg]
    simp
    field_simp
  rw [hsum] at key
  have hprod : (∏ i ∈ range n, ((M : ℝ) - i) ^ ((1 : ℝ) / n)) ^ n
      = ∏ i ∈ range n, ((M : ℝ) - i) := by
    rw [← prod_pow]
    refine prod_congr rfl fun i hi => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hnn i hi)]
    simp [hn0]
  rw [hcast, ← hprod]
  exact pow_le_pow_left₀ (prod_nonneg fun i hi => Real.rpow_nonneg (hnn i hi) _) key n

/-- **`μ_{1/4}`: sharp Polya for every power `n ≥ 2`.**
If `M ≤ L + n/4` (in particular for `M = ⌊L + n/4⌋`), then
`M(M-1)...(M-n+1) ≤ L^n`. -/
theorem quarter_polya {n M : ℕ} {L : ℝ} (hn : 2 ≤ n) (hL : 0 ≤ L)
    (hM : (M : ℝ) ≤ L + n / 4) : (M.descFactorial n : ℝ) ≤ L ^ n := by
  rcases lt_or_ge M n with h | h
  · rw [Nat.descFactorial_of_lt h]; simpa using pow_nonneg hL n
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hMn : (n : ℝ) ≤ M := by exact_mod_cast h
    refine (descFactorial_le_pow (by omega) h).trans ?_
    exact pow_le_pow_left₀ (by linarith) (by linarith) n

/-- The same statement in counting form: `choose M n ≤ L^n / n!`. -/
theorem quarter_polya_choose {n : ℕ} {L : ℝ} (hn : 2 ≤ n) (hL : 0 ≤ L) :
    ((⌊L + n / 4⌋₊).choose n : ℝ) ≤ L ^ n / n.factorial := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [le_div_iff₀ hf]
  have h := quarter_polya (M := ⌊L + n / 4⌋₊) hn hL (Nat.floor_le (by positivity))
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  push_cast at h
  linarith

/-- **`μ_{1/4}` fails for `n = 1`**: at `L = 3/4` the count is `1`, and `1 / (3/4) = 4/3 > 1`. -/
theorem quarter_fails_one :
    ((⌊(3 / 4 : ℝ) + (1 : ℕ) / 4⌋₊).choose 1 : ℝ) / (3 / 4) = 4 / 3 ∧ (1 : ℝ) < 4 / 3 := by
  have h : (3 / 4 : ℝ) + (1 : ℕ) / 4 = 1 := by norm_num
  rw [h]; norm_num

/-- Strict heat-trace bound for `μ_a`, `0 ≤ a < 1/2`, after clearing denominators:
`t e^{a t} < e^t - 1`, that is `∑_{k ≥ 1} e^{-t(k-a)} < 1/t`. Stated for all
`a ≤ 1/2`, so it covers both `μ_{1/4}` and the harmonic oscillator `μ_{1/2}`. -/
theorem heat_strict {a t : ℝ} (ha : a ≤ 1 / 2) (ht : 0 < t) :
    t * Real.exp (a * t) < Real.exp t - 1 := by
  have h1 : t < 2 * Real.sinh (t / 2) := by
    have := Real.self_lt_sinh_iff.mpr (show 0 < t / 2 by linarith)
    linarith
  have h2 : Real.exp (a * t) ≤ Real.exp (t / 2) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have h3 : 2 * Real.sinh (t / 2) * Real.exp (t / 2) = Real.exp t - 1 := by
    rw [Real.sinh_eq]
    have e1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-(t / 2)) * Real.exp (t / 2) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination e1 - e2
  calc t * Real.exp (a * t) ≤ t * Real.exp (t / 2) := by gcongr
    _ < 2 * Real.sinh (t / 2) * Real.exp (t / 2) := by
        have := Real.exp_pos (t / 2); gcongr
    _ = _ := h3

/-- First Riesz mean of `μ_a` when `M` atoms lie in `[0, L]`. -/
theorem riesz_sum (a L : ℝ) (M : ℕ) :
    L ^ 2 / 2 - ∑ k ∈ range M, (L - ((k : ℝ) + 1 - a))
      = (L - M) ^ 2 / 2 + M * (1 / 2 - a) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    push_cast
    linear_combination ih

/-- Strict `R_1` bound for `μ_a` with `a < 1/2` and `L > 0`. -/
theorem riesz_strict {a L : ℝ} (ha : a < 1 / 2) (hL : 0 < L) (M : ℕ) :
    ∑ k ∈ range M, (L - ((k : ℝ) + 1 - a)) < L ^ 2 / 2 := by
  have h := riesz_sum a L M
  rcases Nat.eq_zero_or_pos M with h0 | h0
  · subst h0; simp; positivity
  · have hM : (0 : ℝ) < M := by exact_mod_cast h0
    have : 0 < (M : ℝ) * (1 / 2 - a) := mul_pos hM (by linarith)
    nlinarith [sq_nonneg (L - M)]

/-- `R_1` bound for the harmonic oscillator `μ_{1/2}`, with equality exactly at `L = M`. -/
theorem riesz_half (L : ℝ) (M : ℕ) :
    ∑ k ∈ range M, (L - ((k : ℝ) + 1 - 1 / 2)) ≤ L ^ 2 / 2 := by
  have h := riesz_sum (1 / 2) L M
  nlinarith [sq_nonneg (L - M)]

/-- Pairing step: `(y + a)(y + 1 - a) > y^2` as soon as `y > a (a - 1)`. -/
theorem pairing {y a : ℝ} (h : a * (a - 1) < y) : y * y < (y + a) * (y + 1 - a) := by
  nlinarith

/-- **`μ_{1/2}` (harmonic oscillator) fails sharp Polya for every power `n ≥ 1`.**
For `M ≥ n^2 + n` and `L = M - n/2` one has `L^n < M(M-1)...(M-n+1)`. -/
theorem half_fails {n M : ℕ} (hn : 1 ≤ n) (hM : n ^ 2 + n ≤ M) :
    ((M : ℝ) - n / 2) ^ n < (M.descFactorial n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hMr : (n : ℝ) ^ 2 + n ≤ M := by exact_mod_cast hM
  have hnM : n ≤ M := by nlinarith
  set y : ℝ := (M : ℝ) - n / 2 with hy
  have hy0 : 0 < y := by rw [hy]; nlinarith
  have hcast : (M.descFactorial n : ℝ) = ∏ i ∈ range n, ((M : ℝ) - i) := by
    rw [Nat.descFactorial_eq_prod_range]
    push_cast
    refine prod_congr rfl fun i hi => ?_
    have : i ≤ M := by have := mem_range.mp hi; omega
    rw [Nat.cast_sub this]
  have hrefl : ∏ i ∈ range n, ((M : ℝ) - ((n - 1 - i : ℕ) : ℝ)) = ∏ i ∈ range n, ((M : ℝ) - i) :=
    prod_range_reflect (fun i => (M : ℝ) - i) n
  have hsq : (y ^ n) ^ 2 < (∏ i ∈ range n, ((M : ℝ) - i)) ^ 2 := by
    calc (y ^ n) ^ 2 = ∏ _i ∈ range n, y * y := by
          rw [prod_const, card_range, mul_pow, sq]
      _ < ∏ i ∈ range n, ((M : ℝ) - i) * ((M : ℝ) - ((n - 1 - i : ℕ) : ℝ)) := by
          apply prod_lt_prod_of_nonempty₀
          · intro i _; positivity
          · intro i hi
            have hi' : i ≤ n - 1 := by have := mem_range.mp hi; omega
            have hin : (i : ℝ) ≤ n - 1 := by
              have : i + 1 ≤ n := mem_range.mp hi
              have : (i : ℝ) + 1 ≤ n := by exact_mod_cast this
              linarith
            have hi0 : (0 : ℝ) ≤ i := by positivity
            have hc : ((n - 1 - i : ℕ) : ℝ) = (n : ℝ) - 1 - i := by
              rw [Nat.cast_sub hi', Nat.cast_sub hn]; simp
            have hp := pairing (y := y) (a := (n : ℝ) / 2 - i) (by rw [hy]; nlinarith)
            have e1 : (M : ℝ) - i = y + ((n : ℝ) / 2 - i) := by rw [hy]; ring
            have e2 : (M : ℝ) - ((n - 1 - i : ℕ) : ℝ) = y + 1 - ((n : ℝ) / 2 - i) := by
              rw [hc, hy]; ring
            rw [e1, e2]; exact hp
          · exact nonempty_range_iff.mpr (by omega)
      _ = (∏ i ∈ range n, ((M : ℝ) - i)) ^ 2 := by
          rw [prod_mul_distrib, hrefl]; ring
  rw [hcast]
  refine lt_of_pow_lt_pow_left₀ 2 (prod_nonneg fun i hi => ?_) hsq
  have h1 : i ≤ M := by have := mem_range.mp hi; omega
  have : (i : ℝ) ≤ M := by exact_mod_cast h1
  linarith

/-- Counting form: for every `n ≥ 1` there is an energy `L > 0` with
`L^n / n! < choose ⌊L + n/2⌋ n`. -/
theorem half_fails_choose {n : ℕ} (hn : 1 ≤ n) :
    ∃ L : ℝ, 0 < L ∧ L ^ n / n.factorial < ((⌊L + n / 2⌋₊).choose n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨((n ^ 2 + n : ℕ) : ℝ) - n / 2, by push_cast; nlinarith, ?_⟩
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [sub_add_cancel, Nat.floor_natCast, div_lt_iff₀ hf]
  have h := half_fails hn (le_refl (n ^ 2 + n))
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  push_cast at h ⊢
  linarith

end TensorPolya
