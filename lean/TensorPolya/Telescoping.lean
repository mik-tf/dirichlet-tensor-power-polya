import Mathlib

/-!
# Lieb-Thirring constants and the telescoping identity

`LT g m = Γ(g+1) / ((4π)^(m/2) Γ(g+1+m/2))` is the semiclassical constant.
The Aizenman-Lieb type product rule `LT g a * LT (g + a/2) b = LT g (a+b)`
gives the exact identities used in the high-energy regime.
-/

namespace TensorPolya

open Real Finset

/-- The semiclassical Lieb-Thirring constant. -/
noncomputable def LT (g m : ℝ) : ℝ :=
  Gamma (g + 1) / ((4 * π) ^ (m / 2) * Gamma (g + 1 + m / 2))

theorem LT_pos {g m : ℝ} (hg : 0 ≤ g) (hm : 0 ≤ m) : 0 < LT g m := by
  unfold LT
  have h1 : 0 < Gamma (g + 1) := Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Gamma (g + 1 + m / 2) := Gamma_pos_of_pos (by linarith)
  positivity

theorem LT_zero_right {g : ℝ} (hg : 0 ≤ g) : LT g 0 = 1 := by
  unfold LT
  have h1 : Gamma (g + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  simp [h1]

/-- Two-step product rule. -/
theorem LT_mul {g a b : ℝ} (hg : 0 ≤ g) (ha : 0 ≤ a) :
    LT g a * LT (g + a / 2) b = LT g (a + b) := by
  unfold LT
  have h4 : (0 : ℝ) < 4 * π := by positivity
  have h1 : Gamma (g + 1 + a / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have e1 : g + a / 2 + 1 = g + 1 + a / 2 := by ring
  have e2 : g + 1 + a / 2 + b / 2 = g + 1 + (a + b) / 2 := by ring
  have e3 : (4 * π) ^ ((a + b) / 2) = (4 * π) ^ (a / 2) * (4 * π) ^ (b / 2) := by
    rw [← rpow_add h4]; congr 1; ring
  have hp : (4 * π) ^ (a / 2) ≠ 0 := (rpow_pos_of_pos h4 _).ne'
  rw [e1, e2, e3]
  field_simp

/-- `∏_{j<k} LT (j d/2) d = LT 0 (k d)`: the Weyl constant of a `k`-fold product. -/
theorem prod_LT {d : ℝ} (hd : 0 ≤ d) (k : ℕ) :
    ∏ j ∈ range k, LT (j * d / 2) d = LT 0 (k * d) := by
  induction k with
  | zero => simp [LT_zero_right le_rfl]
  | succ k ih =>
    rw [prod_range_succ, ih]
    have h := LT_mul (g := 0) (a := k * d) (b := d) le_rfl (by positivity)
    rw [zero_add] at h
    rw [h]
    push_cast
    congr 1
    ring

/-- **Exact telescoping identity.** One factor of dimension `d` in position `k` is
replaced by a boundary factor of dimension `d - 1`; whatever `k` is, the product of
constants is the Weyl constant in dimension `n d - 1`. Here `r = n - 1 - k`. -/
theorem telescoping {d : ℝ} (hd : 1 ≤ d) (k r : ℕ) :
    (∏ j ∈ range k, LT (j * d / 2) d) * LT (k * d / 2) (d - 1)
        * LT (k * d / 2 + (d - 1) / 2) (r * d)
      = LT 0 ((k + r + 1 : ℕ) * d - 1) := by
  have hk : 0 ≤ (k : ℝ) * d := by positivity
  rw [prod_LT (by linarith) k]
  have h1 := LT_mul (g := 0) (a := k * d) (b := d - 1) le_rfl hk
  rw [zero_add] at h1
  rw [h1]
  have h2 := LT_mul (g := 0) (a := k * d + (d - 1)) (b := r * d) le_rfl (by linarith)
  have e : (0 : ℝ) + (k * d + (d - 1)) / 2 = k * d / 2 + (d - 1) / 2 := by ring
  rw [e] at h2
  rw [h2]
  push_cast
  congr 1
  ring

end TensorPolya
