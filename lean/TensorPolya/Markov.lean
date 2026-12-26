import Mathlib

/-!
# The Markov constant

Passing from the first Riesz mean to the counting function at level
`(1 + 2/D) * L` costs exactly the factor `(1 + 2/D)^(D/2)`, which is below `e`.
-/

namespace TensorPolya

/-- `(1 + 2/D)^(D/2) < e` for every `D > 0`. -/
theorem markov_constant_lt_exp {D : ℝ} (hD : 0 < D) :
    (1 + 2 / D) ^ (D / 2) < Real.exp 1 := by
  have h2 : 0 < 2 / D := by positivity
  have hpos : 0 < 1 + 2 / D := by positivity
  rw [Real.rpow_def_of_pos hpos]
  apply Real.exp_lt_exp.mpr
  have h := Real.log_lt_sub_one_of_pos hpos (by linarith)
  have h' : Real.log (1 + 2 / D) < 2 / D := by linarith
  calc Real.log (1 + 2 / D) * (D / 2) < 2 / D * (D / 2) :=
        mul_lt_mul_of_pos_right h' (by positivity)
    _ = 1 := by field_simp

/-- The algebra behind the factor: with `L' = (1 + 2/D) L`, the quantity
`(1/(L' - L)) * (1/(1 + D/2)) * L'^(1 + D/2)` equals `(1+2/D)^(D/2) * L^(D/2)`. -/
theorem markov_factor_exact {D L : ℝ} (hD : 0 < D) (hL : 0 < L) :
    ((1 + 2 / D) * L) ^ (1 + D / 2) / ((1 + D / 2) * ((1 + 2 / D) * L - L))
      = (1 + 2 / D) ^ (D / 2) * L ^ (D / 2) := by
  have hpos : 0 < 1 + 2 / D := by positivity
  have hm : 0 < (1 + 2 / D) * L := by positivity
  rw [Real.rpow_add hm, Real.rpow_one, Real.mul_rpow hpos.le hL.le]
  have hden : (1 + D / 2) * ((1 + 2 / D) * L - L) = (1 + 2 / D) * L := by
    field_simp
    ring
  rw [hden]
  field_simp

end TensorPolya
