import TensorPolya.Markov
import TensorPolya.Telescoping

/-!
# The abstract lifting theorem

`Rm n g Λ` stands for the Riesz mean of order `g` of the Dirichlet Laplacian on `Ω^n`,
`N n Λ` for its counting function, `V` for the volume of `Ω`.
The analytic inputs are *hypotheses* (fields of `TensorData`); everything that combines
them into the sharp Polya inequality for all `n ≥ n₀` and all `Λ > 0` is proved.
-/

namespace TensorPolya

open Real Finset

/-- The Jensen point `E S` for the Beta law occurring in the lift from `R_1` to `R_g`. -/
noncomputable def theta (d g : ℝ) : ℝ := (2 + d / 2) / (g + 1 + d / 2)

/-- The deficit factor `1 - c / (1 + √u)`. -/
noncomputable def deficit (c u : ℝ) : ℝ := 1 - c / (1 + √u)

theorem deficit_nonneg {c u : ℝ} (hc1 : c ≤ 1) : 0 ≤ deficit c u := by
  unfold deficit
  have h : 0 ≤ √u := sqrt_nonneg u
  have : c / (1 + √u) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

theorem deficit_mono {c u v : ℝ} (hc : 0 ≤ c) (h : u ≤ v) : deficit c u ≤ deficit c v := by
  unfold deficit
  have h1 : √u ≤ √v := sqrt_le_sqrt h
  have h0 : 0 ≤ √u := sqrt_nonneg u
  have := div_le_div_of_nonneg_left hc (by linarith : 0 < 1 + √u) (by linarith : 1 + √u ≤ 1 + √v)
  linarith

theorem deficit_le_exp (c u : ℝ) : deficit c u ≤ exp (-(c / (1 + √u))) := by
  unfold deficit; linarith [add_one_le_exp (-(c / (1 + √u)))]

/-- The semiclassical (Weyl) counting function of the `n`-fold product. -/
noncomputable def weyl (d V : ℝ) (n : ℕ) (Λ : ℝ) : ℝ :=
  LT 0 (n * d) * V ^ n * Λ ^ (n * d / 2)

/-- (A1): the uniform first-Riesz-mean deficit for one factor. -/
def UniformDeficit (d V c : ℝ) (R : ℝ → ℝ → ℝ) : Prop :=
  ∀ u, 0 < u → R 1 u ≤ LT 1 d * V * u ^ (1 + d / 2) * deficit c u

/-- (A2), conclusion: the lifted deficit for all orders `g ≥ 1`. -/
def LiftedDeficit (d V c : ℝ) (R : ℝ → ℝ → ℝ) : Prop :=
  ∀ g, 1 ≤ g → ∀ τ, 0 < τ →
    R g τ ≤ LT g d * V * τ ^ (g + d / 2) * deficit c (theta d g * τ)

/-- The spectral data of all tensor powers of one domain, with the analytic inputs. -/
structure TensorData (d V c : ℝ) where
  /-- Riesz means of the `n`-fold product -/
  Rm : ℕ → ℝ → ℝ → ℝ
  /-- counting function of the `n`-fold product -/
  N : ℕ → ℝ → ℝ
  /-- the empty product has spectrum `{0}` -/
  unit : ∀ g Λ, 0 < Λ → Rm 0 g Λ = Λ ^ g
  /-- slicing: a one-factor bound valid on `(0, Λ]` integrates against the other factors -/
  slice : ∀ (n : ℕ) (g K Λ : ℝ), 1 ≤ g → 0 < Λ → 0 ≤ K →
    (∀ τ, 0 < τ → τ ≤ Λ → Rm 1 g τ ≤ K * τ ^ (g + d / 2)) →
    Rm (n + 1) g Λ ≤ K * Rm n (g + d / 2) Λ
  /-- Markov (Chebyshev): `(L' - Λ) N(Λ) ≤ R_1(L')` -/
  markov : ∀ (n : ℕ) (Λ L' : ℝ), 0 < Λ → Λ < L' → N n Λ ≤ Rm n 1 L' / (L' - Λ)
  /-- (A1) -/
  a1 : UniformDeficit d V c (Rm 1)
  /-- (A2): the Beta-Jensen lift -/
  a2 : UniformDeficit d V c (Rm 1) → LiftedDeficit d V c (Rm 1)
  /-- (A3): above `A n^3` the boundary remainder is `O(1)` against a deficit linear in `n`,
  both measured in the same nonnegative boundary unit `B n Λ` -/
  a3 : ∀ A : ℝ, 0 < A → ∃ (κ C' : ℝ) (n₁ : ℕ) (B : ℕ → ℝ → ℝ), 0 < κ ∧
    (∀ n Λ, 0 < Λ → 0 ≤ B n Λ) ∧
    ∀ n : ℕ, n₁ ≤ n → ∀ Λ : ℝ, A * (n : ℝ) ^ 3 ≤ Λ →
      N n Λ ≤ weyl d V n Λ + (C' - κ * n) * B n Λ

variable {d V c : ℝ}

/-- `∏_{j<m} LT (g + j d/2) d = LT g (m d)`. -/
theorem prod_LT_general {g : ℝ} (hd : 0 ≤ d) (hg : 0 ≤ g) (m : ℕ) :
    ∏ j ∈ range m, LT (g + j * d / 2) d = LT g (m * d) := by
  induction m with
  | zero => simp [LT_zero_right hg]
  | succ m ih =>
    rw [prod_range_succ, ih, LT_mul hg (by positivity)]
    push_cast; congr 1; ring

/-- Laptev's induction carrying the deficit of every factor. -/
theorem laptev_induction (T : TensorData d V c) (hd : 2 ≤ d) (hV : 0 < V) (hc0 : 0 < c)
    (hc1 : c ≤ 1) {Λ : ℝ} (hΛ : 0 < Λ) (m : ℕ) : ∀ g, 1 ≤ g →
    T.Rm m g Λ ≤ (∏ j ∈ range m, LT (g + j * d / 2) d * V * deficit c (theta d (g + j * d / 2) * Λ))
      * Λ ^ (g + m * d / 2) := by
  induction m with
  | zero => intro g _; simp [T.unit g Λ hΛ]
  | succ m ih =>
    intro g hg
    have hLT : 0 < LT g d := LT_pos (by linarith) (by linarith)
    have hθ : 0 ≤ theta d g := by unfold theta; positivity
    have hK : 0 ≤ LT g d * V * deficit c (theta d g * Λ) :=
      mul_nonneg (by positivity) (deficit_nonneg hc1)
    have h1 := T.slice m g _ Λ hg hΛ hK (fun τ hτ hτΛ => by
      have h := T.a2 T.a1 g hg τ hτ
      have hmon := deficit_mono hc0.le (mul_le_mul_of_nonneg_left hτΛ hθ)
      have hp : 0 ≤ LT g d * V * τ ^ (g + d / 2) := by positivity
      calc T.Rm 1 g τ ≤ LT g d * V * τ ^ (g + d / 2) * deficit c (theta d g * τ) := h
        _ ≤ LT g d * V * τ ^ (g + d / 2) * deficit c (theta d g * Λ) :=
            mul_le_mul_of_nonneg_left hmon hp
        _ = _ := by ring)
    have h2 := mul_le_mul_of_nonneg_left (ih (g + d / 2) (by linarith)) hK
    refine (h1.trans h2).trans (le_of_eq ?_)
    rw [prod_range_succ']
    have e1 : ∀ j : ℕ, g + d / 2 + (j : ℝ) * d / 2 = g + ((j + 1 : ℕ) : ℝ) * d / 2 := by
      intro j; push_cast; ring
    have e2 : g + d / 2 + (m : ℝ) * d / 2 = g + ((m + 1 : ℕ) : ℝ) * d / 2 := e1 m
    simp only [e1]
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    ring

/-- `θ` at the `j`-th step is at most `3/(j+1)`. -/
theorem theta_le (hd : 2 ≤ d) (j : ℕ) : theta d (1 + j * d / 2) ≤ 3 / (j + 1) := by
  unfold theta
  have hj : (0 : ℝ) ≤ j := by positivity
  have hden : 0 < 1 + (j : ℝ) * d / 2 + 1 + d / 2 := by positivity
  rw [div_le_div_iff₀ hden (by positivity)]
  nlinarith [mul_nonneg hj (by linarith : (0 : ℝ) ≤ d - 2)]

/-- Lower bound for the accumulated deficit: at least half of the factors contribute
at least `1/(1 + √(12 Λ/n))` each. -/
theorem deficit_sum_lower (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) {Λ L' : ℝ} (hΛ : 0 < Λ)
    (hL' : L' ≤ 2 * Λ) (hL0 : 0 < L') :
    (n : ℝ) / 2 * (1 / (1 + √(12 * Λ / n)))
      ≤ ∑ j ∈ range n, 1 / (1 + √(theta d (1 + j * d / 2) * L')) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : Ico (n / 2) n ⊆ range n := fun j hj => mem_range.mpr (mem_Ico.mp hj).2
  have hterm : ∀ j ∈ Ico (n / 2) n,
      1 / (1 + √(12 * Λ / n)) ≤ 1 / (1 + √(theta d (1 + j * d / 2) * L')) := by
    intro j hj
    have hj1 : n / 2 ≤ j := (mem_Ico.mp hj).1
    have hj2 : (n : ℝ) ≤ 2 * (j + 1) := by
      have : n ≤ 2 * (j + 1) := by omega
      exact_mod_cast this
    have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hle : theta d (1 + j * d / 2) * L' ≤ 12 * Λ / n := by
      calc theta d (1 + j * d / 2) * L' ≤ 3 / (j + 1) * (2 * Λ) :=
            mul_le_mul (theta_le hd j) hL' hL0.le (by positivity)
        _ = 6 * Λ / (j + 1) := by ring
        _ ≤ 12 * Λ / n := by
            rw [div_le_div_iff₀ hj0 hn0]; nlinarith
    exact one_div_le_one_div_of_le (by positivity) (by linarith [sqrt_le_sqrt hle])
  have hcard : (n : ℝ) / 2 ≤ ((Ico (n / 2) n).card : ℝ) := by
    rw [Nat.card_Ico]
    have : n ≤ 2 * (n - n / 2) := by omega
    have : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  calc (n : ℝ) / 2 * (1 / (1 + √(12 * Λ / n)))
      ≤ ((Ico (n / 2) n).card : ℝ) * (1 / (1 + √(12 * Λ / n))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _j ∈ Ico (n / 2) n, 1 / (1 + √(12 * Λ / n)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Ico (n / 2) n, 1 / (1 + √(theta d (1 + j * d / 2) * L')) := sum_le_sum hterm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)

theorem LT_one {D : ℝ} (hD : 0 ≤ D) : LT 1 D = LT 0 D / (1 + D / 2) := by
  unfold LT
  have h2 : Gamma ((1 : ℝ) + 1) = 1 := by
    rw [Gamma_add_one one_ne_zero, Gamma_one, one_mul]
  have h3 : Gamma ((1 : ℝ) + 1 + D / 2) = (1 + D / 2) * Gamma (1 + D / 2) := by
    rw [show (1 : ℝ) + 1 + D / 2 = (1 + D / 2) + 1 by ring, Gamma_add_one (by positivity)]
  rw [h2, h3, zero_add, Gamma_one]
  have : Gamma (1 + D / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have h4 : ((4 : ℝ) * π) ^ (D / 2) ≠ 0 := (rpow_pos_of_pos (by positivity) _).ne'
  field_simp

/-- Counting bound with the accumulated deficit, before choosing a regime. -/
theorem counting_bound (T : TensorData d V c) (hd : 2 ≤ d) (hV : 0 < V) (hc0 : 0 < c)
    (hc1 : c ≤ 1) {n : ℕ} (hn : 1 ≤ n) {Λ : ℝ} (hΛ : 0 < Λ) :
    T.N n Λ ≤ weyl d V n Λ
      * exp (1 - c * ((n : ℝ) / 2 * (1 / (1 + √(12 * Λ / n))))) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set D : ℝ := n * d with hDdef
  have hD : 2 ≤ D := by rw [hDdef]; nlinarith
  have hD0 : 0 < D := by linarith
  set L' : ℝ := (1 + 2 / D) * Λ with hL'def
  have h2D : 0 < 2 / D := by positivity
  have h2D1 : 2 / D ≤ 1 := by rw [div_le_one hD0]; exact hD
  have hlt : Λ < L' := by rw [hL'def]; nlinarith
  have hle : L' ≤ 2 * Λ := by rw [hL'def]; nlinarith
  have hL0 : 0 < L' := by linarith
  have hR := laptev_induction T hd hV hc0 hc1 hL0 n 1 le_rfl
  have hLT0 : 0 < LT 0 D := LT_pos le_rfl hD0.le
  have hLT1 : 0 < LT 1 D := LT_pos zero_le_one hD0.le
  set S : ℝ := ∑ j ∈ range n, 1 / (1 + √(theta d (1 + j * d / 2) * L')) with hS
  have hprod : (∏ j ∈ range n,
        LT (1 + j * d / 2) d * V * deficit c (theta d (1 + j * d / 2) * L'))
      ≤ LT 1 D * V ^ n * exp (-(c * S)) := by
    rw [prod_mul_distrib, prod_mul_distrib, prod_LT_general (by linarith) zero_le_one,
      prod_const, card_range]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∏ j ∈ range n, deficit c (theta d (1 + j * d / 2) * L')
        ≤ ∏ j ∈ range n, exp (-(c / (1 + √(theta d (1 + j * d / 2) * L')))) :=
          prod_le_prod₀ (fun _ _ => deficit_nonneg hc1) (fun _ _ => deficit_le_exp _ _)
      _ = exp (-(c * S)) := by
          rw [← exp_sum, sum_neg_distrib, hS, mul_sum]
          simp only [mul_one_div]
  have hS' := deficit_sum_lower hd hn hΛ hle hL0
  rw [← hS] at hS'
  have hdiff : 0 < L' - Λ := by linarith
  have hexpo : (1 : ℝ) + n * d / 2 = 1 + D / 2 := by rw [hDdef]
  have hpow : 0 < L' ^ (1 + D / 2) := by positivity
  have hfac := markov_factor_exact hD0 hΛ
  rw [← hL'def] at hfac
  have hmc := markov_constant_lt_exp hD0
  have hΛp : 0 < Λ ^ (D / 2) := by positivity
  have hVn : 0 < V ^ n := by positivity
  calc T.N n Λ ≤ T.Rm n 1 L' / (L' - Λ) := T.markov n Λ L' hΛ hlt
    _ ≤ (LT 1 D * V ^ n * exp (-(c * S)) * L' ^ (1 + D / 2)) / (L' - Λ) := by
        rw [hexpo] at hR
        gcongr
        exact hR.trans (mul_le_mul_of_nonneg_right hprod hpow.le)
    _ = LT 0 D * V ^ n * exp (-(c * S))
          * (L' ^ (1 + D / 2) / ((1 + D / 2) * (L' - Λ))) := by
        rw [LT_one hD0.le]; field_simp
    _ = LT 0 D * V ^ n * Λ ^ (D / 2) * ((1 + 2 / D) ^ (D / 2) * exp (-(c * S))) := by
        rw [hfac]; ring
    _ ≤ LT 0 D * V ^ n * Λ ^ (D / 2)
          * (exp 1 * exp (-(c * ((n : ℝ) / 2 * (1 / (1 + √(12 * Λ / n))))))) := by
        gcongr
    _ = _ := by
        rw [← exp_add]; unfold weyl; rw [hDdef]; ring_nf

/-- The dimension-free constant `c_d = 1/(4 √12)`. -/
noncomputable def cdim : ℝ := 1 / (4 * √12)

/-- **Regime A.** With `A = c² c_d² / 2` and `n ≥ 1/(c c_d)`, sharp Polya holds for
`0 < Λ ≤ A n³`. -/
theorem regime_A (T : TensorData d V c) (hd : 2 ≤ d) (hV : 0 < V) (hc0 : 0 < c)
    (hc1 : c ≤ 1) {n : ℕ} (hn : 1 / (c * cdim) ≤ n) {Λ : ℝ} (hΛ : 0 < Λ)
    (hA : Λ ≤ c ^ 2 * cdim ^ 2 / 2 * (n : ℝ) ^ 3) :
    T.N n Λ ≤ weyl d V n Λ := by
  have h12 : (0 : ℝ) < √12 := by positivity
  have h12s : √12 ^ 2 = (12 : ℝ) := sq_sqrt (by norm_num)
  have h12l : (1 : ℝ) ≤ √12 := by
    rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt (by norm_num)
  have hcd : 0 < cdim := by unfold cdim; positivity
  have hcds : cdim ^ 2 = 1 / 192 := by
    unfold cdim; rw [div_pow, mul_pow, h12s]; norm_num
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hnN : 1 ≤ n := by exact_mod_cast hn0
  have hcn : 4 ≤ c * n := by
    have h1 : 1 / (c * cdim) = 4 * √12 / c := by unfold cdim; field_simp
    rw [h1, div_le_iff₀ hc0] at hn
    nlinarith
  have hsq : √(12 * Λ / n) ≤ c * n / 4 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn0]
    rw [hcds] at hA
    have : 0 ≤ c ^ 2 * (n : ℝ) ^ 3 := by positivity
    nlinarith
  have hkey : 1 ≤ c * ((n : ℝ) / 2 * (1 / (1 + √(12 * Λ / n)))) := by
    have hs := sqrt_nonneg (12 * Λ / n)
    have e : c * ((n : ℝ) / 2 * (1 / (1 + √(12 * Λ / n))))
        = (c * n / 2) / (1 + √(12 * Λ / n)) := by ring
    rw [e, le_div_iff₀ (by linarith)]
    linarith
  have hb := counting_bound T hd hV hc0 hc1 hnN hΛ
  have hw : 0 ≤ weyl d V n Λ := by
    unfold weyl
    have := (LT_pos (g := 0) (m := n * d) le_rfl (by positivity)).le
    positivity
  refine hb.trans ?_
  calc weyl d V n Λ * exp (1 - c * ((n : ℝ) / 2 * (1 / (1 + √(12 * Λ / n)))))
      ≤ weyl d V n Λ * 1 :=
        mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (by linarith)) hw
    _ = _ := mul_one _

/-- **Abstract lifting theorem.** From (A1), (A2), (A3) and the elementary product
structure, sharp Polya holds for all sufficiently high tensor powers at all energies. -/
theorem tensor_power_polya (T : TensorData d V c) (hd : 2 ≤ d) (hV : 0 < V) (hc0 : 0 < c)
    (hc1 : c ≤ 1) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ Λ : ℝ, 0 < Λ →
      T.N n Λ ≤ weyl d V n Λ := by
  have hcd : 0 < cdim := by unfold cdim; positivity
  have hApos : 0 < c ^ 2 * cdim ^ 2 / 2 := by positivity
  obtain ⟨κ, C', n₁, B, hκ, hB, h3⟩ := T.a3 _ hApos
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (1 / (c * cdim))
  obtain ⟨n₃, hn₃⟩ := exists_nat_ge (C' / κ)
  refine ⟨max n₁ (max n₂ n₃), fun n hn Λ hΛ => ?_⟩
  have h1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have h2 : (n₂ : ℝ) ≤ n := by
    exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have h4 : (n₃ : ℝ) ≤ n := by
    exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  rcases le_total Λ (c ^ 2 * cdim ^ 2 / 2 * (n : ℝ) ^ 3) with h | h
  · exact regime_A T hd hV hc0 hc1 (hn₂.trans h2) hΛ h
  · have hC : C' ≤ κ * n := by
      have := hn₃.trans h4
      rwa [div_le_iff₀ hκ, mul_comm] at this
    have hneg : (C' - κ * n) * B n Λ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (hB n Λ hΛ)
    linarith [h3 n h1 Λ h]

end TensorPolya
