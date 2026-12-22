module
public import MIL.Common
public import Mathlib.Basic.Real.Basic

namespace C03S05

section

variable {x y : ℝ}

example (h : y > x ^ 2) : y > 0 ∨ y < -1 := by
  left
  linarith [pow_two_nonneg x]

example (h : -y > x ^ 2 + 1) : y > 0 ∨ y < -1 := by
  right
  linarith [pow_two_nonneg x]

example (h : y > 0) : y > 0 ∨ y < -1 :=
  Or.inl h

example (h : y < -1) : y > 0 ∨ y < -1 :=
  Or.inr h

example : x < |y| → x < y ∨ x < -y := by
  rcases le_or_gt 0 y with h | h
  · rw [abs_of_nonneg h]
    intro h; left; exact h
  · rw [abs_of_neg h]
    intro h; right; exact h

example : x < |y| → x < y ∨ x < -y := by
  cases le_or_gt 0 y
  case inl h =>
    rw [abs_of_nonneg h]
    intro h; left; exact h
  case inr h =>
    rw [abs_of_neg h]
    intro h; right; exact h

example : x < |y| → x < y ∨ x < -y := by
  cases le_or_gt 0 y
  next h =>
    rw [abs_of_nonneg h]
    intro h; left; exact h
  next h =>
    rw [abs_of_neg h]
    intro h; right; exact h

example : x < |y| → x < y ∨ x < -y := by
  match le_or_gt 0 y with
    | Or.inl h =>
      rw [abs_of_nonneg h]
      intro h; left; exact h
    | Or.inr h =>
      rw [abs_of_neg h]
      intro h; right; exact h

namespace MyAbs

theorem le_abs_self (x : ℝ) : x ≤ |x| := by
  cases le_or_gt 0 x
  case inl h =>
    rw [abs_of_nonneg h]
  case inr h =>
    rw [abs_of_neg h]
    linarith

theorem neg_le_abs (x : ℝ) : -x ≤ |x| := by
  cases le_or_gt 0 x
  case inl h =>
    rw [abs_of_nonneg h]
    linarith
  case inr h =>
    rw [abs_of_neg h]

theorem abs_add_le (x y : ℝ) : |x + y| ≤ |x| + |y| := by
  apply abs_le.mpr
  constructor
  . apply neg_le_of_neg_le
    rw [neg_add]
    exact add_le_add (neg_le_abs x) (neg_le_abs y)
  exact add_le_add (le_abs_self x) (le_abs_self y)

theorem lt_abs : x < |y| ↔ x < y ∨ x < -y := by
  constructor
  . cases le_or_gt 0 y
    case inl h =>
      rw [abs_of_nonneg h]
      intro h; left; exact h
    case inr h =>
      rw [abs_of_neg h]
      intro h; right; exact h
  intro h
  rcases h with h | h
  . exact lt_of_lt_of_le h (le_abs_self y)
  . exact lt_of_lt_of_le h (neg_le_abs y)


theorem abs_lt : |x| < y ↔ -y < x ∧ x < y := by
  constructor
  . cases le_or_gt 0 x
    case inl h =>
      intro h'
      rw [abs_of_nonneg h] at h'
      constructor <;> linarith
    case inr h =>
      intro h'
      rw [abs_of_neg h] at h'
      constructor <;> linarith
  rintro ⟨h1, h2⟩
  cases le_or_gt 0 x
  case inl h =>
    rw [abs_of_nonneg h]
    exact h2
  case inr h =>
    rw [abs_of_neg h]
    linarith

end MyAbs

end

example {x : ℝ} (h : x ≠ 0) : x < 0 ∨ x > 0 := by
  rcases lt_trichotomy x 0 with xlt | xeq | xgt
  · left
    exact xlt
  · contradiction
  · right; exact xgt

example {m n k : ℕ} (h : m ∣ n ∨ m ∣ k) : m ∣ n * k := by
  rcases h with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [mul_assoc]
    apply dvd_mul_right
  · rw [mul_comm, mul_assoc]
    apply dvd_mul_right

example {z : ℝ} (h : ∃ x y, z = x ^ 2 + y ^ 2 ∨ z = x ^ 2 + y ^ 2 + 1) : z ≥ 0 := by
  rcases h with ⟨x, y, h1 | h2⟩ <;> linarith [pow_two_nonneg x, pow_two_nonneg y]
  -- h1, h2 は使わないし、rfl にしてしまってもいい。

example {x : ℝ} (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have h1 : (x - 1) * (x + 1) = 0 := by linarith
  rcases eq_zero_or_eq_zero_of_mul_eq_zero h1
  . left; linarith
  . right; linarith

-- 解説よりよっぽどきれいな解答だと思う。
example {x y : ℝ} (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  have : (x - y) * (x + y) = 0 := by linarith
  rcases eq_zero_or_eq_zero_of_mul_eq_zero this
  . left; linarith
  . right; linarith

section
variable {R : Type*} [CommRing R] [IsDomain R]
variable (x y : R)

-- linarith は大小関係を使うのでそのまま証明が使えなかった。
-- だから解説は linarith 使ってなかったのか。やられた。
example (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have h1 : (x - 1) * (x + 1) = 0 := by linear_combination h
  rcases eq_zero_or_eq_zero_of_mul_eq_zero h1 with inl | inr
  . left; linear_combination inl
  . right; linear_combination inr

example (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  have : (x - y) * (x + y) = 0 := by linear_combination h
  rcases eq_zero_or_eq_zero_of_mul_eq_zero this with inl | inr
  . left; linear_combination inl
  . right; linear_combination inr

end

example (P : Prop) : ¬¬P → P := by
  intro h
  cases em P
  · assumption
  · contradiction

example (P : Prop) : ¬¬P → P := by
  intro h
  by_cases h' : P
  · assumption
  contradiction

example (P Q : Prop) : P → Q ↔ ¬P ∨ Q := by
  constructor
  . intro h
    by_cases h' : P
    . right
      exact h h'
    left
    exact h'
  rintro (h1 | h2)
  . intro
    contradiction
  use fun P ↦ h2

