-- Modified by RikiyaOta: added my own solutions to the exercises.
module
public import MIL.Common
public import Mathlib.Basic.Real.Basic

namespace C02S04

section
variable (a b c d : ℝ)

#check (min_le_left a b : min a b ≤ a)
#check (min_le_right a b : min a b ≤ b)
#check (le_min : c ≤ a → c ≤ b → c ≤ min a b)

example : min a b = min b a := by
  apply le_antisymm
  · show min a b ≤ min b a
    apply le_min
    · apply min_le_right
    apply min_le_left
  · show min b a ≤ min a b
    apply le_min
    · apply min_le_right
    apply min_le_left

example : min a b = min b a := by
  have h : ∀ x y : ℝ, min x y ≤ min y x := by
    intro x y
    apply le_min
    apply min_le_right
    apply min_le_left
  apply le_antisymm
  apply h
  apply h

example : min a b = min b a := by
  apply le_antisymm
  repeat
    apply le_min
    apply min_le_right
    apply min_le_left

example : max a b = max b a := by
  apply le_antisymm
  all_goals
    apply max_le
    apply le_max_right
    apply le_max_left

example : min (min a b) c = min a (min b c) := by
  -- 先に補題を用意しておいたほうがいい
  -- 解説がスマートすぎた。。。
  have h₁ : ∀ x y z : ℝ , min (min x y) z ≤ min x y := by
    intro x y z
    exact min_le_left (min x y) z
  have h₂ : ∀ x y z : ℝ , min (min x y) z ≤ x := by
    intro x y z
    apply le_trans
    . apply h₁
    . apply min_le_left
  have h₃ : ∀ x y : ℝ , min x y = min y x := by
    intro x y
    apply le_antisymm
    all_goals
      apply le_min
      apply min_le_right
      apply min_le_left
  have h₄ : ∀ x y z : ℝ , min (min x y) z ≤ min y z := by
    intro x y z
    apply le_min
    . apply le_trans (min_le_left (min x y) z)
      apply min_le_right
    . apply min_le_right

  apply le_antisymm
  . apply le_min
    . apply h₂
    . apply h₄
  . apply le_min
    . rw [h₃, h₃ a b, h₃ b c]
      apply h₄
    . rw [h₃, h₃ b c]
      apply h₂

theorem aux : min a b + c ≤ min (a + c) (b + c) := by
  apply le_min
  . show min a b + c ≤ a + c
    apply add_le_add_left
    apply min_le_left
  . show min a b + c ≤ b + c
    apply add_le_add_left
    apply min_le_right

example : min a b + c = min (a + c) (b + c) := by
  apply le_antisymm
  . apply aux
  . show min (a + c) (b + c) ≤ min a b + c
    rw [← sub_add_cancel (min (a + c) (b + c)) c]
    apply add_le_add_left
    apply le_min
    . nth_rw 2 [← add_sub_cancel_right a c]
      apply add_le_add_left
      apply min_le_left
    . nth_rw 2 [← add_sub_cancel_right b c]
      apply add_le_add_left
      apply min_le_right

#check (abs_add_le : ∀ a b : ℝ, |a + b| ≤ |a| + |b|)

example : |a| - |b| ≤ |a - b| := by
  rw [← add_sub_cancel_right |a - b| |b|]
  apply sub_le_sub_right
  nth_rw 1 [← sub_add_cancel a b]
  exact abs_add_le (a - b) b
end

section
variable (w x y z : ℕ)

example (h₀ : x ∣ y) (h₁ : y ∣ z) : x ∣ z :=
  dvd_trans h₀ h₁

example : x ∣ y * x * z := by
  apply dvd_mul_of_dvd_left
  apply dvd_mul_left

example : x ∣ x ^ 2 := by
  apply dvd_mul_left

example (h : x ∣ w) : x ∣ y * (x * z) + x ^ 2 + w ^ 2 := by
  apply dvd_add
  . apply dvd_add
    . apply dvd_mul_of_dvd_right
      exact dvd_mul_right x _
    . apply dvd_mul_left
  . apply dvd_trans
    . apply h
    . apply dvd_mul_left
end

section
variable (m n : ℕ)

#check (Nat.gcd_zero_right n : Nat.gcd n 0 = n)
#check (Nat.gcd_zero_left n : Nat.gcd 0 n = n)
#check (Nat.lcm_zero_right n : Nat.lcm n 0 = 0)
#check (Nat.lcm_zero_left n : Nat.lcm 0 n = 0)

#check Nat.dvd_gcd

example : Nat.gcd m n = Nat.gcd n m := by
  apply dvd_antisymm
  . apply dvd_gcd
    . apply gcd_dvd_right
    apply gcd_dvd_left
  . apply dvd_gcd
    . apply gcd_dvd_right
    apply gcd_dvd_left
end


