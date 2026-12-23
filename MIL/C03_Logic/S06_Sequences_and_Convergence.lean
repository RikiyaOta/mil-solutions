module
public import MIL.Common
public import Mathlib.Basic.Real.Basic

namespace C03S06

def ConvergesTo (s : ℕ → ℝ) (a : ℝ) :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n - a| < ε

example : (fun x y : ℝ ↦ (x + y) ^ 2) = fun x y : ℝ ↦ x ^ 2 + 2 * x * y + y ^ 2 := by
  ext
  ring

example (a b : ℝ) : |a| = |a - b + b| := by
  congr
  ring

example {a : ℝ} (h : 1 < a) : a < a * a := by
  convert! (mul_lt_mul_iff_left₀ _).2 h
  · rw [one_mul]
  exact lt_trans zero_lt_one h

theorem convergesTo_const (a : ℝ) : ConvergesTo (fun _x : ℕ ↦ a) a := by
  intro ε εpos
  use 0
  intro n nge
  rw [sub_self, abs_zero]
  apply εpos

theorem convergesTo_add {s t : ℕ → ℝ} {a b : ℝ}
      (cs : ConvergesTo s a) (ct : ConvergesTo t b) :
    ConvergesTo (fun n ↦ s n + t n) (a + b) := by
  intro ε εpos
  dsimp -- this line is not needed but cleans up the goal a bit.
  have ε2pos : 0 < ε / 2 := by linarith
  rcases cs (ε / 2) ε2pos with ⟨Ns, hs⟩
  rcases ct (ε / 2) ε2pos with ⟨Nt, ht⟩
  use max Ns Nt
  rintro n hn
  calc
    |s n + t n - (a + b)| = |(s n - a) + (t n - b)| := by congr; linarith
    _ ≤ |s n - a| + |t n - b| := by apply abs_add_le
    _ < ε / 2 + ε / 2 := by
      apply add_lt_add
      . exact hs n (le_of_max_le_left hn)
      . exact ht n (le_of_max_le_right hn)
    _ = ε := by norm_num

theorem convergesTo_mul_const {s : ℕ → ℝ} {a : ℝ} (c : ℝ) (cs : ConvergesTo s a) :
    ConvergesTo (fun n ↦ c * s n) (c * a) := by
  by_cases h : c = 0
  · convert convergesTo_const 0
    · rw [h]
      ring
    rw [h]
    ring
  have acpos : 0 < |c| := abs_pos.mpr h
  rw [ConvergesTo]
  -- | s n - a | < ε / |c| くらいまで N を十分大きく取ればOK。証明のアイデアはこれ。
  intro ε εpos
  have εcpos : 0 < ε / |c| := by exact div_pos εpos acpos
  rcases cs (ε / |c|) εcpos with ⟨N, h'⟩
  use N
  intro n hn
  calc
    |c * s n - c * a| = |c| * |s n - a| := by rw [← mul_sub, abs_mul]
    _ < |c| * (ε / |c|) := by 
      exact (mul_lt_mul_iff_of_pos_left acpos).mpr (h' n hn)
    _ = ε := by field

-- 収束する実数列は有界って主張か。
theorem exists_abs_le_of_convergesTo {s : ℕ → ℝ} {a : ℝ} (cs : ConvergesTo s a) :
    ∃ N b, ∀ n, N ≤ n → |s n| < b := by
  rcases cs 1 zero_lt_one with ⟨N, h⟩
  use N, |a| + 1
  intro n hn
  calc
    |s n| = |a + (s n - a)| := by congr; linarith
    _ ≤ |a| + |s n - a| := by apply abs_add_le
    _ < |a| + 1 := by linarith [h n hn]

theorem aux {s t : ℕ → ℝ} {a : ℝ} (cs : ConvergesTo s a) (ct : ConvergesTo t 0) :
    ConvergesTo (fun n ↦ s n * t n) 0 := by
  intro ε εpos
  dsimp
  rcases exists_abs_le_of_convergesTo cs with ⟨N₀, B, h₀⟩
  have Bpos : 0 < B := lt_of_le_of_lt (abs_nonneg _) (h₀ N₀ (le_refl _))
  have pos₀ : ε / B > 0 := div_pos εpos Bpos
  rcases ct _ pos₀ with ⟨N₁, h₁⟩ -- ここまで書かれたら、もう答えじゃん。。。
  use max N₀ N₁
  intro n hn
  calc
    |s n * t n - 0| = |s n| * |t n - 0| := by
      rw [sub_zero, sub_zero, abs_mul]
    _ < B * (ε / B) := by
      have nleN₀ : N₀ ≤ n := le_of_max_le_left hn
      have nleN₁ : N₁ ≤ n := le_of_max_le_right hn
      apply mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
      . exact h₀ n nleN₀
      . exact (h₁ n nleN₁).le
      . apply abs_nonneg
      . exact pos₀
    _ = ε := by field

theorem convergesTo_mul {s t : ℕ → ℝ} {a b : ℝ}
      (cs : ConvergesTo s a) (ct : ConvergesTo t b) :
    ConvergesTo (fun n ↦ s n * t n) (a * b) := by
  have h₁ : ConvergesTo (fun n ↦ s n * (t n + -b)) 0 := by
    apply aux cs
    convert convergesTo_add ct (convergesTo_const (-b))
    ring
  have := convergesTo_add h₁ (convergesTo_mul_const b cs)
  convert convergesTo_add h₁ (convergesTo_mul_const b cs) using 1
  · ext; ring
  ring

-- これもよくやるやつ。直感的には明らか。
-- 発想としては、収束点 a b が異なると仮定して矛盾を導く方針。
-- ε = | a - b | / 2 として、十分 n を大きくすれば、a b を中心として、
-- 領域が被らない、半径εの開円をとることができて、それぞれの中に s が入ることになるが、
-- 領域が被らないのにある1つの数列が別々の場所に行くという全くおかしな状況になるという矛盾を導く。
theorem convergesTo_unique {s : ℕ → ℝ} {a b : ℝ}
      (sa : ConvergesTo s a) (sb : ConvergesTo s b) :
    a = b := by
  by_contra abne
  have : |a - b| > 0 := by apply abs_sub_pos.mpr abne
  let ε := |a - b| / 2
  have εpos : ε > 0 := by
    change |a - b| / 2 > 0
    linarith
  rcases sa ε εpos with ⟨Na, hNa⟩
  rcases sb ε εpos with ⟨Nb, hNb⟩
  let N := max Na Nb
  have absa : |s N - a| < ε := by
    have : N ≥ Na := by apply le_max_left
    apply hNa N this
  have absb : |s N - b| < ε := by
    have : N ≥ Nb := by apply le_max_right
    apply hNb N this
  have : |a - b| < |a - b| := by
    calc
      |a - b| = |(s N - a) - (s N - b)| := by
        rw [sub_sub_sub_comm, sub_self, zero_sub, abs_neg]
      _ ≤ |s N - a| + |s N - b| := by apply abs_sub
      _ < ε + ε := by apply add_lt_add absa absb
      _ = |a - b| := by norm_num [ε]
  exact lt_irrefl _ this

section
variable {α : Type*} [LinearOrder α]

def ConvergesTo' (s : α → ℝ) (a : ℝ) :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n - a| < ε

end

