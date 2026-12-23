module
public import Mathlib.Data.Nat.Prime.Basic
public import MIL.Common

section
variable {α : Type*}
variable (s t u : Set α)
open Set

example (h : s ⊆ t) : s ∩ u ⊆ t ∩ u := by
  rw [subset_def, inter_def, inter_def]
  rw [subset_def] at h
  simp only [mem_ofPred]
  rintro x ⟨xs, xu⟩
  exact ⟨h _ xs, xu⟩

example (h : s ⊆ t) : s ∩ u ⊆ t ∩ u := by
  simp only [subset_def, mem_inter_iff] at *
  rintro x ⟨xs, xu⟩
  exact ⟨h _ xs, xu⟩

example (h : s ⊆ t) : s ∩ u ⊆ t ∩ u := by
  intro x xsu
  exact ⟨h xsu.1, xsu.2⟩

example (h : s ⊆ t) : s ∩ u ⊆ t ∩ u :=
  fun _x ⟨xs, xu⟩ ↦ ⟨h xs, xu⟩

example : s ∩ (t ∪ u) ⊆ s ∩ t ∪ s ∩ u := by
  intro x hx
  have xs : x ∈ s := hx.1
  have xtu : x ∈ t ∪ u := hx.2
  rcases xtu with xt | xu
  · left
    show x ∈ s ∩ t
    exact ⟨xs, xt⟩
  · right
    show x ∈ s ∩ u
    exact ⟨xs, xu⟩

example : s ∩ (t ∪ u) ⊆ s ∩ t ∪ s ∩ u := by
  rintro x ⟨xs, xt | xu⟩
  · left; exact ⟨xs, xt⟩
  · right; exact ⟨xs, xu⟩

-- 解説は  use を使ってもっとすっきり書いてた。
example : s ∩ t ∪ s ∩ u ⊆ s ∩ (t ∪ u) := by
  rintro x (⟨xs, xt⟩ | ⟨xs, xu⟩)
  . have h : x ∈ t ∪ u := by left; exact xt
    exact ⟨xs, h⟩
  have h : x ∈ t ∪ u := by right; exact xu
  exact ⟨xs, h⟩

example : (s \ t) \ u ⊆ s \ (t ∪ u) := by
  intro x xstu
  have xs : x ∈ s := xstu.1.1
  have xnt : x ∉ t := xstu.1.2
  have xnu : x ∉ u := xstu.2
  constructor
  · exact xs
  intro xtu
  -- x ∈ t ∨ x ∈ u
  rcases xtu with xt | xu
  · show False; exact xnt xt
  · show False; exact xnu xu

example : (s \ t) \ u ⊆ s \ (t ∪ u) := by
  rintro x ⟨⟨xs, xnt⟩, xnu⟩
  use xs
  rintro (xt | xu) <;> contradiction

-- 解説はまたしても use をうまく使ってる。 Or.inl, Or.inr も参考になった。
-- 以下の僕の解答は丁寧だけど退屈。
example : s \ (t ∪ u) ⊆ (s \ t) \ u := by
  rintro x ⟨xs, xntu⟩
  have xnt : x ∉ t := by contrapose xntu; left; exact xntu
  have xnu : x ∉ u := by contrapose xntu; right; exact xntu
  have xsnt : x ∈ s \ t := by exact ⟨xs, xnt⟩
  exact ⟨xsnt, xnu⟩

example : s ∩ t = t ∩ s := by
  ext x
  simp only [mem_inter_iff]
  constructor
  · rintro ⟨xs, xt⟩; exact ⟨xt, xs⟩
  · rintro ⟨xt, xs⟩; exact ⟨xs, xt⟩

example : s ∩ t = t ∩ s :=
  Set.ext fun _x ↦ ⟨fun ⟨xs, xt⟩ ↦ ⟨xt, xs⟩, fun ⟨xt, xs⟩ ↦ ⟨xs, xt⟩⟩

example : s ∩ t = t ∩ s := by ext x; simp [and_comm]

example : s ∩ t = t ∩ s := by
  apply Subset.antisymm
  · rintro x ⟨xs, xt⟩; exact ⟨xt, xs⟩
  · rintro x ⟨xt, xs⟩; exact ⟨xs, xt⟩

example : s ∩ t = t ∩ s :=
    Subset.antisymm (fun _x ⟨xs, xt⟩ ↦ ⟨xt, xs⟩) (fun _x ⟨xt, xs⟩ ↦ ⟨xs, xt⟩)

-- この下の4つは simp だけでも解ける.

example : s ∩ (s ∪ t) = s := by
  apply Subset.antisymm
  . intro x hx
    apply mem_of_mem_inter_left hx
  intro x xs
  have xst : x ∈ s ∪ t := by left; exact xs
  exact ⟨xs, xst⟩

example : s ∪ s ∩ t = s := by
  apply Subset.antisymm
  . rintro x (xs | ⟨xs, xt⟩)
    <;> exact xs
  intro x xs
  apply mem_union_left _ xs

example : s \ t ∪ t = s ∪ t := by
  ext x
  constructor
  . rintro (xsnt | xt)
    . left; exact xsnt.1
    right; exact xt
  rintro (xs | xt)
  . by_cases ht : x ∈ t -- これ上手く使えたと思う！とはいえ、手で書いてたらすぐ思いつくんだろうな。。。
    . right; exact ht
    . left; exact ⟨xs, ht⟩
  . right; exact xt


-- あ、ここだけは simp だけでは解けない。
example : s \ t ∪ t \ s = (s ∪ t) \ (s ∩ t) := by
  ext x
  constructor
  . rintro (xsnt | xtns)
    -- 同じこと繰り返してるな。まとめられないか？？？
    . have xs : x ∈ s := xsnt.left
      have xsort : x ∈ s ∪ t := by left; exact xs
      have xnt : x ∉ t := xsnt.right
      have xnsandt : x ∉ s ∩ t := by contrapose xnt; exact xnt.right
      exact ⟨xsort, xnsandt⟩
    . have xt : x ∈ t := xtns.left
      have xsort : x ∈ s ∪ t := by right; exact xt
      have xns : x ∉ s := xtns.right
      have xnsandt : x ∉ s ∩ t := by contrapose xns; exact xns.left
      exact ⟨xsort, xnsandt⟩
  rintro ⟨xscupt, xnscapt⟩
  by_cases h : x ∈ s
  . left
    have h' : x ∉ t := by
      by_contra h'
      exact xnscapt ⟨h, h'⟩
    exact ⟨h, h'⟩
  right
  have h' : x ∈ t := by
    rcases xscupt with xs | xt
    . contradiction
    exact xt
  exact ⟨h', h⟩

-- 解説を見て、rintro での分解と use の使い方がまだ上手くできていないと感じた。
-- 解説を見た上で、もう一度自力で解いてみる。
example : s \ t ∪ t \ s = (s ∪ t) \ (s ∩ t) := by
  ext x
  constructor
  . rintro (⟨xs, xnt⟩ | ⟨xt, xns⟩)
    . constructor
      . left; exact xs
      rintro ⟨_, xt⟩ -- x ∈ s ∩ t -> False を分解している！
      contradiction
    . constructor
      . right; exact xt
      rintro ⟨xs, _⟩
      contradiction
  rintro ⟨xs | xt, xnst⟩
  . left
    use xs
    intro xt
    apply xnst
    exact ⟨xs, xt⟩
  right
  use xt
  intro xs
  apply xnst
  exact ⟨xs, xt⟩

def evens : Set ℕ :=
  { n | Even n }

def odds : Set ℕ :=
  { n | ¬Even n }

example : evens ∪ odds = univ := by
  rw [evens, odds]
  ext n
  simp [-Nat.not_even_iff_odd]
  apply Classical.em

example (x : ℕ) (h : x ∈ (∅ : Set ℕ)) : False :=
  h

example (x : ℕ) : x ∈ (univ : Set ℕ) :=
  trivial

#check Nat.Prime.eq_two_or_odd 
#check Nat.odd_iff

example : { n | Nat.Prime n } ∩ { n | n > 2 } ⊆ { n | ¬Even n } := by
  rintro n ⟨np, ngt2⟩
  simp at *
  have : n % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd np with n2 | nodd
    . rw [n2] at ngt2; contradiction
    . exact nodd
  exact Nat.odd_iff.mpr this

#print Prime

#print Nat.Prime

example (n : ℕ) : Prime n ↔ Nat.Prime n :=
  Nat.prime_iff.symm

example (n : ℕ) (h : Prime n) : Nat.Prime n := by
  rw [Nat.prime_iff]
  exact h

example (n : ℕ) (h : Prime n) : Nat.Prime n := by
  rwa [Nat.prime_iff]

end

section

variable (s t : Set ℕ)

example (h₀ : ∀ x ∈ s, ¬Even x) (h₁ : ∀ x ∈ s, Prime x) : ∀ x ∈ s, ¬Even x ∧ Prime x := by
  intro x xs
  constructor
  · apply h₀ x xs
  apply h₁ x xs

example (h : ∃ x ∈ s, ¬Even x ∧ Prime x) : ∃ x ∈ s, Prime x := by
  rcases h with ⟨x, xs, _, prime_x⟩
  use x, xs

section
variable (ssubt : s ⊆ t)

example (h₀ : ∀ x ∈ t, ¬Even x) (h₁ : ∀ x ∈ t, Prime x) : ∀ x ∈ s, ¬Even x ∧ Prime x := by
  intro x xs
  have xt : x ∈ t := ssubt xs
  constructor
  . exact h₀ x xt
  exact h₁ x xt

example (h : ∃ x ∈ s, ¬Even x ∧ Prime x) : ∃ x ∈ t, Prime x := by
  rcases h with ⟨x, xs, _, xp⟩
  use x
  constructor
  . exact ssubt xs
  exact xp

end

end

section
variable {α I : Type*}
variable (A B : I → Set α)
variable (s : Set α)

open Set

example : (s ∩ ⋃ i, A i) = ⋃ i, A i ∩ s := by
  ext x
  simp only [mem_inter_iff, mem_iUnion]
  constructor
  · rintro ⟨xs, ⟨i, xAi⟩⟩
    exact ⟨i, xAi, xs⟩
  rintro ⟨i, xAi, xs⟩
  exact ⟨xs, ⟨i, xAi⟩⟩

example : (⋂ i, A i ∩ B i) = (⋂ i, A i) ∩ ⋂ i, B i := by
  ext x
  simp only [mem_inter_iff, mem_iInter]
  constructor
  · intro h
    constructor
    · intro i
      exact (h i).1
    intro i
    exact (h i).2
  rintro ⟨h1, h2⟩ i
  constructor
  · exact h1 i
  exact h2 i


example : (s ∪ ⋂ i, A i) = ⋂ i, A i ∪ s := by
  ext x
  simp
  constructor
  . rintro (xs | xA)
    . intro i
      right; exact xs
    intro i
    left
    exact xA i
  intro h
  by_cases xs : x ∈ s
  . left; exact xs
  right
  intro i
  rcases h i with xAi | xs'
  . exact xAi
  contradiction

def primes : Set ℕ :=
  { x | Nat.Prime x }

example : (⋃ p ∈ primes, { x | p ^ 2 ∣ x }) = { x | ∃ p ∈ primes, p ^ 2 ∣ x } :=by
  ext
  rw [mem_iUnion₂]
  simp

example : (⋃ p ∈ primes, { x | p ^ 2 ∣ x }) = { x | ∃ p ∈ primes, p ^ 2 ∣ x } := by
  ext
  simp

example : (⋂ p ∈ primes, { x | ¬p ∣ x }) ⊆ { x | x = 1 } := by
  intro x
  contrapose!
  simp
  apply Nat.exists_prime_and_dvd

#check eq_univ_of_forall
#check Nat.exists_infinite_primes
example : (⋃ p ∈ primes, { x | x ≤ p }) = univ := by
  apply eq_univ_of_forall
  intro x
  simp
  rcases Nat.exists_infinite_primes x with ⟨p, xlep, pp⟩
  use p, pp

end

section

open Set

variable {α : Type*} (s : Set (Set α))

example : ⋃₀ s = ⋃ t ∈ s, t := by
  ext x
  rw [mem_iUnion₂]
  simp

example : ⋂₀ s = ⋂ t ∈ s, t := by
  ext x
  rw [mem_iInter₂]
  rfl

end

