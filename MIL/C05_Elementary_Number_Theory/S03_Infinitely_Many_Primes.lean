module
public import Mathlib.Data.Nat.Prime.Basic
public import MIL.Common

open BigOperators

namespace C05S03

theorem two_le {m : ℕ} (h0 : m ≠ 0) (h1 : m ≠ 1) : 2 ≤ m := by
  cases m; contradiction
  case succ m =>
    cases m; contradiction
    repeat apply Nat.succ_le_succ
    apply zero_le

example {m : ℕ} (h0 : m ≠ 0) (h1 : m ≠ 1) : 2 ≤ m := by
  by_contra h
  push Not at h
  interval_cases m <;> contradiction

example {m : ℕ} (h0 : m ≠ 0) (h1 : m ≠ 1) : 2 ≤ m := by
  by_contra h
  push Not at h
  revert h0 h1
  revert h m
  decide

theorem exists_prime_factor {n : Nat} (h : 2 ≤ n) : ∃ p : Nat, p.Prime ∧ p ∣ n := by
  by_cases np : n.Prime
  · use n, np
  induction' n using Nat.strong_induction_on with n ih
  rw [Nat.prime_def_lt] at np
  push Not at np
  rcases np h with ⟨m, mltn, mdvdn, mne1⟩
  have : m ≠ 0 := by
    intro mz
    rw [mz, zero_dvd_iff] at mdvdn
    linarith
  have mgt2 : 2 ≤ m := two_le this mne1
  by_cases mp : m.Prime
  · use m, mp
  · rcases ih m mltn mgt2 mp with ⟨p, pp, pdvd⟩
    use p, pp
    apply pdvd.trans mdvdn

#check Nat.factorial_pos
#check Nat.dvd_factorial
#check Nat.dvd_sub
theorem primes_infinite : ∀ n, ∃ p > n, Nat.Prime p := by
  intro n
  have : 2 ≤ Nat.factorial n + 1 := by
    have : 1 ≤ Nat.factorial n := Nat.one_le_of_lt (Nat.factorial_pos n)
    exact Nat.le_add_of_sub_le this
  rcases exists_prime_factor this with ⟨p, pp, pdvd⟩
  refine ⟨p, ?_, pp⟩
  show p > n
  by_contra! ple
  have : p ∣ Nat.factorial n := by
    exact Nat.dvd_factorial (Nat.Prime.pos pp) ple
  have : p ∣ 1 := by
    rw [← Nat.add_sub_cancel_right 1 (Nat.factorial n), add_comm]
    exact Nat.dvd_sub pdvd this
  show False
  exact Nat.Prime.not_dvd_one pp this

open Finset

section
variable {α : Type*} [DecidableEq α] (r s t : Finset α)

example : r ∩ (s ∪ t) ⊆ r ∩ s ∪ r ∩ t := by
  rw [subset_iff] -- ここなくても通るな。
  intro x
  -- 有限集合と普通の集合はLeanでの実態が異なるので、ちゃんと展開してあげないといけない。
  rw [mem_inter, mem_union, mem_union, mem_inter, mem_inter]
  tauto

example : r ∩ (s ∪ t) ⊆ r ∩ s ∪ r ∩ t := by
  simp [subset_iff]
  intro x
  tauto

example : r ∩ s ∪ r ∩ t ⊆ r ∩ (s ∪ t) := by
  simp [subset_iff]
  intro x
  tauto

example : r ∩ s ∪ r ∩ t = r ∩ (s ∪ t) := by
  ext x
  simp
  tauto

end

section
variable {α : Type*} [DecidableEq α] (r s t : Finset α)

example : (r ∪ s) ∩ (r ∪ t) = r ∪ s ∩ t := by
  ext x; simp; tauto

example : (r \ s) \ t = r \ (s ∪ t) := by
  ext x; simp; tauto

end

example (s : Finset ℕ) (n : ℕ) (h : n ∈ s) : n ∣ ∏ i ∈ s, i :=
  Finset.dvd_prod_of_mem _ h

theorem _root_.Nat.Prime.eq_of_dvd_of_prime {p q : ℕ}
      (prime_p : Nat.Prime p) (prime_q : Nat.Prime q) (h : p ∣ q) :
    p = q := by
  rcases prime_q.eq_one_or_self_of_dvd p h
  . linarith [prime_p.two_le]
  assumption

#check Finset.prod_empty
theorem mem_of_dvd_prod_primes {s : Finset ℕ} {p : ℕ} (prime_p : p.Prime) :
    (∀ n ∈ s, Nat.Prime n) → (p ∣ ∏ n ∈ s, n) → p ∈ s := by
  intro h₀ h₁
  induction' s using Finset.induction_on with a s ans ih
  · simp at h₁
    linarith [prime_p.two_le]
  simp [Finset.prod_insert ans, prime_p.dvd_mul] at h₀ h₁
  rw [mem_insert]
  obtain ⟨prime_a, prime_s⟩ := h₀
  rcases h₁ with pdiva | pdivprods
  . left
    exact Nat.Prime.eq_of_dvd_of_prime prime_p prime_a pdiva
  right
  exact ih prime_s pdivprods

example (s : Finset ℕ) (x : ℕ) : x ∈ s.filter Nat.Prime ↔ x ∈ s ∧ x.Prime :=
  mem_filter

-- どんな有限集合をとっても、その外に素数が必ず存在するという主張。
-- これが、素数が無限個あることの証明にもなっている。
-- 仮に素数が有限個だとすると、それをすべて含む有限集合をとることができて、この定理と矛盾するから。
theorem primes_infinite' : ∀ s : Finset Nat, ∃ p, Nat.Prime p ∧ p ∉ s := by
  intro s
  by_contra h
  push Not at h
  set s' := s.filter Nat.Prime with s'_def
  have mem_s' : ∀ {n : ℕ}, n ∈ s' ↔ n.Prime := by
    intro n
    simp [s'_def]
    apply h
  have : 2 ≤ (∏ i ∈ s', i) + 1 := by
    have : ∀ i ∈ s', 0 < i := fun _i hi ↦ (mem_s'.mp hi).pos
    linarith [Finset.prod_pos this]
  rcases exists_prime_factor this with ⟨p, pp, pdvd⟩
  have : p ∣ ∏ i ∈ s', i := by
    have : p ∈ s' := mem_s'.mpr pp
    exact dvd_prod_of_mem id this
  have : p ∣ 1 := by
    convert Nat.dvd_sub pdvd this
    simp
  show False
  exact pp.not_dvd_one this

-- 素数が無限に存在することを２通りのやり方で示した。
-- １つ目は、どんな n をとっても、それより大きな素数が存在すること。
-- ２つ目は、どんな有限集合をとっても、その外に必ず素数が存在すること。
-- これらが同じことを表していることを以下２つの証明で示す。

-- これは考えたら当たり前。
-- Q が成り立つ k はある有限集合に収まる、つまり有限個しかないと仮定している。
-- それなら、より大きな整数があることは明らか。
theorem bounded_of_ex_finset (Q : ℕ → Prop) :
    (∃ s : Finset ℕ, ∀ k, Q k → k ∈ s) → ∃ n, ∀ k, Q k → k < n := by
  rintro ⟨s, hs⟩
  use s.sup id + 1
  intro k Qk
  apply Nat.lt_succ_of_le
  show id k ≤ s.sup id
  apply le_sup (hs k Qk)

-- これも考えたら当たり前。
-- Q が成り立つ k にはある上限nが存在する、つまり有限個しかない。
-- のであれば、それをすべて含む有限集合が存在することは明らか。
theorem ex_finset_of_bounded (Q : ℕ → Prop) [DecidablePred Q] :
    (∃ n, ∀ k, Q k → k ≤ n) → ∃ s : Finset ℕ, ∀ k, Q k ↔ k ∈ s := by
  rintro ⟨n, hn⟩
  use (range (n + 1)).filter Q
  intro k
  simpa using hn k

-- 次は、「４で割ったら３余る素数が無限にある」ことを示すっぽい。

example : 27 % 4 = 3 := by norm_num

example (n : ℕ) : (4 * n + 3) % 4 = 3 := by
  rw [add_comm, Nat.add_mul_mod_self_left]

-- へ〜、知らんかった。
theorem mod_4_eq_3_or_mod_4_eq_3 {m n : ℕ} (h : m * n % 4 = 3) : m % 4 = 3 ∨ n % 4 = 3 := by
  revert h
  rw [Nat.mul_mod]
  have : m % 4 < 4 := Nat.mod_lt m (by norm_num)
  interval_cases m % 4 <;> simp [-Nat.mul_mod_mod]
  have : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  interval_cases n % 4 <;> simp

theorem two_le_of_mod_4_eq_3 {n : ℕ} (h : n % 4 = 3) : 2 ≤ n := by
  apply two_le <;>
    · intro neq
      rw [neq] at h
      norm_num at h

#check Nat.div_dvd_of_dvd
#check Nat.div_lt_self
theorem aux {m n : ℕ} (h₀ : m ∣ n) (h₁ : 2 ≤ m) (h₂ : m < n) : n / m ∣ n ∧ n / m < n := by
  constructor
  . exact Nat.div_dvd_of_dvd h₀
  apply Nat.div_lt_self <;> omega

-- n % 4 = 3 ならば、mod 4 = 3 であるような素因数pを持つという主張か。
-- mod 4 って初等的だけど面白い性質持ってるんだな。入試によく出てきそうだな。
theorem exists_prime_factor_mod_4_eq_3 {n : Nat} (h : n % 4 = 3) :
    ∃ p : Nat, p.Prime ∧ p ∣ n ∧ p % 4 = 3 := by
  by_cases np : n.Prime
  · use n
  induction' n using Nat.strong_induction_on with n ih
  rw [Nat.prime_def_lt] at np
  push Not at np
  rcases np (two_le_of_mod_4_eq_3 h) with ⟨m, mltn, mdvdn, mne1⟩
  have mge2 : 2 ≤ m := by
    apply two_le _ mne1
    intro mz
    rw [mz, zero_dvd_iff] at mdvdn
    linarith
  have neq : m * (n / m) = n := Nat.mul_div_cancel' mdvdn
  have : m % 4 = 3 ∨ n / m % 4 = 3 := by
    apply mod_4_eq_3_or_mod_4_eq_3
    rw [neq, h]
  rcases this with h1 | h1
  . by_cases mp : m.Prime -- m.Prime を直接示そうとしてたけどドツボだった。
    . use m
    rcases ih m mltn h1 mp with ⟨p, prime_p, pdvdm, pmod4eq3⟩
    refine ⟨p, prime_p, ?_, pmod4eq3⟩
    show p ∣ n
    exact dvd_trans pdvdm mdvdn
  . by_cases ndivmp : (n / m).Prime
    . refine ⟨n / m, ndivmp, ?_, h1⟩
      exact Nat.div_dvd_of_dvd mdvdn
    obtain ⟨nmdvdn, nmltn⟩ := aux mdvdn mge2 mltn
    rcases ih (n / m) nmltn h1 ndivmp with ⟨p, prime_p, pdivndivm, pmod4eq3⟩
    refine ⟨p, prime_p, ?_, pmod4eq3⟩
    show p ∣ n
    exact Nat.dvd_trans pdivndivm nmdvdn

example (m n : ℕ) (s : Finset ℕ) (h : m ∈ erase s n) : m ≠ n ∧ m ∈ s := by
  rwa [mem_erase] at h

example (m n : ℕ) (s : Finset ℕ) (h : m ∈ erase s n) : m ≠ n ∧ m ∈ s := by
  simp at h
  assumption

theorem primes_mod_4_eq_3_infinite : ∀ n, ∃ p > n, Nat.Prime p ∧ p % 4 = 3 := by
  by_contra h
  push Not at h
  rcases h with ⟨n, hn⟩
  have : ∃ s : Finset Nat, ∀ p : ℕ, p.Prime ∧ p % 4 = 3 ↔ p ∈ s := by
    apply ex_finset_of_bounded
    use n
    contrapose! hn
    rcases hn with ⟨p, ⟨pp, p4⟩, pltn⟩
    exact ⟨p, pltn, pp, p4⟩
  rcases this with ⟨s, hs⟩ -- s は mod 4 = 3 の素数全体からなる有限集合
  have h₁ : ((4 * ∏ i ∈ erase s 3, i) + 3) % 4 = 3 := by
    rw [add_comm, Nat.add_mul_mod_self_left]
  rcases exists_prime_factor_mod_4_eq_3 h₁ with ⟨p, pp, pdvd, p4eq⟩
  have ps : p ∈ s := (hs p).mp ⟨pp, p4eq⟩
  have pne3 : p ≠ 3 := by
    by_contra peq3
    -- 細かくした方が apply? で解決できるからいいな。
    have : p ∣ 3 := by rw [peq3]
    have : p ∣ 4 * ∏ i ∈ erase s 3, i := by exact (Nat.dvd_add_iff_left this).mpr pdvd
    have : Nat.Coprime p 4 := by (expose_names; exact Nat.Coprime.coprime_dvd_left this_1 rfl)
    have : p ∣ ∏ i ∈ erase s 3, i := by (expose_names; exact Nat.Coprime.dvd_of_dvd_mul_left this this_2)
    have : ∃ i ∈ erase s 3, p ∣ i := by exact pp.prime.exists_mem_finset_dvd this
    obtain ⟨i, hi, hpi⟩ := this
    have : i ∈ s := mem_of_mem_erase hi
    have : Nat.Prime i := ((hs i).mpr this).left
    have : p = i := Nat.Prime.eq_of_dvd_of_prime pp this hpi
    have : i = 3 := by rw [peq3] at this; exact Eq.symm this
    have : i ≠ 3 := ne_of_mem_erase hi
    contradiction
  have : p ∣ 4 * ∏ i ∈ erase s 3, i := by
    have : p ∈ erase s 3 := mem_erase_of_ne_of_mem pne3 ps
    have : p ∣ ∏ i ∈ erase s 3, i := dvd_prod_of_mem id this
    exact Nat.dvd_mul_left_of_dvd this 4
  have : p ∣ 3 := by
    exact (Nat.dvd_add_iff_right this).mpr pdvd
  have : p = 3 := by
    have : p ≤ 3 := by exact Nat.le_of_dvd (by norm_num) this
    omega
  contradiction

