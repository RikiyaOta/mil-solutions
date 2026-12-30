module
public import MIL.Common
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic

#print Nat.Coprime

example (m n : Nat) (h : m.Coprime n) : m.gcd n = 1 :=
  h

example (m n : Nat) (h : m.Coprime n) : m.gcd n = 1 := by
  rw [Nat.Coprime] at h
  exact h

example : Nat.Coprime 12 7 := by norm_num

example : Nat.gcd 12 8 = 4 := by norm_num

#check Nat.prime_def_lt

example (p : ℕ) (prime_p : Nat.Prime p) : 2 ≤ p ∧ ∀ m : ℕ, m < p → m ∣ p → m = 1 := by
  rwa [Nat.prime_def_lt] at prime_p

#check Nat.Prime.eq_one_or_self_of_dvd

example (p : ℕ) (prime_p : Nat.Prime p) : ∀ m : ℕ, m ∣ p → m = 1 ∨ m = p :=
  prime_p.eq_one_or_self_of_dvd

example : Nat.Prime 17 := by norm_num

-- commonly used
example : Nat.Prime 2 :=
  Nat.prime_two

example : Nat.Prime 3 :=
  Nat.prime_three

#check Nat.Prime.dvd_mul
#check Nat.Prime.dvd_mul Nat.prime_two
#check Nat.prime_two.dvd_mul

theorem even_of_even_sqr {m : ℕ} (h : 2 ∣ m ^ 2) : 2 ∣ m := by
  rw [pow_two, Nat.prime_two.dvd_mul] at h
  cases h <;> assumption

example {m : ℕ} (h : 2 ∣ m ^ 2) : 2 ∣ m :=
  Nat.Prime.dvd_of_dvd_pow Nat.prime_two h

example (a b c : Nat) (h : a * b = a * c) (h' : a ≠ 0) : b = c :=
  -- apply? suggests the following:
  (mul_right_inj' h').mp h

example {m n : ℕ} (coprime_mn : m.Coprime n) : m ^ 2 ≠ 2 * n ^ 2 := by
  intro sqr_eq
  have : 2 ∣ m := by
    have : 2 ∣ m ^ 2 := dvd_of_mul_right_eq (n ^ 2) sqr_eq.symm
    exact even_of_even_sqr this
  obtain ⟨k, meq⟩ := dvd_iff_exists_eq_mul_left.mp this
  have : 2 * (2 * k ^ 2) = 2 * n ^ 2 := by
    rw [← sqr_eq, meq]
    ring
  have : 2 * k ^ 2 = n ^ 2 := by
    linarith
  have : 2 ∣ n := by
    have : 2 ∣ n ^ 2 := dvd_of_mul_right_eq (k ^ 2) this
    exact even_of_even_sqr this
  have : 2 ∣ m.gcd n := by
    (expose_names; exact Nat.dvd_gcd this_1 this)
  have : 2 ∣ 1 := by
    rwa [coprime_mn] at this
  norm_num at this

-- 上の定理で2になっているところを、一般の素数で証明する。
-- 上の定理とほとんど同じ流れ。
example {m n p : ℕ} (coprime_mn : m.Coprime n) (prime_p : p.Prime) : m ^ 2 ≠ p * n ^ 2 := by
  intro h
  have : p ∣ m ^ 2 := dvd_of_mul_right_eq (n ^ 2) h.symm
  have : p ∣ m := Nat.Prime.dvd_of_dvd_pow prime_p this
  obtain ⟨k, meq⟩ := dvd_iff_exists_eq_mul_left.mp this
  have : p * (p * k ^ 2) = p * n ^ 2 := by rw [← h, meq]; ring
  have : p * k ^ 2 = n ^ 2 := mul_left_cancel₀ (Nat.Prime.ne_zero prime_p) this
  have : p ∣ n ^ 2 := dvd_of_mul_right_eq (k ^ 2) this
  have : p ∣ n := Nat.Prime.dvd_of_dvd_pow prime_p this
  have : p ∣ m.gcd n := by (expose_names; exact Nat.dvd_gcd this_2 this)
  have : p ∣ 1 := by rwa [coprime_mn] at this
  have : p ≤ 1 := Nat.le_of_dvd one_pos this
  have : ¬p ≤ 1 := by simp; exact Nat.Prime.one_lt prime_p
  contradiction

#check Nat.primeFactorsList
#check Nat.prime_of_mem_primeFactorsList
#check Nat.prod_primeFactorsList
#check Nat.primeFactorsList_unique

theorem factorization_mul' {m n : ℕ} (mnez : m ≠ 0) (nnez : n ≠ 0) (p : ℕ) :
    (m * n).factorization p = m.factorization p + n.factorization p := by
  rw [Nat.factorization_mul mnez nnez]
  rfl

theorem factorization_pow' (n k p : ℕ) :
    (n ^ k).factorization p = k * n.factorization p := by
  rw [Nat.factorization_pow]
  rfl

theorem Nat.Prime.factorization' {p : ℕ} (prime_p : p.Prime) :
    p.factorization p = 1 := by
  rw [prime_p.factorization]
  simp

example {m n p : ℕ} (nnz : n ≠ 0) (prime_p : p.Prime) : m ^ 2 ≠ p * n ^ 2 := by
  intro sqr_eq
  have nsqr_nez : n ^ 2 ≠ 0 := by simpa
  have eq1 : Nat.factorization (m ^ 2) p = 2 * m.factorization p := by
    exact factorization_pow' m 2 p
  have eq2 : (p * n ^ 2).factorization p = 2 * n.factorization p + 1 := by
    calc
      (p * n ^ 2).factorization p = p.factorization p + (n^2).factorization p := by
        apply factorization_mul' (Nat.Prime.ne_zero prime_p) nsqr_nez
      _ = 2 * n.factorization p + 1 := by
        rw [Nat.Prime.factorization' prime_p, factorization_pow', add_comm]
  have : 2 * m.factorization p % 2 = (2 * n.factorization p + 1) % 2 := by
    rw [← eq1, sqr_eq, eq2]
  rw [add_comm, Nat.add_mul_mod_self_left, Nat.mul_mod_right] at this
  norm_num at this

-- ここでは p が素数だとは仮定していないことに注意。
-- もし p が素数でないなら、この主張は自明。 r.factorization p = 0 だから。
example {m n k r : ℕ} (nnz : n ≠ 0) (pow_eq : m ^ k = r * n ^ k) {p : ℕ} :
    k ∣ r.factorization p := by
  rcases r with _ | r
  · simp
  have npow_nz : n ^ k ≠ 0 := fun npowz ↦ nnz (eq_zero_of_pow_eq_zero npowz)
  have eq1 : (m ^ k).factorization p = k * m.factorization p := by
    rw [factorization_pow']
  have eq2 : ((r + 1) * n ^ k).factorization p =
      k * n.factorization p + (r + 1).factorization p := by
      rw [factorization_mul' (Nat.add_one_ne_zero r) npow_nz, factorization_pow', add_comm]
  have : r.succ.factorization p = k * m.factorization p - k * n.factorization p := by
    rw [← eq1, pow_eq, eq2, add_comm, Nat.add_sub_cancel]
  rw [this]
  have h1 : k ∣ k * m.factorization p := by apply dvd_mul_right
  have h2 : k ∣ k * n.factorization p := by apply dvd_mul_right
  exact Nat.dvd_sub h1 h2

#check multiplicity

