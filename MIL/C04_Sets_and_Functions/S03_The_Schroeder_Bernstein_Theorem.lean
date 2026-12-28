module
public import Mathlib.Data.Set.Function
public import MIL.Common

open Set
open Function

noncomputable section
open Classical
variable {α β : Type*} [Nonempty β]

section
variable (f : α → β) (g : β → α)

-- テキストの図でいうと、影がついている部分を帰納的に定義している。
def sbAux : ℕ → Set α
  | 0 => univ \ g '' univ
  | n + 1 => g '' (f '' sbAux n)

-- 影がついた部分すべて。つまり、テキストの説明で言うと A のこと。
def sbSet :=
  ⋃ n, sbAux f g n

-- これが写像として well-defined なのか？というのはそれほど自明ではない気もする。
-- 図で考えるとわかるんだけど。
def sbFun (x : α) : β :=
  if x ∈ sbSet f g then f x else invFun g x

-- A 以外の部分(補集合 Aᶜ)において g⁻¹ が右逆写像であることを示したい。
-- 注意：そもそも g⁻¹ は影以外では定義できてない。
--
-- なぜか？
-- S₀ という一番外側の影部分は、定義より α \ g(β) である。
-- つまり、Aᶜは g(β) に含まれている。(図をちゃんと見よう)
-- なので、∀ x ∈ Aᶜ, ∃ y ∈ β, g y = x ということ。これはただの g(β) の定義。
-- よって、invFun g x が上のような y を返し、それを g で写すと、元の x になるよねってこと。
--
-- もし g が単射なら、上の y は一意に決まる。が、ここの定理では別に一意でなくても構わない。なにかあればいい。
theorem sb_right_inv {x : α} (hx : x ∉ sbSet f g) : g (invFun g x) = x := by
  have : x ∈ g '' univ := by
    contrapose! hx
    rw [sbSet, mem_iUnion]
    use 0
    rw [sbAux, mem_sdiff]
    constructor
    . simp
    exact hx
  have : ∃ y, g y = x := by
    simp at this
    exact this
  exact invFun_eq this

-- テキストで出た h が単射であることを示す。
-- hf が必要なのか。
theorem sb_injective (hf : Injective f) : Injective (sbFun f g) := by
  set A := sbSet f g with A_def
  set h := sbFun f g with h_def
  intro x₁ x₂ (hxeq : h x₁ = h x₂)
  show x₁ = x₂ -- 単射の定義どおりに証明しようとしている。
  simp only [h_def, sbFun, ← A_def] at hxeq
  by_cases xA : x₁ ∈ A ∨ x₂ ∈ A
  · wlog x₁A : x₁ ∈ A generalizing x₁ x₂ hxeq xA
    · symm
      apply this hxeq.symm xA.symm (xA.resolve_left x₁A)
    have x₂A : x₂ ∈ A := by
      apply _root_.not_imp_self.mp
      intro (x₂nA : x₂ ∉ A)
      rw [ite_eq_left x₁A, ite_eq_right x₂nA] at hxeq
      rw [A_def, sbSet, mem_iUnion] at x₁A
      have x₂eq : x₂ = g (f x₁) := by
        have : g (invFun g x₂) = g (f x₁) := by rw [hxeq]
        rwa [sb_right_inv f g x₂nA] at this
      rcases x₁A with ⟨n, hn⟩
      rw [A_def, sbSet, mem_iUnion]
      use n + 1
      simp [sbAux]
      exact ⟨x₁, hn, x₂eq.symm⟩
    have : f x₁ = f x₂ := by
      rwa [ite_eq_left x₁A, ite_eq_left x₂A] at hxeq
    exact hf this
  push Not at xA
  rcases xA with ⟨x₁nA, x₂nA⟩
  have : g (invFun g x₁) = g (invFun g x₂) := by
    rw [ite_eq_right x₁nA, ite_eq_right x₂nA] at hxeq
    rw [hxeq]
  rwa [← sb_right_inv f g x₁nA, ← sb_right_inv f g x₂nA]

-- さらに h が全射であることを示す。
-- つまり、上の定理と合わせて h という全単射を構成できたことになる。
-- こんどは hg, つまり g が単射であることが必要そう。
theorem sb_surjective (hg : Injective g) : Surjective (sbFun f g) := by
  set A := sbSet f g with A_def
  set h := sbFun f g with h_def
  intro y
  by_cases gyA : g y ∈ A
  · rw [A_def, sbSet, mem_iUnion] at gyA
    rcases gyA with ⟨n, hn⟩
    rcases n with _ | n
    · simp [sbAux] at hn
    simp [sbAux] at hn
    rcases hn with ⟨x, xmem, hx⟩
    use x
    have : x ∈ A := by
      rw [A_def, sbSet, mem_iUnion]
      exact ⟨n, xmem⟩
    rw [h_def, sbFun, ite_eq_left this]
    apply hg hx
  use g y
  calc
    h (g y) = invFun g (g y) := by
      rw [h_def, sbFun, ite_eq_right gyA]
    _ = y := by
      rw [leftInverse_invFun hg]

end

theorem schroeder_bernstein {f : α → β} {g : β → α} (hf : Injective f) (hg : Injective g) :
    ∃ h : α → β, Bijective h :=
  ⟨sbFun f g, sb_injective f g hf, sb_surjective f g hg⟩

-- Auxiliary information
section
variable (g : β → α) (x : α)

#check (invFun g : α → β)
#check (leftInverse_invFun : Injective g → LeftInverse (invFun g) g)
#check (leftInverse_invFun : Injective g → ∀ y, invFun g (g y) = y)
#check (invFun_eq : (∃ y, g y = x) → g (invFun g x) = x)

end
