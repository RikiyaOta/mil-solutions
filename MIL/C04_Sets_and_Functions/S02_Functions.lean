module
public import MIL.Common
public import Mathlib.Data.Set.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

section

variable {α β : Type*}
variable (f : α → β)
variable (s t : Set α)
variable (u v : Set β)

open Function
open Set

example : f ⁻¹' (u ∩ v) = f ⁻¹' u ∩ f ⁻¹' v := by
  ext
  rfl

example : f '' (s ∪ t) = f '' s ∪ f '' t := by
  ext y; constructor
  · rintro ⟨x, xs | xt, rfl⟩
    · left
      use x, xs
    right
    use x, xt
  rintro (⟨x, xs, rfl⟩ | ⟨x, xt, rfl⟩)
  · use x, Or.inl xs
  use x, Or.inr xt

example : s ⊆ f ⁻¹' (f '' s) := by
  intro x xs
  show f x ∈ f '' s
  use x, xs

example : f '' s ⊆ v ↔ s ⊆ f ⁻¹' v := by
  constructor
  . rintro h x xs
    apply mem_preimage.mpr
    exact h (mem_image_of_mem f xs)
  rintro h y ⟨x, xs, rfl⟩
  exact h xs

-- 元々逆の包含関係は任意の写像で言えていたので、単射なら等号が成り立つ。
example (h : Injective f) : f ⁻¹' (f '' s) ⊆ s := by
  intro x hx
  rcases mem_preimage.mp hx with ⟨x1, x1s, fx1eqfx⟩
  rwa [← h fx1eqfx]

-- この辺、本当は simp だけでなんとかなる。
example : f '' (f ⁻¹' u) ⊆ u := by
  intro x hx
  rcases (mem_image _ _ _).mp hx with ⟨x, fxu, rfl⟩
  exact fxu

-- 上で逆の包含関係は示した。全射なら等号が成り立つ。
example (h : Surjective f) : u ⊆ f '' (f ⁻¹' u) := by
  intro y yu
  rcases h y with ⟨x, rfl⟩
  apply mem_image_of_mem
  exact yu

example (h : s ⊆ t) : f '' s ⊆ f '' t := by
  rintro y ⟨x, xs, rfl⟩
  have : x ∈ t := h xs
  use x

example (h : u ⊆ v) : f ⁻¹' u ⊆ f ⁻¹' v := by
  intro x fxu
  exact h fxu

-- これも simp だけで簡単に解けたりする。まあ練習なのでそれはやらない。
example : f ⁻¹' (u ∪ v) = f ⁻¹' u ∪ f ⁻¹' v := by
  ext x; constructor
  . rintro (fxu | fxv)
    . left; assumption
    . right; assumption
  rintro (fxu | fxv)
  . left; assumption
  . right; assumption

example : f '' (s ∩ t) ⊆ f '' s ∩ f '' t := by
  rintro y ⟨x, xst, rfl⟩
  have : x ∈ s := xst.left
  have : x ∈ t := xst.right
  constructor <;> use x

example (h : Injective f) : f '' s ∩ f '' t ⊆ f '' (s ∩ t) := by
  rintro y ⟨⟨x1, x1s, fx1fx2⟩, ⟨x2, x2t, rfl⟩⟩
  have : x1 = x2 := h fx1fx2
  have : x1 ∈ s ∩ t := by constructor; exact x1s; rwa [this]
  use x1

example : f '' s \ f '' t ⊆ f '' (s \ t) := by
  rintro y ⟨⟨x1, x1s, rfl⟩, ynft⟩
  have : x1 ∉ t := by contrapose ynft; use x1
  have : x1 ∈ s \ t := by constructor; exact x1s; exact this
  use x1

example : f ⁻¹' u \ f ⁻¹' v ⊆ f ⁻¹' (u \ v) := by
  rintro x ⟨fxu, fxnv⟩
  have : f x ∉ v := by contrapose fxnv; assumption
  constructor
  . exact fxu
  exact this

example : f '' s ∩ v = f '' (s ∩ f ⁻¹' v) := by
  ext y
  constructor
  . rintro ⟨⟨x, xs, fxeqy⟩, yv⟩
    have : f x ∈ v := by rwa [fxeqy]
    have : x ∈ s ∩ f ⁻¹' v := ⟨xs, this⟩
    use x
  rintro ⟨x, ⟨xs, fxv⟩, fxeqy⟩
  constructor
  . use x
  simp at fxv
  rwa [fxeqy] at fxv

example : f '' (s ∩ f ⁻¹' u) ⊆ f '' s ∩ u := by
  rintro y ⟨x, ⟨xs, fxu⟩, fxeqy⟩
  constructor
  . use x
  have : f x ∈ u := fxu
  rwa [← fxeqy]

example : s ∩ f ⁻¹' u ⊆ f ⁻¹' (f '' s ∩ u) := by
  rintro x ⟨xs, fxu⟩
  have : f x ∈ f '' s := mem_image_of_mem f xs
  exact ⟨this, fxu⟩

example : s ∪ f ⁻¹' u ⊆ f ⁻¹' (f '' s ∪ u) := by
  rintro x (xs | fxu)
  . left; exact mem_image_of_mem f xs
  right; exact fxu

variable {I : Type*} (A : I → Set α) (B : I → Set β)

example : (f '' ⋃ i, A i) = ⋃ i, f '' A i := by
  ext y
  simp only [mem_image, mem_iUnion]
  constructor
  . rintro ⟨x, ⟨i, xAi⟩, _⟩
    use i, x
  rintro ⟨i, x, xAi, fxeqy⟩
  use x, ⟨i, xAi⟩

example : (f '' ⋂ i, A i) ⊆ ⋂ i, f '' A i := by
  intro y
  simp only [mem_image, mem_iInter]
  rintro ⟨x, xA, fxeqy⟩ i
  use x
  exact ⟨xA i, fxeqy⟩

-- i : I があるのは、少なくとも1つは I の要素があるということ。
-- 実際、I が空集合だとおかしなことになる。
-- この「少なくとも1つiがあるよ」というのがポイント。
example (i : I) (injf : Injective f) : (⋂ i, f '' A i) ⊆ f '' ⋂ i, A i := by
  intro y h
  simp only [mem_image, mem_iInter] at *
  rcases h i with ⟨x, xAi, fxeqy⟩ -- 少なくとも1つxがとれる！
  use x
  constructor
  . intro j
    rcases h j with ⟨xj, xjAj, fxjeqy⟩
    have : f x = f xj := by rw [fxeqy, fxjeqy]
    have : x = xj := injf this
    rwa [this]
  exact fxeqy

-- これでいいか。こういう解き方もあるということで。
example : (f ⁻¹' ⋃ i, B i) = ⋃ i, f ⁻¹' B i := by
  ext x; simp only [mem_preimage, mem_iUnion]

example : (f ⁻¹' ⋂ i, B i) = ⋂ i, f ⁻¹' B i := by
  ext x
  simp

example : InjOn f s ↔ ∀ x₁ ∈ s, ∀ x₂ ∈ s, f x₁ = f x₂ → x₁ = x₂ :=
  Iff.refl _

end

section

open Set Real

example : InjOn log { x | x > 0 } := by
  intro x xpos y ypos e
  calc
    x = exp (log x) := by rw [exp_log xpos]
    _ = exp (log y) := by rw [e]
    _ = y := by rw [exp_log ypos]


example : range exp = { y | y > 0 } := by
  ext y; constructor
  · rintro ⟨x, rfl⟩
    apply exp_pos
  intro ypos
  use log y
  rw [exp_log ypos]

example : InjOn sqrt { x | x ≥ 0 } := by
  intro x1 x1pos x2 x2pos h
  calc
    x1 = √x1^2 := (sq_sqrt x1pos).symm
    _ = √x2^2 := by rw [h]
    _ = x2 := sq_sqrt x2pos

example : InjOn (fun x ↦ x ^ 2) { x : ℝ | x ≥ 0 } := by
  intro x1 x1pos x2 x2pos h
  simp at h
  exact (sq_eq_sq₀ x1pos x2pos).mp h

example : sqrt '' { x | x ≥ 0 } = { y | y ≥ 0 } := by
  ext y
  constructor
  . rintro ⟨x, xpos, rfl⟩
    exact sqrt_nonneg x
  intro ypos
  use y^2
  exact ⟨sq_nonneg y, sqrt_sq ypos⟩

example : (range fun x ↦ x ^ 2) = { y : ℝ | y ≥ 0 } := by
  ext y
  simp
  constructor
  . rintro ⟨x, rfl⟩; exact sq_nonneg x
  intro ypos
  use √y
  exact sq_sqrt ypos

end

section
variable {α β : Type*} [Inhabited α]

#check (default : α)

variable (P : α → Prop) (h : ∃ x, P x)

#check Classical.choose h

example : P (Classical.choose h) :=
  Classical.choose_spec h

noncomputable section

open Classical

def inverse (f : α → β) : β → α := fun y : β ↦
  if h : ∃ x, f x = y then Classical.choose h else default

theorem inverse_spec {f : α → β} (y : β) (h : ∃ x, f x = y) : f (inverse f y) = y := by
  rw [inverse, dite_eq_left h]
  exact Classical.choose_spec h

variable (f : α → β)

open Function

#check LeftInverse
#check RightInverse 

example : Injective f ↔ LeftInverse (inverse f) f := by
  constructor
  . intro h x
    show inverse f (f x) = x
    apply h
    apply inverse_spec (f x)
    use x
  intro h x1 x2 h'
  rw [← h x1, ← h x2, h']

example : Surjective f ↔ RightInverse (inverse f) f := by
  constructor
  . intro h y
    show f (inverse f y) = y
    apply inverse_spec y
    apply h y
  intro h y
  use inverse f y
  exact h y

end

section
variable {α : Type*}
open Function

-- Set α は、α の部分集合全体.
-- 「どんな集合も、その部分集合全体と比べると必ず小さい」という主張(の一部分).
theorem Cantor : ∀ f : α → Set α, ¬Surjective f := by
  intro f surjf
  let S := { i | i ∉ f i }
  rcases surjf S with ⟨j, h⟩
  have h₁ : j ∉ f j := by
    intro h'
    have : j ∉ f j := by rwa [h] at h'
    contradiction
  have h₂ : j ∈ S := h₁
  have h₃ : j ∉ S := by rwa [h] at h₁
  contradiction

-- COMMENTS: TODO: improve this
end
