{-# OPTIONS --safe #-}

-- Abstract observations of an arbitrary labelled transition system.
module Semantics.Observation.Core where

open import Level using (Level; _⊔_) renaming (suc to lsuc)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)

-- Actions and tests are shared when comparing systems; state carriers, step
-- evidence, and test evidence may live in independent universes.
record System {a t} (Action : Set a) (Test : Set t) (s r o : Level)
  : Set (lsuc (a ⊔ t ⊔ s ⊔ r ⊔ o)) where
  field
    State : Set s
    step : State → Maybe Action → State → Set r
    passes : State → Test → Set o
open System public

-- Internal labels contribute no public action; every other label contributes one.
word : ∀ {a} {Action : Set a} → Maybe Action → List Action
word nothing = []
word (just a) = a ∷ []

-- Relate ALL state tests without assuming they are decidable or operational.
Agreement : ∀ {a t s r o s′ r′ o′} {A : Set a} {T : Set t}
  → (M : System A T s r o) (N : System A T s′ r′ o′)
  → State M → State N → Set (t ⊔ o ⊔ o′)
Agreement {T = T} M N p q = ∀ test →
  (passes M p test → passes N q test) × (passes N q test → passes M p test)

-- Identity states have the same test theory.
agreement-refl : ∀ {a t s r o} {A : Set a} {T : Set t}
  → (M : System A T s r o) (p : State M) → Agreement M M p p
agreement-refl M p test = (λ x → x) , (λ x → x)

-- Test agreement reverses without requiring an equality of state carriers.
agreement-sym : ∀ {a t s r o s′ r′ o′} {A : Set a} {T : Set t}
  {M : System A T s r o} {N : System A T s′ r′ o′} {p q}
  → Agreement M N p q → Agreement N M q p
agreement-sym eq test = proj₂ (eq test) , proj₁ (eq test)

-- Composition preserves tests across three possibly different state carriers.
agreement-trans : ∀ {a t s r o s′ r′ o′ s″ r″ o″} {A : Set a} {T : Set t}
  {M : System A T s r o} {N : System A T s′ r′ o′} {O : System A T s″ r″ o″} {p q z}
  → Agreement M N p q → Agreement N O q z → Agreement M O p z
agreement-trans pq qz test =
  (λ x → proj₁ (qz test) (proj₁ (pq test) x)) ,
  (λ x → proj₂ (pq test) (proj₂ (qz test) x))
