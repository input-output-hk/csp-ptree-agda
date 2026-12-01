{-# OPTIONS --safe #-}

-- Finite event counting, independent of any process or application alphabet.
module Semantics.Observation.Counting where

open import Level using (Level)
open import Data.Nat using (ℕ; _+_; _≤_; s≤s)
open import Data.Nat.Properties using (≤-trans; m≤n+m; m≤m+n)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

module For {a : Level} {A : Set a} (weight : A → ℕ) where

  -- Count the weight of every event in its actual finite word.
  total : List A → ℕ
  total [] = 0
  total (x ∷ xs) = weight x + total xs

  -- A unit-weight occurrence contributes at least one to the total.
  positive : ∀ {x xs} → x ∈ xs → weight x ≡ 1 → 1 ≤ total xs
  positive {x} {x ∷ xs} (here refl) charged rewrite charged = s≤s (Data.Nat.z≤n)
  positive {xs = y ∷ ys} (there member) charged = ≤-trans (positive member charged) (m≤n+m (total ys) (weight y))

  -- A head charged one leaves no room for another unit-weight occurrence.
  no-second : ∀ {x xs} → weight x ≡ 1 → weight x + total xs ≤ 1 → 1 ≤ total xs → ⊥
  no-second {xs = xs} charged bound second rewrite charged with bound
  ... | s≤s rest with ≤-trans second rest
  ...   | ()

  -- Two unit-weight occurrences in a word of total at most one name the same event.
  unique : ∀ {xs x y} → total xs ≤ 1 → x ∈ xs → weight x ≡ 1 → y ∈ xs → weight y ≡ 1 → x ≡ y
  unique {xs = []} bound ()
  unique {xs = x ∷ xs} bound (here refl) charged (here refl) charged′ = refl
  unique {xs = x ∷ xs} bound (here refl) charged (there other) charged′ =
    ⊥-elim (no-second {xs = xs} charged bound (positive other charged′))
  unique {xs = x ∷ xs} bound (there other) charged (here refl) charged′ =
    ⊥-elim (no-second {xs = xs} charged′ bound (positive other charged))
  unique {xs = z ∷ xs} bound (there first) charged (there second) charged′ =
    unique (≤-trans (m≤n+m (total xs) (weight z)) bound) first charged second charged′
