{-# OPTIONS --safe #-}

-- A finite reservation for one selected copy in an unbounded lazy pool.
module CSP.Runtime.BudgetPotential where

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_)
open import Data.Nat.Properties using (≤-refl)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Data.Empty using (⊥-elim)

-- Only the selected copy receives one unit of the pool's budget.
point : ℕ → ℕ → ℕ
point zero zero = 1
point zero (suc selected) = 0
point (suc copy) zero = 0
point (suc copy) (suc selected) = point copy selected

-- A unit remains reserved exactly while the selected copy is unstarted.
remaining : ℕ → ℕ → ℕ
remaining zero selected = 1
remaining (suc counter) zero = 0
remaining (suc counter) (suc selected) = remaining counter selected

-- Starting the next copy conserves the finite reservation at every counter.
reserve : ∀ counter selected → point counter selected + remaining (suc counter) selected ≤ remaining counter selected
reserve zero zero = ≤-refl
reserve zero (suc selected) = ≤-refl
reserve (suc counter) zero = ≤-refl
reserve (suc counter) (suc selected) = reserve counter selected

-- A selected endpoint receives exactly one unit even at an arbitrary index.
point-self : ∀ selected → point selected selected ≡ 1
point-self zero = refl
point-self (suc selected) = point-self selected

-- Every other copy has zero allowance, rather than an assumed finite bound.
point-other : ∀ copy selected → copy ≢ selected → point copy selected ≡ 0
point-other zero zero different = ⊥-elim (different refl)
point-other zero (suc selected) different = refl
point-other (suc copy) zero different = refl
point-other (suc copy) (suc selected) different = point-other copy selected (λ { refl → different refl })

-- Select a copy's arbitrary allowance without summing over infinitely many copies.
choose : ℕ → ℕ → ℕ → ℕ
choose zero zero n = n
choose zero (suc selected) n = 0
choose (suc copy) zero n = 0
choose (suc copy) (suc selected) n = choose copy selected n

-- Selection retains the chosen copy's allowance exactly.
choose-self : ∀ selected n → choose selected selected n ≡ n
choose-self zero n = refl
choose-self (suc selected) n = choose-self selected n

-- Selection erases the allowance at every other copy.
choose-other : ∀ copy selected n → copy ≢ selected → choose copy selected n ≡ 0
choose-other zero zero n different = ⊥-elim (different refl)
choose-other zero (suc selected) n different = refl
choose-other (suc copy) zero n different = refl
choose-other (suc copy) (suc selected) n different = choose-other copy selected n (λ { refl → different refl })
