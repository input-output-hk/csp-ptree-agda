{-# OPTIONS --safe --guardedness #-}

-- Coinduction into the existing simulation from any invariant relation.
module Semantics.Observation.Coinduction where

open import Data.Product using (Σ-syntax; _×_; _,_)
open import Semantics.Observation.Core
open import Semantics.Observation.Execution
open import Semantics.Observation.Simulation

-- A closed relation preserving all tests and matching all source steps yields
-- the original coinductive Sim; no alternate simulation definition is introduced.
from-relation : ∀ {a t s r o s′ r′ o′ ℓ} {A : Set a} {T : Set t}
  (M : System A T s r o) (N : System A T s′ r′ o′)
  (Rel : State M → State N → Set ℓ)
  → (∀ {p q} → Rel p q → Agreement M N p q)
  → (∀ {p q label p′} → Rel p q → step M p label p′
    → Σ[ q′ ∈ State N ] WeakStep N q label q′ × Rel p′ q′)
  → ∀ {p q} → Rel p q → Sim M N p q
from-relation M N Rel tests closed-step witness .Sim.tests = tests witness
from-relation M N Rel tests closed-step witness .Sim.match step with closed-step witness step
... | target , weak , next = target , weak , from-relation M N Rel tests closed-step next
