{-# OPTIONS --safe #-}

-- Exact positions inside one fixed finite execution, retaining step evidence.
module Semantics.Observation.Cursor where

open import Level using (Level; _⊔_)
open import Data.Maybe using (nothing; just)
open import Semantics.Observation.Core
import Semantics.Observation.Execution as X

module For {a t s r o} {A : Set a} {T : Set t} (M : System A T s r o)
  {start final actions} (whole : X.Exec M start actions final) where

  -- Positions descend through this SAME execution, not another matching schedule.
  data Cursor : ∀ {state word} → X.Exec M state word final → Set (a ⊔ s ⊔ r) where
    root : Cursor whole
    quiet : ∀ {p q word} (event : step M p nothing q) {rest : X.Exec M q word final}
      → Cursor (X.internal event rest) → Cursor rest
    visible : ∀ {p q action word} (event : step M p (just action) q) {rest : X.Exec M q word final}
      → Cursor (X.emitted event rest) → Cursor rest

  -- Fold only the actual preceding steps, preserving their exact labels and proofs.
  past : ∀ {i : Level} {Index : Set i} → Index
    → (∀ {p q label} → Index → step M p label q → Index)
    → ∀ {state word} {rest : X.Exec M state word final} → Cursor rest → Index
  past initial update root = initial
  past initial update (quiet event previous) = update (past initial update previous) event
  past initial update (visible event previous) = update (past initial update previous) event
