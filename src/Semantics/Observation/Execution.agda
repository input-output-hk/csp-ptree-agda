{-# OPTIONS --safe #-}

-- Weak transitions and finite public executions, independent of native trees.
module Semantics.Observation.Execution where

open import Level using (_⊔_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_; _++_)
open import Semantics.Observation.Core

module _ {a t s r o} {A : Set a} {T : Set t} (M : System A T s r o) where

  -- Reflexive/transitive internal reachability preserves each intermediate state.
  data SilentStar : State M → State M → Set (s ⊔ r) where
    stay : ∀ {p} → SilentStar p p
    advance : ∀ {p q z} → step M p nothing q → SilentStar q z → SilentStar p z

  -- Match a silent step by stuttering, or a visible step with internal padding.
  data WeakStep : State M → Maybe A → State M → Set (a ⊔ s ⊔ r) where
    quiet : ∀ {p q} → SilentStar p q → WeakStep p nothing q
    visible : ∀ {p p₁ q₁ q a} → SilentStar p p₁ → step M p₁ (just a) q₁
      → SilentStar q₁ q → WeakStep p (just a) q

  -- Finite public words omit only internal labels; no action is silently dropped.
  data Exec : State M → List A → State M → Set (a ⊔ s ⊔ r) where
    finished : ∀ {p} → Exec p [] p
    internal : ∀ {p q z as} → step M p nothing q → Exec q as z → Exec p as z
    emitted : ∀ {p q z a as} → step M p (just a) q → Exec q as z → Exec p (a ∷ as) z

  -- Concatenate internal paths at their exact shared state.
  silent-append : ∀ {p q z} → SilentStar p q → SilentStar q z → SilentStar p z
  silent-append stay right = right
  silent-append (advance first rest) right = advance first (silent-append rest right)

  -- Concatenate finite public executions without choosing a new middle state.
  exec-append : ∀ {p q z as bs} → Exec p as q → Exec q bs z → Exec p (as ++ bs) z
  exec-append finished right = right
  exec-append (internal first rest) right = internal first (exec-append rest right)
  exec-append (emitted first rest) right = emitted first (exec-append rest right)

  -- Every internal path is an empty-word execution.
  silent-exec : ∀ {p q} → SilentStar p q → Exec p [] q
  silent-exec stay = finished
  silent-exec (advance first rest) = internal first (silent-exec rest)

  -- Every weak step executes its exact public word.
  weak-exec : ∀ {p q l} → WeakStep p l q → Exec p (word l) q
  weak-exec (quiet path) = silent-exec path
  weak-exec (visible before event after) = exec-append (silent-exec before)
    (emitted event (silent-exec after))

  -- Strong steps are particular weak steps, for both kinds of label.
  step-weak : ∀ {p q l} → step M p l q → WeakStep p l q
  step-weak {l = nothing} event = quiet (advance event stay)
  step-weak {l = just a} event = visible stay event stay

  -- An empty-word execution contains only internal transitions.
  exec-silent : ∀ {p q} → Exec p [] q → SilentStar p q
  exec-silent finished = stay
  exec-silent (internal event rest) = advance event (exec-silent rest)

  -- Prepend an internal path to a weak transition of either kind.
  prepend-silent : ∀ {p q z l} → SilentStar p q → WeakStep q l z → WeakStep p l z
  prepend-silent path (quiet rest) = quiet (silent-append path rest)
  prepend-silent path (visible before event after) = visible (silent-append path before) event after

  -- A singleton public execution has exactly one visible transition.
  exec-single : ∀ {p q a} → Exec p (a ∷ []) q → WeakStep p (just a) q
  exec-single (internal event rest) = prepend-silent (advance event stay) (exec-single rest)
  exec-single (emitted event rest) = visible stay event (exec-silent rest)

  -- An execution of one label's public word reconstructs a weak step.
  exec-weak : ∀ {p q l} → Exec p (word l) q → WeakStep p l q
  exec-weak {l = nothing} run = quiet (exec-silent run)
  exec-weak {l = just a} run = exec-single run
