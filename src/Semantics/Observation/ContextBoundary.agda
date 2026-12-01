{-# OPTIONS --safe --guardedness #-}

-- A volatile public probe can distinguish finite-may equivalent components.
module Semantics.Observation.ContextBoundary where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_; proj₁)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (⊤; tt)
import Semantics.Observation.Context as C
open import Semantics.Observation.Core
import Semantics.Observation.Execution as X
import Semantics.Observation.MayTesting as May

private
  -- Either flag is possible at the first action, then only one branch can finish.
  data Phase : Set where
    root end : Phase
    branch : Bool → Phase

  -- The two systems share the same visible milestones.
  data Action : Set where
    start finish : Action

  -- The systems differ in which branch can perform the second action.
  data Progress (winning : Bool) : Phase → Maybe Action → Phase → Set where
    choose : ∀ flag → Progress winning root (just start) (branch flag)
    complete : Progress winning (branch winning) (just finish) end

  -- The probe is true only at the intermediate true branch.
  flag-set : Phase → Set
  flag-set (branch true) = ⊤
  flag-set _ = ⊥

  -- The test is part of the original isolated observation interface.
  component : Bool → System Action ⊤ _ _ _
  component winning .State = Phase
  component winning .step = Progress winning
  component winning .passes phase tt = flag-set phase

  -- Match every isolated prefix, including both intermediate test results.
  isolated : ∀ left right → May.MayIncluded (component left) (component right) root root
  isolated left right X.finished = root , X.finished , agreement-refl (component right) root
  isolated left right (X.internal () _)
  isolated left right (X.emitted (choose flag) X.finished) =
    branch flag , X.emitted (choose flag) X.finished , agreement-refl (component right) (branch flag)
  isolated left right (X.emitted (choose flag) (X.internal () _))
  isolated left right (X.emitted (choose .left) (X.emitted complete X.finished)) =
    end , X.emitted (choose right) (X.emitted complete X.finished) , agreement-refl (component right) end
  isolated left right (X.emitted (choose .left) (X.emitted complete (X.internal () _)))
  isolated left right (X.emitted (choose .left) (X.emitted complete (X.emitted () _)))

  -- Neither action changes the cursor of this test-only example.
  weight : Action → ℕ
  weight _ = 0

  -- Deliberately allow the volatile test at all positions.
  Available : ℕ → ⊤ → Set
  Available _ _ = ⊤

  -- The service announces whenever it sees the flag set.
  data Probe : ⊤ → Maybe ⊤ → C.Guard ⊤ → ⊤ → Set where
    announce : Probe tt (just tt) (C.require tt) tt

  -- Use the same operational composition with the uncertified cursor.
  with-probe : Bool → System _ ⊤ _ _ _
  with-probe winning = C.at-cursor weight Available Probe {M = component winning} (λ _ → 0)

  -- The left system can announce between the two milestones.
  observed : X.Exec (with-probe true) (root , tt) (inj₁ start ∷ inj₂ tt ∷ inj₁ finish ∷ []) (end , tt)
  observed = X.emitted (C.protocol-public (choose true))
    (X.emitted (C.service-public announce (tt , tt)) (X.emitted (C.protocol-public complete) X.finished))

  -- The right system must choose one branch before it can announce or finish.
  after-start : ∀ flag {last} →
    X.Exec (with-probe false) (branch flag , tt) (inj₂ tt ∷ inj₁ finish ∷ []) last → ⊥
  after-start flag (X.internal (C.protocol-silent ()) _)
  after-start flag (X.internal (C.service-silent () _) _)
  after-start false (X.emitted (C.service-public announce (_ , ())) _)
  after-start true (X.emitted (C.service-public announce _) (X.internal (C.protocol-silent ()) _))
  after-start true (X.emitted (C.service-public announce _) (X.internal (C.service-silent () _) _))
  after-start true (X.emitted (C.service-public announce _) (X.emitted (C.protocol-public ()) _))

  -- There is no right execution of the observed three-action word.
  no-word : ∀ {last} →
    X.Exec (with-probe false) (root , tt) (inj₁ start ∷ inj₂ tt ∷ inj₁ finish ∷ []) last → ⊥
  no-word (X.internal (C.protocol-silent ()) _)
  no-word (X.internal (C.service-silent () _) _)
  no-word (X.emitted (C.protocol-public (choose flag)) rest) = after-start flag rest

-- Matching all terminal tests on every isolated word is insufficient for this probe.
isolated-equivalent : May.MayEquivalent (component true) (component false) root root
isolated-equivalent = isolated true false , isolated false true

-- The public guard can distinguish even at the level of trace inclusion.
separated : May.MayIncluded (with-probe true) (with-probe false) (root , tt) (root , tt) → ⊥
separated match with match observed
... | _ , run , _ = no-word run

-- The intermediate positive answer disappears when the protocol finishes.
not-persistent : C.History weight Available (component true) → ⊥
not-persistent history =
  proj₁ (C.persists history {test = tt} (X.emitted complete X.finished) tt) tt
