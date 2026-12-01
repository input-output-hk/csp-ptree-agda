{-# OPTIONS --safe --guardedness #-}

-- Finite, non-PTree checks for test sensitivity, silent padding, and branching.
module Semantics.Observation.Examples where

open import Level using (0ℓ)
open import Data.Empty using (⊥)
open import Data.Unit using (⊤; tt)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using ([]; _∷_)
open import Data.Product using (Σ; Σ-syntax; _×_; _,_; proj₁)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Semantics.Observation.Core
open import Semantics.Observation.Execution
open import Semantics.Observation.Simulation
open import Semantics.Observation.MayTesting

module Branching where

  -- The roots differ only by an additional short branch after action a.
  data State₀ : Set where
    p q combined short done : State₀

  -- The two possible continuations have independently observable actions b and c.
  data Action : Set where
    a b c : Action

  -- p = a.(b+c) + a.b; q = a.(b+c), with no internal transitions.
  data Step : State₀ → Maybe Action → State₀ → Set where
    p-long : Step p (just a) combined
    p-short : Step p (just a) short
    q-long : Step q (just a) combined
    do-b : Step combined (just b) done
    do-c : Step combined (just c) done
    short-b : Step short (just b) done

  -- Empty state tests isolate the usual simulation-versus-bisimulation distinction.
  system : System Action ⊥ 0ℓ 0ℓ 0ℓ
  system .State = State₀
  system .step = Step
  system .passes state ()

  -- A b-only state is simulated by one permitting both b and c.
  short-combined : Sim system system short combined
  short-combined .Sim.tests ()
  short-combined .Sim.match short-b = done , visible stay do-b stay , sim-refl system done

  -- q matches either p branch; the short branch needs only its b behavior.
  p-q : Sim system system p q
  p-q .Sim.tests ()
  p-q .Sim.match p-long = combined , visible stay q-long stay , sim-refl system combined
  p-q .Sim.match p-short = combined , visible stay q-long stay , short-combined

  -- p can match q by retaining its combined continuation.
  q-p : Sim system system q p
  q-p .Sim.tests ()
  q-p .Sim.match q-long = combined , visible stay p-long stay , sim-refl system combined

  -- Every internal path in this particular system is the empty path.
  silent-identity : ∀ {x y} → SilentStar system x y → x ≡ y
  silent-identity stay = refl
  silent-identity (advance () rest)

  -- q's sole a transition commits it to the combined continuation.
  q-target : ∀ {target} → WeakStep system q (just a) target → target ≡ combined
  q-target (visible before event after) with silent-identity before
  ... | refl with event
  ...   | q-long = sym (silent-identity after)

  -- Silent padding cannot make the short state offer c.
  no-short-c : ∀ {target} → WeakStep system short (just c) target → ⊥
  no-short-c (visible before event after) with silent-identity before
  ... | refl with event
  ...   | ()

  -- Matching p's short branch would require the impossible reverse c transition.
  not-bisimilar : ¬ Bisim system system p q
  not-bisimilar bis with bis .Bisim.forward p-short
  ... | target , weak , next with q-target weak
  ...   | refl with next .Bisim.backward do-c
  ...     | source , impossible , residual = no-short-c impossible

  -- Mutual simulation and may equivalence coexist with a bisimulation refutation.
  separation : (Sim system system p q × Sim system system q p)
    × MayEquivalent system system p q × ¬ Bisim system system p q
  separation = (p-q , q-p) , (sim-may system system p-q , sim-may system system q-p) , not-bisimilar

module PayloadTests where

  -- The two roots emit the same action but end in distinguishable observations.
  data State₀ : Set where
    startA startB valueA valueB : State₀

  -- The event label contains no payload; the final state test supplies it.
  data Action : Set where
    output : Action

  -- A single test asks whether the observed payload was A.
  data Test : Set where
    isA : Test

  -- Each root has exactly one output and then stops.
  data Step : State₀ → Maybe Action → State₀ → Set where
    emitA : Step startA (just output) valueA
    emitB : Step startB (just output) valueB

  -- Before output both tests fail; afterwards only valueA passes.
  passes₀ : State₀ → Test → Set
  passes₀ startA isA = ⊥
  passes₀ startB isA = ⊥
  passes₀ valueA isA = ⊤
  passes₀ valueB isA = ⊥

  -- This instance uses state tests independently of the public action labels.
  system : System Action Test 0ℓ 0ℓ 0ℓ
  system .State = State₀
  system .step = Step
  system .passes = passes₀

  -- The initial states themselves have identical test theories.
  initial-agreement : Agreement system system startA startB
  initial-agreement isA = (λ x → x) , (λ x → x)

  -- Both sources exhibit exactly the same one-action public word.
  same-word : Exec system startA (output ∷ []) valueA × Exec system startB (output ∷ []) valueB
  same-word = emitted emitA finished , emitted emitB finished

  -- Any matching B run must end at its B payload state.
  target-state : ∀ {target} → Exec system startB (output ∷ []) target → target ≡ valueB
  target-state (internal () rest)
  target-state (emitted emitB finished) = refl
  target-state (emitted emitB (internal () rest))

  -- Public labels alone do not establish may inclusion: the final test separates.
  not-may-included : ¬ MayIncluded system system startA startB
  not-may-included included with included (emitted emitA finished)
  ... | target , run , tests with target-state run
  ...   | refl = proj₁ (tests isA) tt

  -- The same separating terminal test refutes stepwise observational simulation.
  not-simulated : ¬ Sim system system startA startB
  not-simulated sim = not-may-included (sim-may system system sim)

module SilentPadding where

  -- An initial internal delay does not change any public action or state test.
  data State₀ : Set where
    delayed ready done : State₀

  -- There is one public action and no state tests.
  data Action : Set where
    pulse : Action

  -- The delayed root first takes one tau, then behaves like ready.
  data Step : State₀ → Maybe Action → State₀ → Set where
    delay : Step delayed nothing ready
    emit : Step ready (just pulse) done

  -- This independent instance exercises empty and nonempty internal padding.
  system : System Action ⊥ 0ℓ 0ℓ 0ℓ
  system .State = State₀
  system .step = Step
  system .passes state ()

  -- The delayed state and ready state satisfy the shared weak bisimulation.
  delay-bisimilar : Bisim system system delayed ready
  delay-bisimilar .Bisim.tests ()
  delay-bisimilar .Bisim.forward delay = ready , quiet stay , bisim-refl system ready
  delay-bisimilar .Bisim.backward emit = done , visible (advance delay stay) emit stay , bisim-refl system done

module DifferentStates where

  -- A separate state carrier prevents accidental reliance on equal state types.
  record Wrapped : Set where
    constructor wrap
    field underlying : SilentPadding.State₀

  -- Transitions are related by wrapping; no tree representation is involved.
  system : System SilentPadding.Action ⊥ 0ℓ 0ℓ 0ℓ
  system .State = Wrapped
  system .step (wrap p) a (wrap q) = SilentPadding.Step p a q
  system .passes state ()

  -- The generic bisimulation compares the original and wrapped carriers directly.
  wrapped-bisim : ∀ p → Bisim SilentPadding.system system p (wrap p)
  wrapped-bisim p .Bisim.tests ()
  wrapped-bisim p .Bisim.forward {p′ = p′} event = wrap p′ , step-weak system event , wrapped-bisim p′
  wrapped-bisim p .Bisim.backward {q′ = wrap q′} event = q′ ,
    step-weak SilentPadding.system event , wrapped-bisim q′
