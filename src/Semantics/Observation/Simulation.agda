{-# OPTIONS --safe --guardedness #-}

-- Coinductive matching with state-test agreement for arbitrary observed systems.
module Semantics.Observation.Simulation where

open import Level using (_⊔_)
open import Data.Product using (Σ; Σ-syntax; _×_; _,_)
open import Semantics.Observation.Core
open import Semantics.Observation.Execution

module _ {a t s r o s′ r′ o′} {A : Set a} {T : Set t}
  (M : System A T s r o) (N : System A T s′ r′ o′) where

  -- Simulation matches each step forward and preserves the entire test theory.
  record Sim (p : State M) (q : State N) : Set (a ⊔ t ⊔ s ⊔ r ⊔ o ⊔ s′ ⊔ r′ ⊔ o′) where
    coinductive
    field
      tests : Agreement M N p q
      match : ∀ {l p′} → step M p l p′
        → Σ[ q′ ∈ State N ] (WeakStep N q l q′ × Sim p′ q′)

  -- Bisimulation has a shared residual relation for both directions of matching.
  -- It is deliberately not defined as a pair of independent simulations.
  record Bisim (p : State M) (q : State N) : Set (a ⊔ t ⊔ s ⊔ r ⊔ o ⊔ s′ ⊔ r′ ⊔ o′) where
    coinductive
    field
      tests : Agreement M N p q
      forward : ∀ {l p′} → step M p l p′
        → Σ[ q′ ∈ State N ] (WeakStep N q l q′ × Bisim p′ q′)
      backward : ∀ {l q′} → step N q l q′
        → Σ[ p′ ∈ State M ] (WeakStep M p l p′ × Bisim p′ q′)

  -- Stepwise matching replays any finite source observation to related residuals.
  sim-replay : ∀ {p q p′ as} → Sim p q → Exec M p as p′
    → Σ[ q′ ∈ State N ] (Exec N q as q′ × Sim p′ q′)
  sim-replay sim finished = _ , finished , sim
  sim-replay sim (internal event rest) with sim .Sim.match event
  ... | q₁ , first , next with sim-replay next rest
  ...   | q′ , tail , last = q′ , exec-append N (weak-exec N first) tail , last
  sim-replay sim (emitted event rest) with sim .Sim.match event
  ... | q₁ , first , next with sim-replay next rest
  ...   | q′ , tail , last = q′ , exec-append N (weak-exec N first) tail , last

  -- Replay also matches weak steps, using exact empty/singleton-word conversion.
  sim-weak : ∀ {p q p′ l} → Sim p q → WeakStep M p l p′
    → Σ[ q′ ∈ State N ] (WeakStep N q l q′ × Sim p′ q′)
  sim-weak sim event with sim-replay sim (weak-exec M event)
  ... | q′ , run , next = q′ , exec-weak N run , next

  -- Replay a finite run while retaining the shared bisimulation relation.
  bisim-replay : ∀ {p q p′ as} → Bisim p q → Exec M p as p′
    → Σ[ q′ ∈ State N ] (Exec N q as q′ × Bisim p′ q′)
  bisim-replay bis finished = _ , finished , bis
  bisim-replay bis (internal event rest) with bis .Bisim.forward event
  ... | q₁ , first , next with bisim-replay next rest
  ...   | q′ , tail , last = q′ , exec-append N (weak-exec N first) tail , last
  bisim-replay bis (emitted event rest) with bis .Bisim.forward event
  ... | q₁ , first , next with bisim-replay next rest
  ...   | q′ , tail , last = q′ , exec-append N (weak-exec N first) tail , last

  -- The retained residual relation also matches any weak source transition.
  bisim-weak : ∀ {p q p′ l} → Bisim p q → WeakStep M p l p′
    → Σ[ q′ ∈ State N ] (WeakStep N q l q′ × Bisim p′ q′)
  bisim-weak bis event with bisim-replay bis (weak-exec M event)
  ... | q′ , run , next = q′ , exec-weak N run , next

-- Every state observationally simulates itself.
sim-refl : ∀ {a t s r o} {A : Set a} {T : Set t}
  (M : System A T s r o) (p : State M) → Sim M M p p
sim-refl M p .Sim.tests = agreement-refl M p
sim-refl M p .Sim.match event = _ , step-weak M event , sim-refl M _

-- Bisimulation is reflexive under the same test interpretation.
bisim-refl : ∀ {a t s r o} {A : Set a} {T : Set t}
  (M : System A T s r o) (p : State M) → Bisim M M p p
bisim-refl M p .Bisim.tests = agreement-refl M p
bisim-refl M p .Bisim.forward event = _ , step-weak M event , bisim-refl M _
bisim-refl M p .Bisim.backward event = _ , step-weak M event , bisim-refl M _

-- Reverse a shared bisimulation, including heterogeneous state carriers.
bisim-sym : ∀ {a t s r o s′ r′ o′} {A : Set a} {T : Set t}
  {M : System A T s r o} {N : System A T s′ r′ o′} {p q}
  → Bisim M N p q → Bisim N M q p
bisim-sym {M = M} {N = N} {p = p} {q = q} bis .Bisim.tests =
  agreement-sym {M = M} {N = N} {p = p} {q = q} (bis .Bisim.tests)
bisim-sym bis .Bisim.forward event with bis .Bisim.backward event
... | p′ , weak , next = p′ , weak , bisim-sym next
bisim-sym bis .Bisim.backward event with bis .Bisim.forward event
... | q′ , weak , next = q′ , weak , bisim-sym next

-- Forget the backward clause to obtain a forward simulation.
bisim-sim : ∀ {a t s r o s′ r′ o′} {A : Set a} {T : Set t}
  {M : System A T s r o} {N : System A T s′ r′ o′} {p q}
  → Bisim M N p q → Sim M N p q
bisim-sim bis .Sim.tests = bis .Bisim.tests
bisim-sim bis .Sim.match event with bis .Bisim.forward event
... | q′ , weak , next = q′ , weak , bisim-sim next

-- Simulation composes by replaying the first match through the second system.
sim-trans : ∀ {a t s r o s′ r′ o′ s″ r″ o″} {A : Set a} {T : Set t}
  {M : System A T s r o} {N : System A T s′ r′ o′} {O : System A T s″ r″ o″} {p q z}
  → Sim M N p q → Sim N O q z → Sim M O p z
sim-trans {M = M} {N = N} {O = O} {p = p} {q = q} {z = z} mn no .Sim.tests =
  agreement-trans {M = M} {N = N} {O = O} {p = p} {q = q} {z = z} (mn .Sim.tests) (no .Sim.tests)
sim-trans {N = N} {O = O} mn no .Sim.match event with mn .Sim.match event
... | q′ , first , next with sim-weak N O no first
...   | z′ , second , last = z′ , second , sim-trans next last

-- Shared bisimulations compose without replacing them by mutual simulation.
bisim-trans : ∀ {a t s r o s′ r′ o′ s″ r″ o″} {A : Set a} {T : Set t}
  {M : System A T s r o} {N : System A T s′ r′ o′} {O : System A T s″ r″ o″} {p q z}
  → Bisim M N p q → Bisim N O q z → Bisim M O p z
bisim-trans {M = M} {N = N} {O = O} {p = p} {q = q} {z = z} mn no .Bisim.tests =
  agreement-trans {M = M} {N = N} {O = O} {p = p} {q = q} {z = z} (mn .Bisim.tests) (no .Bisim.tests)
bisim-trans {N = N} {O = O} mn no .Bisim.forward event with mn .Bisim.forward event
... | q′ , first , next with bisim-weak N O no first
...   | z′ , second , last = z′ , second , bisim-trans next last
bisim-trans {M = M} {N = N} mn no .Bisim.backward event with no .Bisim.backward event
... | q′ , first , next with bisim-weak N M (bisim-sym mn) first
...   | p′ , second , last = p′ , second , bisim-trans (bisim-sym last) next
