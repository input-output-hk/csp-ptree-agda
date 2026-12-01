{-# OPTIONS --safe --guardedness #-}

-- Finite may observations and their relationship to stepwise matching.
module Semantics.Observation.MayTesting where

open import Level using (_⊔_) renaming (suc to lsuc)
open import Data.Product using (Σ; Σ-syntax; _×_; _,_)
open import Data.Unit.Polymorphic using (⊤; tt)
open import Semantics.Observation.Core
open import Semantics.Observation.Execution
open import Semantics.Observation.Simulation

module _ {a t s r o s′ r′ o′} {A : Set a} {T : Set t}
  (M : System A T s r o) (N : System A T s′ r′ o′) where

  -- Every finite public run has one target run agreeing on ALL terminal tests.
  MayIncluded : State M → State N → Set (a ⊔ t ⊔ s ⊔ r ⊔ o ⊔ s′ ⊔ r′ ⊔ o′)
  MayIncluded p q = ∀ {as p′} → Exec M p as p′
    → Σ[ q′ ∈ State N ] (Exec N q as q′ × Agreement M N p′ q′)

  -- Selected tests may be chosen after the source run; the target run may depend
  -- on that selection. Selections are arbitrary predicates, not just finite sets.
  MayTestingIncluded : ∀ {c} → State M → State N
    → Set (a ⊔ t ⊔ s ⊔ r ⊔ o ⊔ s′ ⊔ r′ ⊔ o′ ⊔ lsuc c)
  MayTestingIncluded {c} p q = ∀ {as p′} → Exec M p as p′ → (Selected : T → Set c)
    → Σ[ q′ ∈ State N ] (Exec N q as q′ × (∀ test → Selected test →
      (passes M p′ test → passes N q′ test) × (passes N q′ test → passes M p′ test)))

  -- Whole-theory matching supplies a witness for any later selection of tests.
  all-to-selected : ∀ {c p q} → MayIncluded p q → MayTestingIncluded {c} p q
  all-to-selected included run selected with included run
  ... | q′ , target , tests = q′ , target , (λ test _ → tests test)

  -- Since every predicate is allowed, selecting all tests recovers whole-theory
  -- matching constructively, without a compactness or choice assumption.
  selected-to-all : ∀ {c p q} → MayTestingIncluded {c} p q → MayIncluded p q
  selected-to-all {c} included run with included run (λ _ → ⊤ {c})
  ... | q′ , target , tests = q′ , target , (λ test → tests test tt)

  -- Simulation supplies matching finite runs and their final test agreement.
  sim-may : ∀ {p q} → Sim M N p q → MayIncluded p q
  sim-may sim run with sim-replay M N sim run
  ... | q′ , target , residual = q′ , target , residual .Sim.tests

-- May equivalence is mutual finite-run inclusion, not a coinductive bisimulation.
MayEquivalent : ∀ {a t s r o s′ r′ o′} {A : Set a} {T : Set t}
  → (M : System A T s r o) (N : System A T s′ r′ o′) → State M → State N
  → Set (a ⊔ t ⊔ s ⊔ r ⊔ o ⊔ s′ ⊔ r′ ⊔ o′)
MayEquivalent M N p q = MayIncluded M N p q × MayIncluded N M q p

-- Identity executions witness reflexivity of finite may inclusion.
may-refl : ∀ {a t s r o} {A : Set a} {T : Set t}
  (M : System A T s r o) (p : State M) → MayIncluded M M p p
may-refl M p run = _ , run , agreement-refl M _

-- May inclusion composes by matching the intermediate finite run.
may-trans : ∀ {a t s r o s′ r′ o′ s″ r″ o″} {A : Set a} {T : Set t}
  {M : System A T s r o} {N : System A T s′ r′ o′} {O : System A T s″ r″ o″} {p q z}
  → MayIncluded M N p q → MayIncluded N O q z → MayIncluded M O p z
may-trans {M = M} {N = N} {O = O} mn no {p′ = p′} run with mn run
... | q′ , middle , first with no middle
...   | z′ , last , second = z′ , last ,
  agreement-trans {M = M} {N = N} {O = O} {p = p′} {q = q′} {z = z′} first second

-- A shared observational bisimulation yields finite may equivalence.
bisim-may : ∀ {a t s r o s′ r′ o′} {A : Set a} {T : Set t}
  {M : System A T s r o} {N : System A T s′ r′ o′} {p q}
  → Bisim M N p q → MayEquivalent M N p q
bisim-may {M = M} {N = N} bis = sim-may M N (bisim-sim bis) ,
  sim-may N M (bisim-sim (bisim-sym bis))
