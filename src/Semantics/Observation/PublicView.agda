{-# OPTIONS --safe --guardedness #-}

-- A public view rewrites labels and tests using metadata updated by public actions.
module Semantics.Observation.PublicView where

open import Level using (_⊔_)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Semantics.Observation.Core
import Semantics.Observation.Execution as X
import Semantics.Observation.MayTesting as May

module _ {a b k l t u} {A : Set a} {B : Set b} {K : Set k} {T : Set t} {U : Set u}
  (Route : K → A → B → K → Set l) (translate : K → U → T) where

  -- Only visible actions can update the part of the state used by the view.
  data Step {s r o} (M : System A T s r o) :
      State M × K → Maybe B → State M × K → Set (a ⊔ b ⊔ k ⊔ l ⊔ s ⊔ r) where
    silent : ∀ {p q meta} → step M p nothing q → Step M (p , meta) nothing (q , meta)
    visible : ∀ {p q from to original label} → Route from original label to →
      step M p (just original) q → Step M (p , from) (just label) (q , to)

  -- All final tests are translated at the exact metadata reached by the run.
  view : ∀ {s r o} → System A T s r o → System B U (s ⊔ k) (a ⊔ b ⊔ k ⊔ l ⊔ s ⊔ r) o
  view M .State = State M × K
  view M .step = Step M
  view M .passes (p , meta) test = passes M p (translate meta test)

  -- Record the same public transitions of the view alongside both words.
  data Trail : K → List A → List B → K → Set (a ⊔ b ⊔ k ⊔ l) where
    done : ∀ {meta} → Trail meta [] [] meta
    next : ∀ {from middle to original label actions observed} → Route from original label middle →
      Trail middle actions observed to → Trail from (original ∷ actions) (label ∷ observed) to

  private
    -- Project a run to its exact underlying execution and retain the metadata trail.
    project : ∀ {s r o} (M : System A T s r o) {p q from to observed} →
      X.Exec (view M) (p , from) observed (q , to) →
      Σ[ actions ∈ List A ] X.Exec M p actions q × Trail from actions observed to
    project M X.finished = [] , X.finished , done
    project M (X.internal (silent event) rest) with project M rest
    ... | actions , source , trail = actions , X.internal event source , trail
    project M (X.emitted (visible route event) rest) with project M rest
    ... | actions , source , trail = _ ∷ actions , X.emitted event source , next route trail

  -- Any match of the underlying word can follow the same metadata trail.
  follow : ∀ {s r o} (M : System A T s r o) {p q from to actions observed} →
    Trail from actions observed to → X.Exec M p actions q →
    X.Exec (view M) (p , from) observed (q , to)
  follow M trail (X.internal event rest) = X.internal (silent event) (follow M trail rest)
  follow M done X.finished = X.finished
  follow M (next route trail) (X.emitted event rest) =
    X.emitted (visible route event) (follow M trail rest)

  -- Reuse whole-run matching and translate every terminal test using the shared trail.
  may-included : ∀ {s r o s′ r′ o′} {M : System A T s r o} {N : System A T s′ r′ o′} {p q meta} →
    May.MayIncluded M N p q → May.MayIncluded (view M) (view N) (p , meta) (q , meta)
  may-included {M = M} {N = N} matched {p′ = final , meta} run with project M run
  ... | _ , source , trail with matched source
  ...   | target , path , tests = (target , meta) , follow N trail path , λ test → tests (translate meta test)

  -- Public metadata and the supported tests preserve finite may equivalence.
  may-equivalent : ∀ {s r o s′ r′ o′} {M : System A T s r o} {N : System A T s′ r′ o′} {p q meta} →
    May.MayEquivalent M N p q → May.MayEquivalent (view M) (view N) (p , meta) (q , meta)
  may-equivalent (forward , backward) = may-included forward , may-included backward
