{-# OPTIONS --safe --guardedness #-}

-- Interleave an independent service that can test the available public observations.
module Semantics.Observation.Context where

open import Level using (_⊔_) renaming (suc to lsuc)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit.Polymorphic using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; cong; trans)
open import Relation.Nullary using (¬_)
open import Semantics.Observation.Core
import Semantics.Observation.Execution as X
import Semantics.Observation.MayTesting as May

-- A service may move unconditionally or branch on either answer to a public test.
data Guard {t} (T : Set t) : Set t where
  unguarded : Guard T
  require reject : T → Guard T

module _ {a t d} {A : Set a} {T : Set t}
  (weight : A → ℕ) (Available : ℕ → T → Set d) where

  -- Internal protocol steps have zero weight.
  cost : Maybe A → ℕ
  cost nothing = 0
  cost (just action) = weight action

  -- Only protocol actions contribute to the public cursor.
  advance : Maybe A → ℕ → ℕ
  advance label n = cost label + n

  -- An available test has the same answer after any finite continuation.
  record History {s r o} (M : System A T s r o) : Set (lsuc (a ⊔ t ⊔ d ⊔ s ⊔ r ⊔ o)) where
    field
      cursor : State M → ℕ
      counts : ∀ {p q label} → step M p label q → cursor q ≡ advance label (cursor p)
      persists : ∀ {p q actions test} → X.Exec M p actions q → Available (cursor p) test →
        (passes M p test → passes M q test) × (passes M q test → passes M p test)
  open History public

  -- Keep scope at the original cursor even when interpreting evidence at the final state.
  Enabled : ∀ {o} → (T → Set o) → ℕ → Guard T → Set (d ⊔ o)
  Enabled holds n unguarded = ⊤
  Enabled holds n (require test) = Available n test × holds test
  Enabled holds n (reject test) = Available n test × ¬ holds test

  -- Equivalent answers transfer both success guards and failure guards.
  transfer : ∀ {o o′} {holds : T → Set o} {holds′ : T → Set o′} {n guard} →
    (∀ {test} → Available n test → (holds test → holds′ test) × (holds′ test → holds test)) →
    Enabled holds n guard → Enabled holds′ n guard
  transfer {guard = unguarded} agrees _ = tt
  transfer {guard = require test} agrees (scope , yes) = scope , proj₁ (agrees scope) yes
  transfer {guard = reject test} agrees (scope , no) = scope , λ yes → no (proj₂ (agrees scope) yes)

  module _ {b c m} {B : Set b} {C : Set c}
    (Move : C → Maybe B → Guard T → C → Set m) where

    -- Keep the service state disjoint and tag visible moves by their origin.
    data Step {s r o} {M : System A T s r o} (position : State M → ℕ) :
        State M × C → Maybe (A ⊎ B) → State M × C → Set (a ⊔ b ⊔ t ⊔ d ⊔ c ⊔ m ⊔ s ⊔ r ⊔ o) where
      protocol-silent : ∀ {p q service} → step M p nothing q →
        Step position (p , service) nothing (q , service)
      protocol-public : ∀ {p q service action} → step M p (just action) q →
        Step position (p , service) (just (inj₁ action)) (q , service)
      service-silent : ∀ {p from to guard} → Move from nothing guard to →
        Enabled (passes M p) (position p) guard →
        Step position (p , from) nothing (p , to)
      service-public : ∀ {p from to action guard} → Move from (just action) guard to →
        Enabled (passes M p) (position p) guard →
        Step position (p , from) (just (inj₂ action)) (p , to)

    -- The service emits events and the final tests still inspect the protocol frame.
    at-cursor : ∀ {s r o} {M : System A T s r o} → (State M → ℕ) →
      System (A ⊎ B) T (s ⊔ c) (a ⊔ b ⊔ t ⊔ d ⊔ c ⊔ m ⊔ s ⊔ r ⊔ o) o
    at-cursor {M = M} position .State = State M × C
    at-cursor {M = M} position .step = Step {M = M} position
    at-cursor {M = M} position .passes (p , _) = passes M p

    -- Use the same operational system at the cursor certified by a history proof.
    composed : ∀ {s r o} {M : System A T s r o} → History M →
      System (A ⊎ B) T (s ⊔ c) (a ⊔ b ⊔ t ⊔ d ⊔ c ⊔ m ⊔ s ⊔ r ⊔ o) o
    composed {M = M} history = at-cursor {M = M} (cursor history)

    -- Run a segment of the native protocol while the service stays idle.
    protocol-run : ∀ {s r o} {M : System A T s r o} (history : History M) {p q actions service} →
      X.Exec M p actions q → X.Exec (composed history) (p , service) (map inj₁ actions) (q , service)
    protocol-run history X.finished = X.finished
    protocol-run history (X.internal event rest) =
      X.internal (protocol-silent event) (protocol-run history rest)
    protocol-run history (X.emitted event rest) =
      X.emitted (protocol-public event) (protocol-run history rest)

    private
      -- A schedule records service moves at their exact public positions.
      -- Each guard is justified in the final protocol state at its original scope.
      data Schedule {s r o} (M : System A T s r o) (final : State M) :
          ℕ → C → List A → List (A ⊎ B) → C → Set (a ⊔ b ⊔ t ⊔ d ⊔ c ⊔ m ⊔ o) where
        done : ∀ {n service} → Schedule M final n service [] [] service
        protocol : ∀ {n from to action actions all} →
          Schedule M final (advance (just action) n) from actions all to →
          Schedule M final n from (action ∷ actions) (inj₁ action ∷ all) to
        silent : ∀ {n from middle to guard actions all} → Move from nothing guard middle →
          Enabled (passes M final) n guard → Schedule M final n middle actions all to →
          Schedule M final n from actions all to
        announce : ∀ {n from middle to action guard actions all} → Move from (just action) guard middle →
          Enabled (passes M final) n guard → Schedule M final n middle actions all to →
          Schedule M final n from actions (inj₂ action ∷ all) to

      -- Extract an actual run of the protocol and remember where all service moves occur.
      extract : ∀ {s r o} {M : System A T s r o} (history : History M)
        {p q from to all} → X.Exec (composed history) (p , from) all (q , to) →
        Σ[ actions ∈ List A ] X.Exec M p actions q × Schedule M q (cursor history p) from actions all to
      extract history X.finished = [] , X.finished , done
      extract {M = M} history (X.internal (protocol-silent event) rest) with extract history rest
      ... | actions , base , plan = actions , X.internal event base ,
        subst (λ n → Schedule M _ n _ actions _ _) (counts history event) plan
      extract {M = M} history (X.emitted (protocol-public event) rest) with extract history rest
      ... | _ , base , plan = _ , X.emitted event base ,
        protocol (subst (λ n → Schedule M _ n _ _ _ _) (counts history event) plan)
      extract history (X.internal (service-silent move guard) rest) with extract history rest
      ... | actions , base , plan = actions , base ,
        silent move (transfer (persists history base) guard) plan
      extract history (X.emitted (service-public move guard) rest) with extract history rest
      ... | actions , base , plan = actions , base ,
        announce move (transfer (persists history base) guard) plan

      -- Split a protocol run at its first public action, preserving hidden moves.
      front : ∀ {s r o} {M : System A T s r o} {p q action actions} →
        X.Exec M p (action ∷ actions) q →
        Σ[ before ∈ State M ] Σ[ after ∈ State M ]
          X.SilentStar M p before × step M before (just action) after × X.Exec M after actions q
      front (X.emitted event rest) = _ , _ , X.stay , event , rest
      front (X.internal event rest) with front rest
      ... | before , after , prefix , emitted , tail =
        before , after , X.advance event prefix , emitted , tail

      -- Hidden protocol padding preserves the cursor at each insertion point.
      silent-count : ∀ {s r o} {M : System A T s r o} (history : History M) {p q} →
        X.SilentStar M p q → cursor history q ≡ cursor history p
      silent-count history X.stay = refl
      silent-count history (X.advance event rest) rewrite silent-count history rest = counts history event

      -- Embed a silent protocol segment with the service fixed in place.
      pad : ∀ {s r o} {M : System A T s r o} (history : History M) {p q z service all} →
        X.SilentStar M p q → X.Exec (composed history) (q , service) all z →
        X.Exec (composed history) (p , service) all z
      pad history X.stay rest = rest
      pad history (X.advance event prefix) rest = X.internal (protocol-silent event) (pad history prefix rest)

      -- Transfer final guard evidence back to the relevant state of the matched run.
      replay-guard : ∀ {s r o s′ r′ o′}
        {M : System A T s r o} {N : System A T s′ r′ o′} (history : History N)
        {final p q n actions guard} → n ≡ cursor history p →
        Agreement M N final q → X.Exec N p actions q →
        Enabled (passes M final) n guard → Enabled (passes N p) (cursor history p) guard
      replay-guard {M = M} history {final = final} {guard = guard} refl agrees run evidence =
        transfer (λ scope → proj₂ (persists history run scope) , proj₁ (persists history run scope))
          (transfer (λ {test} _ → agrees test) evidence)

      -- Follow the same schedule using the matched protocol execution in full.
      replay : ∀ {s r o s′ r′ o′}
        {M : System A T s r o} {N : System A T s′ r′ o′} (history : History N)
        {final p q n from to actions all} → n ≡ cursor history p →
        Agreement M N final q → Schedule M final n from actions all to → X.Exec N p actions q →
        X.Exec (composed history) (p , from) all (q , to)
      replay {N = N} history clock agrees done run = pad history (X.exec-silent N run) X.finished
      replay history {n = n} clock agrees (protocol {action = action} plan) run with front run
      ... | _ , after , prefix , event , tail =
        pad history prefix (X.emitted (protocol-public event) (replay history next agrees plan tail))
        where
        -- The matched run consumed the same public action after silent padding.
        next : advance (just action) n ≡ cursor history after
        next = trans (cong (advance (just action)) (trans clock (sym (silent-count history prefix))))
          (sym (counts history event))
      replay {M = M} history {final = final} clock agrees (silent move guard plan) run =
        X.internal (service-silent move (replay-guard {M = M} history {final = final} clock agrees run guard))
          (replay history clock agrees plan run)
      replay {M = M} history {final = final} clock agrees (announce move guard plan) run =
        X.emitted (service-public move (replay-guard {M = M} history {final = final} clock agrees run guard))
          (replay history clock agrees plan run)

    -- The whole protocol run can be matched before placing any service moves.
    may-included : ∀ {s r o s′ r′ o′}
      {M : System A T s r o} {N : System A T s′ r′ o′}
      (left : History M) (right : History N) {p q service} →
      cursor left p ≡ cursor right q → May.MayIncluded M N p q →
      May.MayIncluded (composed left) (composed right) (p , service) (q , service)
    may-included left right clock match {p′ = final , service} run with extract left run
    ... | actions , base , plan with match base
    ...   | target , run′ , agrees = (target , service) , replay right clock agrees plan run′ , agrees

    -- Replacing a component by a finite-may equivalent one preserves this composition.
    may-equivalent : ∀ {s r o s′ r′ o′}
      {M : System A T s r o} {N : System A T s′ r′ o′}
      (left : History M) (right : History N) {p q service} →
      cursor left p ≡ cursor right q → May.MayEquivalent M N p q →
      May.MayEquivalent (composed left) (composed right) (p , service) (q , service)
    may-equivalent left right clock (forward , backward) =
      may-included left right clock forward , may-included right left (sym clock) backward
