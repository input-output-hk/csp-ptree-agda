{-# OPTIONS --guardedness #-}

-- Independent scheduler calibration: collisions, counters, and complete native runs.
module CSP.Runtime.ReplicationChecks where

open import Level using (0ℓ)
open import Data.Bool using (Bool; true; _≟_)
open import Data.Unit.Polymorphic using (⊤)
open import Data.Maybe using (just)
open import Data.List using (List; []; _∷_; map)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Relation.Nullary using (Dec; yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Class.DecEq.Core using (DecEq)
open import Process_Trees using (AnyTypes; ExtI)
import CSP.Runtime.Replication as R

-- A single typed wire suffices to create genuine same-event collisions.
data Channel : Set → Set where
  wire : Channel Bool

-- Every available typed channel has exactly the same constructor and carrier.
channel-≟ : (x y : AnyTypes Channel) → Dec (x ≡ y)
channel-≟ (_ , wire) (_ , wire) = yes refl

-- The independent runtime instance has no security-protocol imports.
module Scheduler = R {ℓr = 0ℓ} channel-≟
open Scheduler
open import Semantics.LTS {E = Channel} {I = ExtI Channel} using (Event√; evl; evLabel)
open import Semantics.Failures {E = Channel} {I = ExtI Channel} using (_⟹⟨_⟩_)

-- Output compares actual Boolean payloads, not just channels.
bool-equality : DecEq Bool
bool-equality .DecEq._≟_ = _≟_

-- A concrete role emits one value and stops.
emit : Runtime
emit = send bool-equality wire true stop

-- The complete raw codec is just the value on the sole typed wire.
channel : Bool → AnyTypes Channel
channel _ = Bool , wire

-- The codec encodes every event without erasing its payload.
event : Bool → Event√ (⊤ {0ℓ})
event value = evl (evLabel Bool wire value)

-- Raw encoding agrees with the native typed channel and value.
codec-law : ∀ value → event value ≡ evl (evLabel Bool wire value)
codec-law _ = refl

-- Decode any native nontermination event on the sole wire.
decode : ∀ {A} → Channel A → A → Bool
decode wire value = value

-- Total decoding restores exactly the event supplied by the native LTS.
decode-law : ∀ {A} (ch : Channel A) value → event (decode ch value) ≡ evl (evLabel A ch value)
decode-law wire value = refl

-- Instantiate raw execution and whole-native-run correspondence separately.
module Raw = Scheduler.Encoded Bool channel (λ value → value) event codec-law
module Full = Scheduler.Complete Bool channel (λ value → value) event codec-law decode decode-law

-- A shared visible event retains BOTH committed alternatives.
parallel-collision : visible (parallel emit emit) (Bool , wire) true
  ≡ just (par-choice emit emit stop stop)
parallel-collision = refl

-- Both continuations remain genuine scheduler silent transitions.
commit-left : Silent (par-choice emit emit stop stop) (parallel stop emit)
commit-left = par-commit-left

-- The competing original right operand remains available after a right commitment.
commit-right : Silent (par-choice emit emit stop stop) (parallel emit stop)
commit-right = par-commit-right

-- Rep retains a running/fresh collision and the exact current counter.
pool-collision : visible (pool (λ _ → emit) 7 emit) (Bool , wire) true
  ≡ just (rep-choice (λ _ → emit) 7 emit stop stop)
pool-collision = refl

-- Committing the running copy preserves counter seven.
commit-running : Silent (rep-choice (λ _ → emit) 7 emit stop stop) (pool (λ _ → emit) 7 stop)
commit-running = rep-commit-running

-- Committing the fresh copy increments the counter exactly once.
commit-fresh : Silent (rep-choice (λ _ → emit) 7 emit stop stop)
  (pool (λ _ → emit) 8 (parallel emit stop))
commit-fresh = rep-commit-fresh

-- A real finite run reaches the pending collision before any internal selection.
collision-run : Raw.Run (parallel emit emit) (true ∷ []) (par-choice emit emit stop stop)
collision-run = Raw.advance refl Raw.done

-- Soundness supplies an inhabited native trace with the exact pending endpoint.
native-collision : denote (parallel emit emit) ⟹⟨ map event (true ∷ []) ⟩
  denote (par-choice emit emit stop stop)
native-collision = Raw.run-sound collision-run

-- Whole-LTS completeness restores a raw log and the exact scheduler endpoint.
restored-native-collision : Σ[ raws ∈ List Bool ] Σ[ final ∈ Runtime ]
  (Raw.Run (parallel emit emit) raws final × map event (true ∷ []) ≡ map event raws
    × denote (par-choice emit emit stop stop) ≡ denote final)
restored-native-collision = Full.all-runs-complete (parallel emit emit) native-collision
