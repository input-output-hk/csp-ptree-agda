{-# OPTIONS --guardedness #-}

-- Exact one-hole contexts for separated parallel operands and lazy accumulators.
open import Level using (_⊔_) renaming (suc to lsuc)
open import Process_Trees using (AnyTypes)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_)
module CSP.Runtime.Focus {ℓ ℓe ℓr σ} {Ev : Set ℓ → Set ℓe}
  (Ev-≟ : (x y : AnyTypes Ev) → Dec (x ≡ y)) where

open import Data.Maybe using (just)
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (refl; trans; cong)
import CSP.Runtime.Separation as Separation
private
  module S = Separation {ℓr = ℓr} {σ = σ} Ev-≟
  module R = S.R
open S using (Scope; _⊆_; Disjoint; Unique; Older; Separated)
open R using (Runtime; parallel; pool; visible)

-- A focus stores every untouched operand and future family literally. It never
-- asserts unconditional parallel congruence or equality of receive functions.
data Context (hole : Scope) : Scope → Set (lsuc ℓ ⊔ ℓe ⊔ lsuc σ) where
  here : Context hole hole
  widen : ∀ {scope sub} → sub ⊆ scope → Context hole sub → Context hole scope
  left : ∀ {scope T U Q} → T ⊆ scope → U ⊆ scope → Disjoint T U
    → Context hole T → Separated U Q → Context hole scope
  right : ∀ {scope T U P} → T ⊆ scope → U ⊆ scope → Disjoint T U
    → Separated T P → Context hole U → Context hole scope
  running : ∀ {scope} {F : ℕ → Scope} {G : ℕ → Runtime} {k : ℕ} → Unique F → (∀ i → F i ⊆ scope)
    → (∀ i → Separated (F i) (G i)) → Context hole (Older F k)
    → Context hole scope

-- Plugging keeps the actual CSP runtime syntax and both lazy counters unchanged.
plug : ∀ {hole scope} → Context hole scope → Runtime → Runtime
plug here P = P
plug (widen inclusion context) P = plug context P
plug (left {Q = Q} first second apart context partner) P = parallel (plug context P) Q
plug (right {P = Q} first second apart partner context) P = parallel Q (plug context P)
plug (running {G = G} {k = k} unique include family context) P = pool G k (plug context P)

-- Owned holes yield a certificate for the exact whole runtime, including latent copies.
scoped : ∀ {hole scope P} (context : Context hole scope) → Separated hole P → Separated scope (plug context P)
scoped here proof = proof
scoped (widen inclusion context) proof = S.widen inclusion (scoped context proof)
scoped (left first second apart context partner) proof = S.interleave first second apart (scoped context proof) partner
scoped (right first second apart partner context) proof = S.interleave first second apart partner (scoped context proof)
scoped (running unique include family context) proof = S.replicate unique include family (scoped context proof)

-- An exact local visible successor lifts without taking any partner offer.
visible-lift : ∀ {hole scope P Q at a} (context : Context hole scope)
  → Separated hole P → visible P at a ≡ just Q
  → visible (plug context P) at a ≡ just (plug context Q)
visible-lift here proof found = found
visible-lift (widen inclusion context) proof found = visible-lift context proof found
visible-lift (left first second apart context partner) proof found =
  S.parallel-left-visible (scoped context proof) partner apart (visible-lift context proof found)
visible-lift (right first second apart partner context) proof found =
  S.parallel-right-visible partner (scoped context proof) apart (visible-lift context proof found)
visible-lift (running unique include family context) proof found =
  S.pool-running-visible unique family (scoped context proof) (visible-lift context proof found)

-- Compose a local role focus with an enclosing session/outer/pool focus.
compose : ∀ {hole middle scope} → Context middle scope → Context hole middle → Context hole scope
compose here inner = inner
compose (widen inclusion outer) inner = widen inclusion (compose outer inner)
compose (left first second apart outer partner) inner = left first second apart (compose outer inner) partner
compose (right first second apart partner outer) inner = right first second apart partner (compose outer inner)
compose (running unique include family outer) inner = running unique include family (compose outer inner)

-- Composition agrees by ordinary syntax equality; no PTree eta/extensionality is used.
plug-compose : ∀ {hole middle scope} (outer : Context middle scope) (inner : Context hole middle) P
  → plug (compose outer inner) P ≡ plug outer (plug inner P)
plug-compose here inner P = refl
plug-compose (widen inclusion outer) inner P = plug-compose outer inner P
plug-compose (left {Q = Q} first second apart outer partner) inner P = cong (λ X → parallel X Q) (plug-compose outer inner P)
plug-compose (right {P = Q} first second apart partner outer) inner P = cong (parallel Q) (plug-compose outer inner P)
plug-compose (running {G = G} {k = k} unique include family outer) inner P = cong (pool G k) (plug-compose outer inner P)

-- A location certifies an actual component of a particular unchanged whole tree.
record Located (hole scope : Scope) (component whole : Runtime) : Set (lsuc ℓ ⊔ ℓe ⊔ lsuc σ) where
  constructor located
  field
    context : Context hole scope
    exact : plug context component ≡ whole
open Located public

-- The root of a runtime is its identity location.
identity-location : ∀ scope P → Located scope scope P P
identity-location scope P = located here refl

-- Nested locations compose with exact syntax equality at both boundaries.
inside : ∀ {hole middle scope P Q R} → Located middle scope Q R → Located hole middle P Q → Located hole scope P R
inside (located outer outer-exact) (located inner inner-exact) = located (compose outer inner)
  (trans (plug-compose outer inner _) (trans (cong (plug outer) inner-exact) outer-exact))
