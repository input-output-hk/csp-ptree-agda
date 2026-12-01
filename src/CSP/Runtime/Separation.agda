{-# OPTIONS --guardedness #-}

-- Channel ownership for lazy runtime pools, independent of application alphabets.
-- A certificate excludes overlapping offers and remains true after every step.
open import Level using (_⊔_) renaming (suc to lsuc)
open import Process_Trees using (AnyTypes)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_)
module CSP.Runtime.Separation {ℓ ℓe ℓr σ} {Ev : Set ℓ → Set ℓe}
  (Ev-≟ : (x y : AnyTypes Ev) → Dec (x ≡ y)) where

open import Data.Nat using (ℕ; suc; _<_)
open import Data.Nat.Properties using (<-irrefl; m≤n⇒m≤1+n; ≤-refl)
open import Data.Maybe using (just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (refl; subst)
open import Class.DecEq.Core using (DecEq)
import CSP.Runtime.Replication as Replication
module R = Replication {ℓr = ℓr} Ev-≟
open R using (Runtime; stop; receive; send; parallel; pool; par-choice; rep-choice;
  visible; receive-menu; send-menu; Silent)

-- Scopes describe scheduling channels, independently of values and observations.
Scope : Set (lsuc ℓ ⊔ ℓe ⊔ lsuc σ)
Scope = AnyTypes Ev → Set σ

-- Scope widening keeps the same runtime and channel membership evidence.
_⊆_ : Scope → Scope → Set (lsuc ℓ ⊔ ℓe ⊔ σ)
S ⊆ T = ∀ {at} → S at → T at

-- Disjoint scopes cannot both enable the same concrete visible event.
Disjoint : Scope → Scope → Set (lsuc ℓ ⊔ ℓe ⊔ σ)
Disjoint S T = ∀ {at} → S at → T at → ⊥

-- Each channel belongs to at most one replicated copy's scope.
Unique : (ℕ → Scope) → Set (lsuc ℓ ⊔ ℓe ⊔ σ)
Unique F = ∀ {i j at} → F i at → F j at → i ≡ j

-- The accumulator contains only copies already passed by the lazy counter.
Older : (ℕ → Scope) → ℕ → Scope
Older F k at = Σ[ i ∈ ℕ ] (i < k) × F i at

-- Increasing the counter retains every older channel owner.
older-step : ∀ {F k} → Older F k ⊆ Older F (suc k)
older-step (i , less , member) = i , m≤n⇒m≤1+n less , member

-- The just-started copy becomes an older copy at the incremented counter.
current-older : ∀ {F k} → F k ⊆ Older F (suc k)
current-older {k = k} member = k , ≤-refl , member

-- Uniqueness and the strict counter bound separate old and fresh scopes.
older-disjoint : ∀ {F k} → Unique F → Disjoint (Older F k) (F k)
older-disjoint unique (i , less , member) current =
  <-irrefl refl (subst (λ n → n < _) (unique member current) less)

-- Every accumulated owner is included when all copy scopes are included.
older-included : ∀ {S F k} → (∀ i → F i ⊆ S) → Older F k ⊆ S
older-included include (i , less , member) = include i member

-- This structural certificate retains scope bounds for every future pool copy.
-- No constructor licenses a pending collision: disjointness must be established.
data Separated (S : Scope) : Runtime → Set (lsuc ℓ ⊔ ℓe ⊔ lsuc σ) where
  stopped : Separated S stop
  input : ∀ {A} {e : Ev A} {next} → S (A , e)
    → (∀ a → Separated S (next a)) → Separated S (receive e next)
  output : ∀ {A} {eq : DecEq A} {e : Ev A} {a next} → S (A , e)
    → Separated S next → Separated S (send eq e a next)
  widen : ∀ {T P} → T ⊆ S → Separated T P → Separated S P
  interleave : ∀ {T U P Q} → T ⊆ S → U ⊆ S → Disjoint T U
    → Separated T P → Separated U Q → Separated S (parallel P Q)
  replicate : ∀ {F G k Q} → Unique F → (∀ i → F i ⊆ S)
    → (∀ i → Separated (F i) (G i)) → Separated (Older F k) Q
    → Separated S (pool G k Q)

-- Every offer of a certified process belongs to its declared scope.
offers : ∀ {S P at a Q} → Separated S P → visible P at a ≡ just Q → S at
offers stopped ()
offers {at = at} (input {A = A} {e = e} member next) found with Ev-≟ (A , e) at
... | yes refl = member
... | no _ with found
...   | ()
offers {at = at} {a = a} (output {A = A} {eq = eq} {e = e} {a = value} member next) found with Ev-≟ (A , e) at
... | yes refl with DecEq._≟_ eq a value
...   | yes _ = member
...   | no _ with found
...     | ()
offers {at = at} {a = a} (output {A = A} {eq = eq} {e = e} {a = value} member next) found | no _ with found
... | ()
offers (widen inclusion proof) found = inclusion (offers proof found)
offers {at = at} {a = a} (interleave {P = P} {Q = Q} left right apart p q) found
  with visible P at a in pl | visible Q at a in qr
... | just P′ | _ = left (offers p pl)
... | nothing | just Q′ = right (offers q qr)
... | nothing | nothing with found
...   | ()
offers {at = at} {a = a} (replicate {F = F} {G = G} {k = k} {Q = Q} unique include family running) found
  with visible Q at a in old | visible (G k) at a in fresh
... | just Q′ | _ = older-included include (offers running old)
... | nothing | just P′ = include k (offers (family k) fresh)
... | nothing | nothing with found
...   | ()

-- After a fresh copy steps, its residual joins the strictly older accumulator.
spawn : ∀ {S F G k Q P′} → Unique F → (∀ i → F i ⊆ S)
  → (∀ i → Separated (F i) (G i)) → Separated (Older F k) Q
  → Separated (F k) P′ → Separated S (pool G (suc k) (parallel Q P′))
spawn {F = F} {k = k} unique include family running fresh = replicate unique include family
  (interleave {T = Older F k} {U = F k}
    (older-step {F = F} {k = k}) (current-older {F = F} {k = k})
    (older-disjoint {F = F} {k = k} unique) running fresh)

-- All visible successors retain the exact original syntax and ownership bounds.
visible-preserved : ∀ {S P at a Q} → Separated S P → visible P at a ≡ just Q → Separated S Q
visible-preserved stopped ()
visible-preserved {S = S} {at = at} {a = a} (input {A = A} {e = e} member next) found with Ev-≟ (A , e) at
... | yes refl = subst (Separated S) (just-injective found) (next a)
... | no _ with found
...   | ()
visible-preserved {S = S} {at = at} {a = a} (output {A = A} {eq = eq} {e = e} {a = value} member next) found with Ev-≟ (A , e) at
... | yes refl with DecEq._≟_ eq a value
...   | yes _ = subst (Separated S) (just-injective found) next
...   | no _ with found
...     | ()
visible-preserved {at = at} {a = a} (output {A = A} {eq = eq} {e = e} {a = value} member next) found | no _ with found
... | ()
visible-preserved (widen inclusion proof) found = widen inclusion (visible-preserved proof found)
visible-preserved {S = S} {at = at} {a = a} (interleave {P = P} {Q = Q} left right apart p q) found
  with visible P at a in pl | visible Q at a in qr
... | just P′ | just Q′ = ⊥-elim (apart (offers p pl) (offers q qr))
... | just P′ | nothing = subst (Separated S) (just-injective found) (interleave left right apart (visible-preserved p pl) q)
... | nothing | just Q′ = subst (Separated S) (just-injective found) (interleave left right apart p (visible-preserved q qr))
... | nothing | nothing with found
...   | ()
visible-preserved {S = S} {at = at} {a = a} (replicate {F = F} {G = G} {k = k} {Q = Q} unique include family running) found
  with visible Q at a in old | visible (G k) at a in fresh
... | just Q′ | just P′ = ⊥-elim (older-disjoint {F = F} {k = k} unique {at = at} (offers running old) (offers (family k) fresh))
... | just Q′ | nothing = subst (Separated S) (just-injective found) (replicate unique include family (visible-preserved running old))
... | nothing | just P′ = subst (Separated S) (just-injective found) (spawn unique include family running (visible-preserved (family k) fresh))
... | nothing | nothing with found
...   | ()

-- In this runtime silent moves only propagate or resolve pending collisions.
-- Certified trees cannot contain such a pending state at any depth.
no-silent : ∀ {S P Q} → Separated S P → Silent P Q → ⊥
no-silent stopped ()
no-silent (input member next) ()
no-silent (output member next) ()
no-silent (widen inclusion proof) step = no-silent proof step
no-silent (interleave left right apart p q) (R.parallel-left step) = no-silent p step
no-silent (interleave left right apart p q) (R.parallel-right step) = no-silent q step
no-silent (replicate unique include family running) (R.pool-running step) = no-silent running step
no-silent (replicate {k = k} unique include family running) (R.pool-fresh step) = no-silent (family k) step

-- General silent preservation follows from the established impossibility result.
silent-preserved : ∀ {S P Q} → Separated S P → Silent P Q → Separated S Q
silent-preserved proof step = ⊥-elim (no-silent proof step)

-- A certified left operand's event cannot collide with a disjoint fixed partner.
parallel-left-visible : ∀ {T U P P′ Q at a} → Separated T P → Separated U Q
  → Disjoint T U → visible P at a ≡ just P′
  → visible (parallel P Q) at a ≡ just (parallel P′ Q)
parallel-left-visible {P = P} {Q = Q} {at = at} {a = a} p q apart found
  with visible Q at a in other
... | just Q′ = ⊥-elim (apart (offers p found) (offers q other))
... | nothing rewrite found = refl

-- Right operand lifting retains its exact runtime residual and fixed left partner.
parallel-right-visible : ∀ {T U P Q Q′ at a} → Separated T P → Separated U Q
  → Disjoint T U → visible Q at a ≡ just Q′
  → visible (parallel P Q) at a ≡ just (parallel P Q′)
parallel-right-visible {P = P} {Q = Q} {at = at} {a = a} p q apart found
  with visible P at a in other
... | just P′ = ⊥-elim (apart (offers p other) (offers q found))
... | nothing rewrite found = refl

-- An accumulator event leaves the next-copy counter unchanged.
pool-running-visible : ∀ {F G k Q Q′ at a} → Unique F
  → (∀ i → Separated (F i) (G i)) → Separated (Older F k) Q
  → visible Q at a ≡ just Q′ → visible (pool G k Q) at a ≡ just (pool G k Q′)
pool-running-visible {F = F} {G = G} {k = k} {at = at} {a = a} unique family running found
  with visible (G k) at a in other
... | just P′ = ⊥-elim (older-disjoint {F = F} {k = k} unique {at = at} (offers running found) (offers (family k) other))
... | nothing rewrite found = refl

-- A fresh event starts precisely the counter-indexed copy and increments once.
pool-fresh-visible : ∀ {F G k Q P′ at a} → Unique F
  → (∀ i → Separated (F i) (G i)) → Separated (Older F k) Q
  → visible (G k) at a ≡ just P′
  → visible (pool G k Q) at a ≡ just (pool G (suc k) (parallel Q P′))
pool-fresh-visible {F = F} {G = G} {k = k} {Q = Q} {at = at} {a = a} unique family running found
  with visible Q at a in other
... | just Q′ = ⊥-elim (older-disjoint {F = F} {k = k} unique {at = at} (offers running other) (offers (family k) found))
... | nothing rewrite found = refl
