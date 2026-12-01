{-# OPTIONS --guardedness #-}

-- Finite event budgets for separated, lazily replicated runtime trees.
open import Level using (_⊔_) renaming (suc to lsuc)
open import Process_Trees using (AnyTypes)
open import Data.Product using (proj₁)
open import Data.Nat using (ℕ; _+_; _≤_; suc)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_)
module CSP.Runtime.Budget {ℓ ℓe ℓr σ} {Ev : Set ℓ → Set ℓe}
  (Ev-≟ : (x y : AnyTypes Ev) → Dec (x ≡ y))
  (weight : (at : AnyTypes Ev) → proj₁ at → ℕ) where

open import Data.Nat.Properties using (≤-refl; ≤-trans; +-mono-≤; +-assoc; +-comm)
open import Data.Maybe using (just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (refl; subst; sym)
open import Class.DecEq.Core using (DecEq)
import CSP.Runtime.Separation as Separation
module S = Separation {ℓr = ℓr} {σ = σ} Ev-≟
open S using (Scope; _⊆_; Disjoint; Unique; Older)
module R = S.R
open R using (Runtime; stop; receive; send; parallel; pool; visible)

-- A pool reserves p k units for its still-unstarted copies. Its next copy's
-- allowance b k must fit alongside the reservation at the incremented counter.
data Budget (scope : Scope) : ℕ → Runtime → Set (lsuc ℓ ⊔ ℓe ⊔ lsuc σ) where
  stopped : Budget scope 0 stop
  input : ∀ {A} {e : Ev A} {next n} → scope (A , e)
    → (∀ a → weight (A , e) a ≡ 0)
    → (∀ a → Budget scope n (next a)) → Budget scope n (receive e next)
  output : ∀ {A} {eq : DecEq A} {e : Ev A} {a next n} → scope (A , e)
    → Budget scope n next → Budget scope (weight (A , e) a + n) (send eq e a next)
  widen : ∀ {T P n m} → T ⊆ scope → n ≤ m → Budget T n P → Budget scope m P
  interleave : ∀ {T U P Q n m} → T ⊆ scope → U ⊆ scope → Disjoint T U
    → Budget T n P → Budget U m Q → Budget scope (n + m) (parallel P Q)
  replicate : ∀ {F G k Q n} (b p : ℕ → ℕ) → Unique F
    → (∀ i → F i ⊆ scope) → (∀ i → b i + p (suc i) ≤ p i)
    → (∀ i → Budget (F i) (b i) (G i)) → Budget (Older F k) n Q
    → Budget scope (n + p k) (pool G k Q)

-- A budget retains the ownership certificate needed to exclude collisions.
separated : ∀ {scope n P} → Budget scope n P → S.Separated scope P
separated stopped = S.stopped
separated (input member free next) = S.input member (λ a → separated (next a))
separated (output member next) = S.output member (separated next)
separated (widen inclusion bound proof) = S.widen inclusion (separated proof)
separated (interleave left right apart p q) = S.interleave left right apart (separated p) (separated q)
separated (replicate b p unique include reserve family running) =
  S.replicate unique include (λ i → separated (family i)) (separated running)

-- Spending from the left component preserves the total bound.
left-bound : ∀ {w n′ n m} → w + n′ ≤ n → w + (n′ + m) ≤ n + m
left-bound {w} {n′} {n} {m} bound rewrite sym (+-assoc w n′ m) = +-mono-≤ bound ≤-refl

-- Spending from the right component commutes past the untouched left budget.
right-bound : ∀ {w m′ m n} → w + m′ ≤ m → w + (n + m′) ≤ n + m
right-bound {w} {m′} {m} {n} bound
  rewrite sym (+-assoc w n m′) | +-comm w n | +-assoc n w m′ = +-mono-≤ ≤-refl bound

-- Every visible move spends its own weight and leaves a certified remainder.
spend : ∀ {scope n P at a Q} → Budget scope n P → visible P at a ≡ just Q
  → Σ[ m ∈ ℕ ] (weight at a + m ≤ n) × Budget scope m Q
spend stopped ()
spend {scope = scope} {at = at} {a = a} (input {A = A} {e = e} {n = n} member free next) found
  with Ev-≟ (A , e) at
... | yes refl rewrite free a = n , ≤-refl , subst (Budget scope n) (just-injective found) (next a)
... | no _ with found
...   | ()
spend {scope = scope} {at = at} {a = a} (output {A = A} {eq = eq} {e = e} {a = value} {n = n} member next) found
  with Ev-≟ (A , e) at
... | yes refl with DecEq._≟_ eq a value
...   | yes refl = n , ≤-refl , subst (Budget scope n) (just-injective found) next
...   | no _ with found
...     | ()
spend {at = at} {a = a} (output {A = A} {eq = eq} {e = e} {a = value} member next) found | no _ with found
... | ()
spend (widen inclusion bound proof) found with spend proof found
... | m , spent , next = m , ≤-trans spent bound , widen inclusion ≤-refl next
spend {scope = scope} {at = at} {a = a}
  (interleave {P = P} {Q = Q} {n = n} {m = m} left right apart p q) found
  with visible P at a in pl | visible Q at a in qr
... | just P′ | just Q′ = ⊥-elim (apart (S.offers (separated p) pl) (S.offers (separated q) qr))
... | just P′ | nothing with spend p pl
...   | n′ , bound , next = n′ + m , left-bound {w = weight at a} {n′ = n′} bound ,
  subst (Budget scope (n′ + m)) (just-injective found) (interleave left right apart next q)
spend {scope = scope} {at = at} {a = a}
  (interleave {P = P} {Q = Q} {n = n} {m = m} left right apart p q) found | nothing | just Q′ with spend q qr
... | m′ , bound , next = n + m′ , right-bound {w = weight at a} {m′ = m′} bound ,
  subst (Budget scope (n + m′)) (just-injective found) (interleave left right apart p next)
spend (interleave left right apart p q) found | nothing | nothing with found
... | ()
spend {scope = scope} {at = at} {a = a}
  (replicate {F = F} {G = G} {k = k} {Q = Q} {n = n} b p unique include reserve family running) found
  with visible Q at a in old | visible (G k) at a in fresh
... | just Q′ | just P′ = ⊥-elim (S.older-disjoint {F = F} {k = k} unique
  (S.offers (separated running) old) (S.offers (separated (family k)) fresh))
... | just Q′ | nothing with spend running old
...   | n′ , bound , next = n′ + p k , left-bound {w = weight at a} {n′ = n′} bound ,
  subst (Budget scope (n′ + p k)) (just-injective found)
    (replicate b p unique include reserve family next)
spend {scope = scope} {at = at} {a = a}
  (replicate {F = F} {G = G} {k = k} {Q = Q} {n = n} b p unique include reserve family running) found
  | nothing | just P′ with spend (family k) fresh
... | m , bound , next = n + (m + p (suc k)) ,
  right-bound {w = weight at a} {m′ = m + p (suc k)} (≤-trans (left-bound {w = weight at a} {n′ = m} bound) (reserve k)) ,
  subst (Budget scope (n + (m + p (suc k)))) (just-injective found)
    (widen (λ x → x) ≤-refl
      (subst (λ total → Budget scope total (pool G (suc k) (parallel Q P′)))
        (+-assoc n m (p (suc k)))
        (replicate b p unique include reserve family
          (interleave (S.older-step {F = F} {k = k}) (S.current-older {F = F} {k = k})
            (S.older-disjoint {F = F} {k = k} unique) running next))))
spend (replicate b p unique include reserve family running) found | nothing | nothing with found
... | ()

-- A scope on which every event is free needs no reserved budget.
free : ∀ {scope P} → S.Separated scope P
  → (∀ {at} a → scope at → weight at a ≡ 0) → Budget scope 0 P
free S.stopped zero = stopped
free (S.input member next) zero = input member (λ a → zero a member) (λ a → free (next a) zero)
free {scope = scope} (S.output {A = A} {eq = eq} {e = e} {a = a} {next = P} member next) zero =
  subst (λ n → Budget scope (n + 0) (send eq e a P))
    (zero a member) (output member (free next zero))
free (S.widen inclusion proof) zero = widen inclusion ≤-refl (free proof (λ a member → zero a (inclusion member)))
free (S.interleave left right apart p q) zero = interleave left right apart
  (free p (λ a member → zero a (left member))) (free q (λ a member → zero a (right member)))
free (S.replicate unique include family running) zero = replicate (λ _ → 0) (λ _ → 0)
  unique include (λ _ → ≤-refl)
  (λ i → free (family i) (λ a member → zero a (include i member)))
  (free running (λ a member → zero a (S.older-included include member)))

-- Execution evidence retains actual event values and the total spent weight.
-- Raw silent steps are included so the bound does not assume them away.
data Run : Runtime → ℕ → Runtime → Set (lsuc ℓ ⊔ ℓe) where
  finished : ∀ {P} → Run P 0 P
  silent : ∀ {P Q T n} → R.Silent P Q → Run Q n T → Run P n T
  event : ∀ {P Q T at a n} → visible P at a ≡ just Q
    → Run Q n T → Run P (weight at a + n) T

-- Every finite actual run stays within its starting budget, retaining a remainder.
run-spend : ∀ {scope P Q n total} → Budget scope n P → Run P total Q
  → Σ[ m ∈ ℕ ] (total + m ≤ n) × Budget scope m Q
run-spend {n = n} proof finished = n , ≤-refl , proof
run-spend proof (silent step rest) = ⊥-elim (S.no-silent (separated proof) step)
run-spend {scope = scope} {n = n} proof (event {at = at} {a = a} {n = total} found rest)
  with spend proof found
... | m , bound , next with run-spend next rest
...   | remaining , spent , last = remaining ,
  subst (λ value → value ≤ n) (sym (+-assoc (weight at a) total remaining))
    (≤-trans (+-mono-≤ ≤-refl spent) bound) , last
