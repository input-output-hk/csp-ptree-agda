{-# OPTIONS --guardedness #-}

-- Lift strong parallel commutativity to failures-divergences equivalence.
open import Level using (Level)
open import Data.Unit.Polymorphic using (⊤)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Process_Trees

module CSP.Laws.FD.ParallelComm {ℓ ℓe} {E : Set ℓ → Set ℓe}
  (E-≟ : (x y : AnyTypes E) → Dec (x ≡ y)) where

open import CSP.Operators E-≟
open import CSP.Laws.Bisim.ParallelComm E-≟ public
open import Semantics.FailuresDivergences {E = E} {I = ExtI E} using (_≈FD_)
open import Semantics.StrongImpliesDR {E = E} {I = ExtI E} using (sbisim→drbisim)
open import Semantics.DRImpliesFD {E = E} {I = ExtI E} using (drbisim→≈FD)

private
  variable
    ℓr : Level

-------------------------------------------------------------------------------------
-- the FD laws (lifted)
-------------------------------------------------------------------------------------

Par⊤-comm-FD : (A : EventSet) (P Q : PTree E (ExtI E) (⊤ {ℓr}))
             → (P ∥⇘ A ⇙ Q) ≈FD (Q ∥⇘ A ⇙ P)
Par⊤-comm-FD A P Q = drbisim→≈FD (sbisim→drbisim (Par-comm A P Q))

⦀-comm-FD : (P Q : PTree E (ExtI E) (⊤ {ℓr})) → (P ⦀ Q) ≈FD (Q ⦀ P)
⦀-comm-FD P Q = Par⊤-comm-FD ∅ES P Q
