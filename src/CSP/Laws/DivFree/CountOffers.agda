{-# OPTIONS --guardedness #-}

-- Finite-trace and coinductive alphabet confinement describe the same offers.
open import Level using (Level)
open import Process_Trees using (AnyTypes; PTree; ExtI)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (Dec)

module CSP.Laws.DivFree.CountOffers {ℓ ℓe : Level} {E : Set ℓ → Set ℓe}
  (E-≟ : (x y : AnyTypes E) → Dec (x ≡ y)) where

import Data.List
open import Data.Product using (_,_)
open import Class.DecEq using (DecEq)
open import CSP.Operators E-≟ using (_□_; Stop)
open import CSP.Laws.DivFree.Count E-≟ using (AllT; AllL; []; _∷_; AllT-□; AllT-Stop)
open import CSP.Laws.Bisim.DRCongruenceRep E-≟ using (Alpha; OffersOnly)
open import Semantics.LTS {E = E} {I = ExtI E} using (evLabel; ev; evl; τ; √)
open import Semantics.Failures {E = E} {I = ExtI E} using (⟹-refl; ⟹-τ; ⟹-ev)

-- A coinductive alphabet bound holds along every finite trace.
OffersOnly→AllT : ∀ {ℓr} {R : Set ℓr} {α : Alpha} {P : PTree E (ExtI E) R}
                → OffersOnly α P → AllT (λ { (evLabel X e a) → α (X , e) a }) P
OffersOnly→AllT oo ⟹-refl = []
OffersOnly→AllT oo (⟹-τ st tr) = OffersOnly→AllT (OffersOnly.step oo st) tr
OffersOnly→AllT oo (⟹-ev {e = √ _} st tr) = OffersOnly→AllT (OffersOnly.step oo st) tr
OffersOnly→AllT oo (⟹-ev {e = evl _} st tr) = OffersOnly.now oo st ∷ OffersOnly→AllT (OffersOnly.step oo st) tr

-- A finite-trace alphabet bound is preserved by every step, including termination.
AllT→OffersOnly : ∀ {ℓr} {R : Set ℓr} {α : Alpha} {P : PTree E (ExtI E) R}
                → AllT (λ { (evLabel X e a) → α (X , e) a }) P → OffersOnly α P
AllT→OffersOnly h .OffersOnly.now st with h (⟹-ev st ⟹-refl)
... | p ∷ _ = p
AllT→OffersOnly h .OffersOnly.step {l = τ} st = AllT→OffersOnly (λ tr → h (⟹-τ st tr))
AllT→OffersOnly h .OffersOnly.step {l = ev (√ _)} st = AllT→OffersOnly (λ tr → h (⟹-ev st tr))
AllT→OffersOnly h .OffersOnly.step {l = ev (evl _)} st = AllT→OffersOnly (λ tr → drop (h (⟹-ev st tr)))
  where
  -- Remove the already performed visible label from its alphabet evidence.
  drop : ∀ {P x xs} → AllL P (x Data.List.∷ xs) → AllL P xs
  drop (_ ∷ ps) = ps

-- External choice preserves a common alphabet, including after shared offers.
OffersOnly-□ : ∀ {ℓr} {R : Set ℓr} ⦃ _ : DecEq R ⦄ {α : Alpha} {P Q : PTree E (ExtI E) R}
              → OffersOnly α P → OffersOnly α Q → OffersOnly α (P □ Q)
OffersOnly-□ p q = AllT→OffersOnly (AllT-□ (OffersOnly→AllT p) (OffersOnly→AllT q))

-- A stopped process has no labels to exclude from an alphabet.
OffersOnly-Stop : ∀ {ℓr} {R : Set ℓr} {α : Alpha} → OffersOnly α (Stop {R = R})
OffersOnly-Stop = AllT→OffersOnly AllT-Stop
