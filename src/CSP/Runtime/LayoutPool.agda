{-# OPTIONS --guardedness #-}

-- Promote one original lazy copy into a mutable layout without losing old paths.
open import Process_Trees using (AnyTypes)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_)
module CSP.Runtime.LayoutPool {ℓ ℓe ℓr σ} {Ev : Set ℓ → Set ℓe}
  (Ev-≟ : (x y : AnyTypes Ev) → Dec (x ≡ y)) where

open import Data.Nat using (ℕ; suc)
open import Relation.Binary.PropositionalEquality using (refl)
import CSP.Runtime.Layout as Layout
import CSP.Runtime.Separation as Separation
private
  module S = Separation {ℓr = ℓr} {σ = σ} Ev-≟
  module R = S.R
  module Layouts = Layout {ℓr = ℓr} {σ = σ} Ev-≟

module For {κ} (Key : Set κ) (owner : Key → S.Scope) where
  module L = Layouts.For Key owner

  module Pool {scope : S.Scope} {family : ℕ → S.Scope}
    {G : ℕ → R.Runtime} {k : ℕ}
    (unique : S.Unique family) (include : ∀ i → family i S.⊆ scope)
    (separated : ∀ i → S.Separated (family i) (G i))
    (part : L.Layout (S.Older family k)) where

    -- The old counter and original future function are retained literally.
    before : L.Layout scope
    before = L.running unique include separated part

    -- Only the counter-indexed copy joins the accumulator; future copies stay lazy.
    promote : L.Layout (family k) → L.Layout scope
    promote next = L.running unique include separated (L.parallel
      (S.older-step {F = family} {k = k}) (S.current-older {F = family} {k = k})
      (S.older-disjoint {F = family} {k = k} unique) part next)

    -- Every old labelled occurrence survives activation, without any key premise.
    previous : ∀ next {key state} → L.At key state before → L.At key state (promote next)
    previous next (L.at-running path) = L.at-running (L.at-left path)

    -- Every newly activated labelled occurrence is available in the SAME tree.
    current : ∀ next {key state} → L.At key state next → L.At key state (promote next)
    current next path = L.at-running (L.at-right path)

    -- Compilation is exactly the original fresh-step residual and increments once.
    exact : ∀ next → L.runtime (promote next)
      ≡ R.pool G (suc k) (R.parallel (L.runtime part) (L.runtime next))
    exact next = refl
