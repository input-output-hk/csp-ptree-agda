{-# OPTIONS --guardedness #-}

-- Invert path changes so absence of dormant source roles can be preserved.
open import Process_Trees using (AnyTypes)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_)
module CSP.Runtime.LayoutPaths {ℓ ℓe ℓr σ} {Ev : Set ℓ → Set ℓe}
  (Ev-≟ : (x y : AnyTypes Ev) → Dec (x ≡ y)) where

open import Data.Nat using (ℕ)
open import Data.Sum using (_⊎_; inj₁; inj₂; map)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≢_; refl)
import CSP.Runtime.Separation as Separation
import CSP.Runtime.Layout as Layout
import CSP.Runtime.LayoutContext as Contexts
import CSP.Runtime.LayoutPool as Pools
private
  module S = Separation {ℓr = ℓr} {σ = σ} Ev-≟
  module R = S.R
  module Base = Layout {ℓr = ℓr} {σ = σ} Ev-≟
  module Frames = Contexts {ℓr = ℓr} {σ = σ} Ev-≟
  module Rep = Pools {ℓr = ℓr} {σ = σ} Ev-≟

module For {κ} (Key : Set κ) (owner : Key → S.Scope) where
  module L = Base.For Key owner
  module C = Frames.For Key owner
  module P = Rep.For Key owner

  -- Replacing a DIFFERENT label cannot create a previously absent occurrence.
  before-other : ∀ {key state scope} {layout : L.Layout scope} (path : L.At key state layout)
    → ∀ {next} (proof : S.Separated (owner key) next) {peer residual}
    → key ≢ peer → L.At peer residual (L.replace path proof) → L.At peer residual layout
  before-other L.at-role proof different L.at-role = ⊥-elim (different refl)
  before-other (L.at-widen path) proof different (L.at-widen peer) = L.at-widen (before-other path proof different peer)
  before-other (L.at-left path) proof different (L.at-left peer) = L.at-left (before-other path proof different peer)
  before-other (L.at-left path) proof different (L.at-right peer) = L.at-right peer
  before-other (L.at-right path) proof different (L.at-left peer) = L.at-left peer
  before-other (L.at-right path) proof different (L.at-right peer) = L.at-right (before-other path proof different peer)
  before-other (L.at-running path) proof different (L.at-running peer) = L.at-running (before-other path proof different peer)

  -- A contextual update creates only paths created by its changed hole.
  lift-inverse : ∀ {hole scope new-scope} (context : C.Context hole scope)
    {before after : L.Layout hole} (newborn : L.Layout new-scope)
    → (∀ {key state} → L.At key state after → L.At key state before ⊎ L.At key state newborn)
    → ∀ {key state} → L.At key state (C.fill context after)
      → L.At key state (C.fill context before) ⊎ L.At key state newborn
  lift-inverse C.here newborn invert path = invert path
  lift-inverse (C.widen include context) newborn invert (L.at-widen path) = map L.at-widen (λ x → x) (lift-inverse context newborn invert path)
  lift-inverse (C.left first second apart context partner) newborn invert (L.at-left path) = map L.at-left (λ x → x) (lift-inverse context newborn invert path)
  lift-inverse (C.left first second apart context partner) newborn invert (L.at-right path) = inj₁ (L.at-right path)
  lift-inverse (C.right first second apart partner context) newborn invert (L.at-left path) = inj₁ (L.at-left path)
  lift-inverse (C.right first second apart partner context) newborn invert (L.at-right path) = map L.at-right (λ x → x) (lift-inverse context newborn invert path)
  lift-inverse (C.running unique include family context) newborn invert (L.at-running path) = map L.at-running (λ x → x) (lift-inverse context newborn invert path)

  module Pool {scope : S.Scope} {family : ℕ → S.Scope} {G : ℕ → R.Runtime} {k : ℕ}
    (unique : S.Unique family) (include : ∀ i → family i S.⊆ scope)
    (separated : ∀ i → S.Separated (family i) (G i)) (part : L.Layout (S.Older family k)) where
    module Tree = P.Pool unique include separated part

    -- Every promoted path is either an old occurrence or a new-copy occurrence.
    local-inverse : ∀ next {key state} → L.At key state (Tree.promote next)
      → L.At key state Tree.before ⊎ L.At key state next
    local-inverse next (L.at-running (L.at-left path)) = inj₁ (L.at-running path)
    local-inverse next (L.at-running (L.at-right path)) = inj₂ path

    -- The same classification holds in arbitrary labelled outer contexts.
    inverse : ∀ {whole-scope} (context : C.Context scope whole-scope) next {key state}
      → L.At key state (C.fill context (Tree.promote next))
      → L.At key state (C.fill context Tree.before) ⊎ L.At key state next
    inverse context next = lift-inverse context next (local-inverse next)
