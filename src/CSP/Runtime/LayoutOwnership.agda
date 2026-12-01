{-# OPTIONS --guardedness #-}

-- Labelled paths carry channel ownership, including stopped role occurrences.
open import Process_Trees using (AnyTypes)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_)
module CSP.Runtime.LayoutOwnership {ℓ ℓe ℓr σ} {Ev : Set ℓ → Set ℓe}
  (Ev-≟ : (x y : AnyTypes Ev) → Dec (x ≡ y)) where

open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
import CSP.Runtime.Separation as Separation
import CSP.Runtime.Layout as Layout
import CSP.Runtime.LayoutContext as Contexts
private
  module S = Separation {ℓr = ℓr} {σ = σ} Ev-≟
  module Base = Layout {ℓr = ℓr} {σ = σ} Ev-≟
  module Frames = Contexts {ℓr = ℓr} {σ = σ} Ev-≟

module For {κ} (Key : Set κ) (owner : Key → S.Scope) where
  module L = Base.For Key owner
  module C = Frames.For Key owner

  -- A labelled leaf owns a sub-scope of its containing layout even if stopped.
  path-inclusion : ∀ {key state scope} {layout : L.Layout scope}
    → L.At key state layout → owner key S.⊆ scope
  path-inclusion L.at-role member = member
  path-inclusion (L.at-widen {include = include} path) member = include (path-inclusion path member)
  path-inclusion (L.at-left {left = left} path) member = left (path-inclusion path member)
  path-inclusion (L.at-right {right = right} path) member = right (path-inclusion path member)
  path-inclusion (L.at-running {include = include} path) member with path-inclusion path member
  ... | i , less , present = include i present

  -- A context's hole likewise embeds into its full structural ownership scope.
  context-inclusion : ∀ {hole scope} → C.Context hole scope → hole S.⊆ scope
  context-inclusion C.here member = member
  context-inclusion (C.widen include context) member = include (context-inclusion context member)
  context-inclusion (C.left first second apart context partner) member = first (context-inclusion context member)
  context-inclusion (C.right first second apart partner context) member = second (context-inclusion context member)
  context-inclusion (C.running unique include family context) member with context-inclusion context member
  ... | i , less , present = include i present

  -- A role owning a channel IN the hole cannot be hidden in any disjoint partner.
  -- Thus a whole-layout occurrence can be inverted to that same labelled hole.
  inside : ∀ {hole scope key state at} (context : C.Context hole scope) {part}
    → owner key at → hole at → L.At key state (C.fill context part) → L.At key state part
  inside C.here owned member path = path
  inside (C.widen include context) owned member (L.at-widen path) = inside context owned member path
  inside (C.left first second apart context partner) owned member (L.at-left path) = inside context owned member path
  inside (C.left first second apart context partner) owned member (L.at-right path) =
    ⊥-elim (apart (context-inclusion context member) (path-inclusion path owned))
  inside (C.right first second apart partner context) owned member (L.at-left path) =
    ⊥-elim (apart (path-inclusion path owned) (context-inclusion context member))
  inside (C.right first second apart partner context) owned member (L.at-right path) = inside context owned member path
  inside (C.running unique include family context) owned member (L.at-running path) = inside context owned member path
