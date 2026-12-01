{-# OPTIONS --guardedness #-}

-- Label identity and demand preservation for mutable separated runtime layouts.
open import Process_Trees using (AnyTypes)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_)
module CSP.Runtime.LayoutLabels {ℓ ℓe ℓr σ} {Ev : Set ℓ → Set ℓe}
  (Ev-≟ : (x y : AnyTypes Ev) → Dec (x ≡ y)) where

open import Data.Product using (Σ-syntax; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl)
import CSP.Runtime.Separation as Separation
import CSP.Runtime.Layout as Layout
import CSP.Runtime.LayoutOwnership as Ownership
private
  module S = Separation {ℓr = ℓr} {σ = σ} Ev-≟
  module R = S.R
  module Base = Layout {ℓr = ℓr} {σ = σ} Ev-≟

module For {κ} (Key : Set κ) (owner : Key → S.Scope) where
  module L = Base.For Key owner
  private
    module Owned = Ownership.For {ℓr = ℓr} {σ = σ} Ev-≟ Key owner using (path-inclusion)

  -- An inhabited owner scope makes a label identify one current runtime.
  -- This includes stopped leaves and uses only first-order runtime equality.
  same-state : ∀ {key P Q scope at} {layout : L.Layout scope}
    → owner key at → L.At key P layout → L.At key Q layout → P ≡ Q
  same-state member L.at-role L.at-role = refl
  same-state member (L.at-widen first) (L.at-widen second) = same-state member first second
  same-state member (L.at-left first) (L.at-left second) = same-state member first second
  same-state member (L.at-left {apart = apart} first) (L.at-right second) =
    ⊥-elim (apart (Owned.path-inclusion first member) (Owned.path-inclusion second member))
  same-state member (L.at-right {apart = apart} first) (L.at-left second) =
    ⊥-elim (apart (Owned.path-inclusion second member) (Owned.path-inclusion first member))
  same-state member (L.at-right first) (L.at-right second) = same-state member first second
  same-state member (L.at-running first) (L.at-running second) = same-state member first second

  -- Updating a leaf never creates a new label, even for the selected endpoint.
  before-label : ∀ {key state scope} {layout : L.Layout scope} (path : L.At key state layout)
    → ∀ {next} (proof : S.Separated (owner key) next) {peer residual}
    → L.At peer residual (L.replace path proof) → Σ[ previous ∈ R.Runtime ] L.At peer previous layout
  before-label L.at-role proof L.at-role = _ , L.at-role
  before-label (L.at-widen path) proof (L.at-widen peer) with before-label path proof peer
  ... | previous , old = previous , L.at-widen old
  before-label (L.at-left path) proof (L.at-left peer) with before-label path proof peer
  ... | previous , old = previous , L.at-left old
  before-label (L.at-left path) proof (L.at-right peer) = _ , L.at-right peer
  before-label (L.at-right path) proof (L.at-left peer) = _ , L.at-left peer
  before-label (L.at-right path) proof (L.at-right peer) with before-label path proof peer
  ... | previous , old = previous , L.at-right old
  before-label (L.at-running path) proof (L.at-running peer) with before-label path proof peer
  ... | previous , old = previous , L.at-running old

  -- Every property of the original labels therefore survives any scoped update.
  labels-preserved : ∀ {ρ} (Wanted : Key → Set ρ) {key state scope} {layout : L.Layout scope}
    (path : L.At key state layout) → ∀ {next} (proof : S.Separated (owner key) next)
    → (∀ {peer previous} → L.At peer previous layout → Wanted peer)
    → ∀ {peer residual} → L.At peer residual (L.replace path proof) → Wanted peer
  labels-preserved Wanted path proof prior current with before-label path proof current
  ... | previous , old = prior old
