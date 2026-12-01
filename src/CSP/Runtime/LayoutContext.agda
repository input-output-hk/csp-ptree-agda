{-# OPTIONS --guardedness #-}

-- Mutable layout contexts retain both exact runtimes and every labelled path.
open import Level using (_⊔_) renaming (suc to lsuc)
open import Process_Trees using (AnyTypes)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_)
module CSP.Runtime.LayoutContext {ℓ ℓe ℓr σ} {Ev : Set ℓ → Set ℓe}
  (Ev-≟ : (x y : AnyTypes Ev) → Dec (x ≡ y)) where

open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (refl; cong)
import CSP.Runtime.Layout as Layout
import CSP.Runtime.Focus as Focus
import CSP.Runtime.Separation as Separation
private
  module S = Separation {ℓr = ℓr} {σ = σ} Ev-≟
  module R = S.R
  module Layouts = Layout {ℓr = ℓr} {σ = σ} Ev-≟
  module F = Focus {ℓr = ℓr} {σ = σ} Ev-≟

module For {κ} (Key : Set κ) (owner : Key → S.Scope) where
  module L = Layouts.For Key owner

  -- Partners retain mutable labels; original future families remain literal.
  data Context (hole : S.Scope) : S.Scope → Set (κ ⊔ lsuc ℓ ⊔ ℓe ⊔ lsuc σ) where
    here : Context hole hole
    widen : ∀ {scope sub} → sub S.⊆ scope → Context hole sub → Context hole scope
    left : ∀ {scope T U} → T S.⊆ scope → U S.⊆ scope → S.Disjoint T U
      → Context hole T → L.Layout U → Context hole scope
    right : ∀ {scope T U} → T S.⊆ scope → U S.⊆ scope → S.Disjoint T U
      → L.Layout T → Context hole U → Context hole scope
    running : ∀ {scope} {family : ℕ → S.Scope} {G : ℕ → R.Runtime} {k : ℕ}
      → S.Unique family → (∀ i → family i S.⊆ scope)
      → (∀ i → S.Separated (family i) (G i)) → Context hole (S.Older family k) → Context hole scope

  -- Filling preserves exact layout association, partners and counters.
  fill : ∀ {hole scope} → Context hole scope → L.Layout hole → L.Layout scope
  fill here part = part
  fill (widen include context) part = L.widen include (fill context part)
  fill (left first second apart context partner) part = L.parallel first second apart (fill context part) partner
  fill (right first second apart partner context) part = L.parallel first second apart partner (fill context part)
  fill (running unique include family context) part = L.running unique include family (fill context part)

  -- Every local labelled occurrence remains locatable in the whole filled layout.
  embed : ∀ {hole scope key state} (context : Context hole scope) {part}
    → L.At key state part → L.At key state (fill context part)
  embed here path = path
  embed (widen include context) path = L.at-widen (embed context path)
  embed (left first second apart context partner) path = L.at-left (embed context path)
  embed (right first second apart partner context) path = L.at-right (embed context path)
  embed (running unique include family context) path = L.at-running (embed context path)

  -- A local all-path preservation proof lifts to ALL whole-layout occurrences,
  -- including every labelled partner outside the changed subtree.
  preserve : ∀ {hole scope} (context : Context hole scope) {before after : L.Layout hole}
    → (∀ {key state} → L.At key state before → L.At key state after)
    → ∀ {key state} → L.At key state (fill context before) → L.At key state (fill context after)
  preserve here local path = local path
  preserve (widen include context) local (L.at-widen path) = L.at-widen (preserve context local path)
  preserve (left first second apart context partner) local (L.at-left path) = L.at-left (preserve context local path)
  preserve (left first second apart context partner) local (L.at-right path) = L.at-right path
  preserve (right first second apart partner context) local (L.at-left path) = L.at-left path
  preserve (right first second apart partner context) local (L.at-right path) = L.at-right (preserve context local path)
  preserve (running unique include family context) local (L.at-running path) = L.at-running (preserve context local path)

  -- Erasure supplies the existing separated runtime focus for operational lifting.
  focus : ∀ {hole scope} → Context hole scope → F.Context hole scope
  focus here = F.here
  focus (widen include context) = F.widen include (focus context)
  focus (left first second apart context partner) = F.left first second apart (focus context) (L.scoped partner)
  focus (right first second apart partner context) = F.right first second apart (L.scoped partner) (focus context)
  focus (running unique include family context) = F.running unique include family (focus context)

  -- Runtime erasure commutes with filling, without any process-tree eta principle.
  exact : ∀ {hole scope} (context : Context hole scope) part
    → F.plug (focus context) (L.runtime part) ≡ L.runtime (fill context part)
  exact here part = refl
  exact (widen include context) part = exact context part
  exact (left first second apart context partner) part = cong (λ runtime → R.parallel runtime (L.runtime partner)) (exact context part)
  exact (right first second apart partner context) part = cong (R.parallel (L.runtime partner)) (exact context part)
  exact (running {G = G} {k = k} unique include family context) part = cong (R.pool G k) (exact context part)
