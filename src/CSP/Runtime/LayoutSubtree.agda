{-# OPTIONS --guardedness #-}

-- Locate an exact mutable subtree without discarding labelled partner layouts.
open import Level using (_⊔_) renaming (suc to lsuc)
open import Process_Trees using (AnyTypes)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_)
module CSP.Runtime.LayoutSubtree {ℓ ℓe ℓr σ} {Ev : Set ℓ → Set ℓe}
  (Ev-≟ : (x y : AnyTypes Ev) → Dec (x ≡ y)) where

open import Data.Nat using (ℕ)
open import Data.Maybe using (just)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
import CSP.Runtime.Layout as Layout
import CSP.Runtime.LayoutContext as Contexts
import CSP.Runtime.Separation as Separation
import CSP.Runtime.Focus as Focus
private
  module S = Separation {ℓr = ℓr} {σ = σ} Ev-≟
  module R = S.R
  module Base = Layout {ℓr = ℓr} {σ = σ} Ev-≟
  module Frames = Contexts {ℓr = ℓr} {σ = σ} Ev-≟
  module F = Focus {ℓr = ℓr} {σ = σ} Ev-≟

module For {κ} (Key : Set κ) (owner : Key → S.Scope) where
  module L = Base.For Key owner
  module C = Frames.For Key owner

  -- A subtree occurrence retains its exact proof fields, association and counters.
  data At {hole} (part : L.Layout hole) : ∀ {scope} → L.Layout scope
    → Set (κ ⊔ lsuc ℓ ⊔ ℓe ⊔ lsuc σ) where
    here : At part part
    widen : ∀ {scope sub} {include : sub S.⊆ scope} {whole : L.Layout sub}
      → At part whole → At part (L.widen include whole)
    left : ∀ {scope T U} {first : T S.⊆ scope} {second : U S.⊆ scope}
      {apart : S.Disjoint T U} {whole : L.Layout T} {partner : L.Layout U}
      → At part whole → At part (L.parallel first second apart whole partner)
    right : ∀ {scope T U} {first : T S.⊆ scope} {second : U S.⊆ scope}
      {apart : S.Disjoint T U} {partner : L.Layout T} {whole : L.Layout U}
      → At part whole → At part (L.parallel first second apart partner whole)
    running : ∀ {scope} {family : ℕ → S.Scope} {G : ℕ → R.Runtime} {k : ℕ}
      {unique : S.Unique family} {include : ∀ i → family i S.⊆ scope}
      {separated : ∀ i → S.Separated (family i) (G i)} {whole : L.Layout (S.Older family k)}
      → At part whole → At part (L.running unique include separated whole)

  -- Nested occurrences compose while retaining every actual surrounding operand.
  inside : ∀ {hole middle scope} {part : L.Layout hole} {sub : L.Layout middle} {whole : L.Layout scope}
    → At sub whole → At part sub → At part whole
  inside here inner = inner
  inside (widen outer) inner = widen (inside outer inner)
  inside (left outer) inner = left (inside outer inner)
  inside (right outer) inner = right (inside outer inner)
  inside (running outer) inner = running (inside outer inner)

  -- Erasure computes the actual mutable context surrounding the selected subtree.
  context : ∀ {hole scope} {part : L.Layout hole} {whole : L.Layout scope}
    → At part whole → C.Context hole scope
  context here = C.here
  context (widen {include = include} path) = C.widen include (context path)
  context (left {first = first} {second} {apart} {partner = partner} path) = C.left first second apart (context path) partner
  context (right {first = first} {second} {apart} {partner = partner} path) = C.right first second apart partner (context path)
  context (running {unique = unique} {include} {separated} path) = C.running unique include separated (context path)

  -- Filling that context with the SAME subtree recovers the original layout.
  exact : ∀ {hole scope} {part : L.Layout hole} {whole : L.Layout scope}
    (path : At part whole) → C.fill (context path) part ≡ whole
  exact here = refl
  exact (widen {include = include} path) = cong (L.widen include) (exact path)
  exact (left {first = first} {second} {apart} {partner = partner} path) =
    cong (λ tree → L.parallel first second apart tree partner) (exact path)
  exact (right {first = first} {second} {apart} {partner = partner} path) =
    cong (L.parallel first second apart partner) (exact path)
  exact (running {unique = unique} {include} {separated} path) = cong (L.running unique include separated) (exact path)

  -- An exact local visible change lifts to the actual whole layout and replacement.
  visible : ∀ {hole scope at a} {part next : L.Layout hole} {whole : L.Layout scope}
    (path : At part whole) → R.visible (L.runtime part) at a ≡ just (L.runtime next)
    → R.visible (L.runtime whole) at a ≡ just (L.runtime (C.fill (context path) next))
  visible {at = at} {a = a} {part = part} {next = next} path found = trans
    (cong (λ runtime → R.visible runtime at a)
      (sym (trans (C.exact (context path) part) (cong L.runtime (exact path)))))
    (trans (F.visible-lift (C.focus (context path)) (L.scoped part) found)
      (cong just (C.exact (context path) next)))
