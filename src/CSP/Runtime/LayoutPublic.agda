{-# OPTIONS --guardedness #-}

-- Locate observed offers in labelled leaves while hidden lazy families stay exact.
open import Level using (_⊔_) renaming (suc to lsuc)
open import Process_Trees using (AnyTypes)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_)
module CSP.Runtime.LayoutPublic {ℓ ℓe ℓr σ} {Ev : Set ℓ → Set ℓe}
  (Ev-≟ : (x y : AnyTypes Ev) → Dec (x ≡ y)) where

open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Empty using (⊥; ⊥-elim)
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

module For {κ ρ} (Key : Set κ) (owner : Key → S.Scope)
  (Public : AnyTypes Ev → Set ρ) where
  module L = Base.For Key owner
  module C = Frames.For Key owner
  private
    module P = Rep.For Key owner

  -- Frozen subtrees and not-yet-started copies cannot offer a public channel.
  NoPublic : R.Runtime → Set (lsuc ℓ ⊔ ℓe ⊔ ρ)
  NoPublic P = ∀ {at a Q} → Public at → R.visible P at a ≡ just Q → ⊥

  -- Coverage retains literal families and labels every possible public producer.
  data Covered : ∀ {scope} → L.Layout scope → Set (κ ⊔ lsuc ℓ ⊔ ℓe ⊔ lsuc σ ⊔ ρ) where
    frozen : ∀ {scope P} {proof : S.Separated scope P}
      → NoPublic P → Covered (L.frozen proof)
    role : ∀ {key P} {proof : S.Separated (owner key) P}
      → Covered (L.role key proof)
    widen : ∀ {scope sub} {include : sub S.⊆ scope} {part : L.Layout sub}
      → Covered part → Covered (L.widen include part)
    parallel : ∀ {scope T U} {left : T S.⊆ scope} {right : U S.⊆ scope}
      {apart : S.Disjoint T U} {first : L.Layout T} {second : L.Layout U}
      → Covered first → Covered second → Covered (L.parallel left right apart first second)
    running : ∀ {scope} {family : ℕ → S.Scope} {G : ℕ → R.Runtime} {k : ℕ} {unique : S.Unique family}
      {include : ∀ i → family i S.⊆ scope} {separated : ∀ i → S.Separated (family i) (G i)}
      {part : L.Layout (S.Older family k)}
      → (∀ i → NoPublic (G i)) → Covered part → Covered (L.running unique include separated part)

  -- Every actual observed offer has a labelled current leaf and its local enabling.
  locate : ∀ {scope at a Q} {layout : L.Layout scope}
    → Covered layout → Public at → R.visible (L.runtime layout) at a ≡ just Q
    → Σ[ key ∈ Key ] Σ[ P ∈ R.Runtime ] Σ[ next ∈ R.Runtime ]
        L.At key P layout × (R.visible P at a ≡ just next)
  locate (frozen hidden) observed found = ⊥-elim (hidden observed found)
  locate (role {key = key} {P = P}) observed found = key , P , _ , L.at-role , found
  locate (widen covered) observed found with locate covered observed found
  ... | key , P , next , path , local = key , P , next , L.at-widen path , local
  locate {at = at} {a = a} (parallel {first = first} {second = second} left right) observed found
    with R.visible (L.runtime first) at a in first-step | R.visible (L.runtime second) at a in second-step
  ... | just P′ | other with locate left observed first-step
  ...   | key , P , next , path , local = key , P , next , L.at-left path , local
  locate (parallel left right) observed found | nothing | just Q′ with locate right observed second-step
  ... | key , P , next , path , local = key , P , next , L.at-right path , local
  locate (parallel left right) observed () | nothing | nothing
  locate {at = at} {a = a} (running {G = G} {k = k} {part = part} hidden covered) observed found
    with R.visible (L.runtime part) at a in old | R.visible (G k) at a in fresh
  ... | just P′ | other with locate covered observed old
  ...   | key , P , next , path , local = key , P , next , L.at-running path , local
  locate (running {k = k} hidden covered) observed found | nothing | just Q′ = ⊥-elim (hidden k observed fresh)
  locate (running hidden covered) observed () | nothing | nothing

  -- Any scoped update of a labelled leaf preserves public-producer coverage.
  replace : ∀ {scope key P} {layout : L.Layout scope} → Covered layout
    → (path : L.At key P layout) → ∀ {Q} (proof : S.Separated (owner key) Q)
    → Covered (L.replace path proof)
  replace role L.at-role proof = role
  replace (widen covered) (L.at-widen path) proof = widen (replace covered path proof)
  replace (parallel left right) (L.at-left path) proof = parallel (replace left path proof) right
  replace (parallel left right) (L.at-right path) proof = parallel left (replace right path proof)
  replace (running hidden covered) (L.at-running path) proof = running hidden (replace covered path proof)

  -- A local coverage-preserving change lifts through every actual mutable context.
  change : ∀ {hole scope} (context : C.Context hole scope) {before after : L.Layout hole}
    → (Covered before → Covered after) → Covered (C.fill context before) → Covered (C.fill context after)
  change C.here local covered = local covered
  change (C.widen include context) local (widen covered) = widen (change context local covered)
  change (C.left first second apart context partner) local (parallel left right) = parallel (change context local left) right
  change (C.right first second apart partner context) local (parallel left right) = parallel left (change context local right)
  change (C.running unique include family context) local (running hidden covered) = running hidden (change context local covered)

  module Pool {scope : S.Scope} {family : ℕ → S.Scope} {G : ℕ → R.Runtime} {k : ℕ}
    (unique : S.Unique family) (include : ∀ i → family i S.⊆ scope)
    (separated : ∀ i → S.Separated (family i) (G i)) (part : L.Layout (S.Older family k)) where
    module Tree = P.Pool unique include separated part

    -- Activation preserves coverage when its actual newly opened body is covered.
    promote : ∀ next → Covered next → Covered Tree.before → Covered (Tree.promote next)
    promote next newborn (running hidden covered) = running hidden (parallel covered newborn)

    -- Promotion retains the same property through the whole actual pool context.
    promote-at : ∀ {whole-scope} (context : C.Context scope whole-scope) next
      → Covered next → Covered (C.fill context Tree.before) → Covered (C.fill context (Tree.promote next))
    promote-at context next newborn = change context (promote next newborn)
