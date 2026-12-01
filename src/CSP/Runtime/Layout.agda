{-# OPTIONS --guardedness #-}

-- Mutable, labelled finite operands inside exact original lazy runtime families.
open import Level using (_⊔_) renaming (suc to lsuc)
open import Process_Trees using (AnyTypes)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_)
module CSP.Runtime.Layout {ℓ ℓe ℓr σ} {Ev : Set ℓ → Set ℓe}
  (Ev-≟ : (x y : AnyTypes Ev) → Dec (x ≡ y)) where

open import Data.Nat using (ℕ)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≢_; refl; cong)
import CSP.Runtime.Focus as Focus
import CSP.Runtime.Separation as Separation
private
  module F = Focus {ℓr = ℓr} {σ = σ} Ev-≟
  module S = Separation {ℓr = ℓr} {σ = σ} Ev-≟
  module R = S.R

module For {κ} (Key : Set κ) (owner : Key → S.Scope) where
  -- Frozen subtrees and future families stay literal; only labelled leaves change.
  data Layout : S.Scope → Set (κ ⊔ lsuc ℓ ⊔ ℓe ⊔ lsuc σ) where
    frozen : ∀ {scope P} → S.Separated scope P → Layout scope
    role : ∀ key {P} → S.Separated (owner key) P → Layout (owner key)
    widen : ∀ {scope sub} → sub S.⊆ scope → Layout sub → Layout scope
    parallel : ∀ {scope T U} → T S.⊆ scope → U S.⊆ scope → S.Disjoint T U
      → Layout T → Layout U → Layout scope
    running : ∀ {scope} {family : ℕ → S.Scope} {G : ℕ → R.Runtime} {k : ℕ}
      → S.Unique family → (∀ i → family i S.⊆ scope)
      → (∀ i → S.Separated (family i) (G i)) → Layout (S.Older family k) → Layout scope

  -- Compilation retains the exact association, counters and receive functions.
  runtime : ∀ {scope} → Layout scope → R.Runtime
  runtime (frozen {P = P} proof) = P
  runtime (role key {P = P} proof) = P
  runtime (widen include part) = runtime part
  runtime (parallel left right apart first second) = R.parallel (runtime first) (runtime second)
  runtime (running {G = G} {k = k} unique include family part) = R.pool G k (runtime part)

  -- Every mutable layout retains separation for all current and latent operands.
  scoped : ∀ {scope} (layout : Layout scope) → S.Separated scope (runtime layout)
  scoped (frozen proof) = proof
  scoped (role key proof) = proof
  scoped (widen include part) = S.widen include (scoped part)
  scoped (parallel left right apart first second) = S.interleave left right apart (scoped first) (scoped second)
  scoped (running unique include family part) = S.replicate unique include family (scoped part)

  -- A path records a labelled leaf's CURRENT runtime, including stopped leaves.
  data At (key : Key) (P : R.Runtime) : ∀ {scope} → Layout scope → Set (κ ⊔ lsuc ℓ ⊔ ℓe ⊔ lsuc σ) where
    at-role : ∀ {proof : S.Separated (owner key) P} → At key P (role key {P = P} proof)
    at-widen : ∀ {scope sub} {include : sub S.⊆ scope} {part : Layout sub}
      → At key P part → At key P (widen include part)
    at-left : ∀ {scope T U} {left : T S.⊆ scope} {right : U S.⊆ scope} {apart : S.Disjoint T U}
      {first : Layout T} {second : Layout U} → At key P first → At key P (parallel left right apart first second)
    at-right : ∀ {scope T U} {left : T S.⊆ scope} {right : U S.⊆ scope} {apart : S.Disjoint T U}
      {first : Layout T} {second : Layout U} → At key P second → At key P (parallel left right apart first second)
    at-running : ∀ {scope} {family : ℕ → S.Scope} {G : ℕ → R.Runtime} {k : ℕ}
      {unique : S.Unique family} {include : ∀ i → family i S.⊆ scope}
      {separated : ∀ i → S.Separated (family i) (G i)} {part : Layout (S.Older family k)}
      → At key P part → At key P (running unique include separated part)

  -- The recorded leaf supplies ownership even when no visible offer remains.
  role-scoped : ∀ {key P scope} {layout : Layout scope} → At key P layout → S.Separated (owner key) P
  role-scoped (at-role {proof = proof}) = proof
  role-scoped (at-widen path) = role-scoped path
  role-scoped (at-left path) = role-scoped path
  role-scoped (at-right path) = role-scoped path
  role-scoped (at-running path) = role-scoped path

  -- A mutable path is an exact focus, with every other actual operand retained.
  context : ∀ {key P scope} {layout : Layout scope} → At key P layout → F.Context (owner key) scope
  context at-role = F.here
  context (at-widen {include = include} path) = F.widen include (context path)
  context (at-left {left = left} {right} {apart} {second = second} path) =
    F.left left right apart (context path) (scoped second)
  context (at-right {left = left} {right} {apart} {first = first} path) =
    F.right left right apart (scoped first) (context path)
  context (at-running {unique = unique} {include} {separated} path) = F.running unique include separated (context path)

  -- Plugging the current state recovers the exact compiled whole layout.
  exact : ∀ {key P scope} {layout : Layout scope} (path : At key P layout)
    → F.plug (context path) P ≡ runtime layout
  exact at-role = refl
  exact (at-widen path) = exact path
  exact (at-left {second = second} path) = cong (λ X → R.parallel X (runtime second)) (exact path)
  exact (at-right {first = first} path) = cong (R.parallel (runtime first)) (exact path)
  exact (at-running {G = G} {k = k} path) = cong (R.pool G k) (exact path)

  -- Replace one selected state; frozen partners and all future functions stay fixed.
  replace : ∀ {key P scope} {layout : Layout scope} → At key P layout
    → ∀ {Q} → S.Separated (owner key) Q → Layout scope
  replace {key = key} at-role proof = role key proof
  replace (at-widen {include = include} path) proof = widen include (replace path proof)
  replace (at-left {left = left} {right} {apart} {second = second} path) proof = parallel left right apart (replace path proof) second
  replace (at-right {left = left} {right} {apart} {first = first} path) proof = parallel left right apart first (replace path proof)
  replace (at-running {unique = unique} {include} {separated} path) proof = running unique include separated (replace path proof)

  -- The advanced state remains a labelled leaf for the next scheduling decision.
  selected : ∀ {key P scope} {layout : Layout scope} (path : At key P layout)
    → ∀ {Q} (proof : S.Separated (owner key) Q) → At key Q (replace path proof)
  selected at-role proof = at-role
  selected (at-widen path) proof = at-widen (selected path proof)
  selected (at-left path) proof = at-left (selected path proof)
  selected (at-right path) proof = at-right (selected path proof)
  selected (at-running path) proof = at-running (selected path proof)

  -- Every differently labelled leaf retains its exact prior state after the update.
  other : ∀ {key P scope} {layout : Layout scope} (path : At key P layout)
    → ∀ {Q} (proof : S.Separated (owner key) Q) {peer peer-state}
    → key ≢ peer → At peer peer-state layout → At peer peer-state (replace path proof)
  other at-role proof different at-role = ⊥-elim (different refl)
  other (at-widen path) proof different (at-widen peer) = at-widen (other path proof different peer)
  other (at-left path) proof different (at-left peer) = at-left (other path proof different peer)
  other (at-left path) proof different (at-right peer) = at-right peer
  other (at-right path) proof different (at-left peer) = at-left peer
  other (at-right path) proof different (at-right peer) = at-right (other path proof different peer)
  other (at-running path) proof different (at-running peer) = at-running (other path proof different peer)

  -- The replacement is exactly the local successor plugged into the old focus.
  replace-exact : ∀ {key P scope} {layout : Layout scope} (path : At key P layout)
    → ∀ {Q} (proof : S.Separated (owner key) Q) → F.plug (context path) Q ≡ runtime (replace path proof)
  replace-exact at-role proof = refl
  replace-exact (at-widen path) proof = replace-exact path proof
  replace-exact (at-left {second = second} path) proof = cong (λ X → R.parallel X (runtime second)) (replace-exact path proof)
  replace-exact (at-right {first = first} path) proof = cong (R.parallel (runtime first)) (replace-exact path proof)
  replace-exact (at-running {G = G} {k = k} path) proof = cong (R.pool G k) (replace-exact path proof)
