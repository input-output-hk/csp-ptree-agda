{-# OPTIONS --safe #-}

-- Frontier (subset-construction) decision procedure for weak traces of a
-- replay interface. Where `Replay.Decide` searches individual τ paths, this
-- decider keeps the set of states reachable by the processed prefix, so a
-- state reached by several interleavings is expanded once per row. Visited
-- states are kept in a fixed-depth binary trie of buckets chosen by a
-- caller-supplied hash; only a positive membership answer must be correct,
-- so the hash needs no correctness property (a constant hash gives one
-- list). The computation keeps no proofs; soundness and completeness are
-- separate lemmas.
module Semantics.Replay.Frontier where

open import Level using (Level; _⊔_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe as Maybe
open import Data.Nat using (ℕ; zero; suc; _%_; _/_)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)
open import Relation.Nullary using (Dec; yes; no)

open import Semantics.Replay
import Semantics.Replay.Decide as Decide

-- The frontier decider over one replay interface with decidable states.
module Decider {ℓs ℓe ℓr : Level} {S : Set ℓs} {E : Set ℓe}
               (R : Replay ℓr S E) (_≟S_ : DecidableEquality S) (hash : S → ℕ) where
  open Replay R
  open Traces R
  open Decide.Decider R using (τAcc; acc)
  open import Data.List.Membership.DecPropositional _≟S_ using (_∈?_)

  ----------------------------------------------------------------------
  -- Visited sets: a binary trie of buckets addressed by hash bits

  -- Buckets at the leaves; inner nodes split on one hash bit.
  data Trie : Set ℓs where
    leaf : List S → Trie
    node : Trie → Trie → Trie

  -- Every stored state, left subtree first.
  elems : Trie → List S
  elems (leaf xs) = xs
  elems (node l r) = elems l ++ elems r

  -- Twelve hash bits address 4096 buckets.
  depth : ℕ
  depth = 12

  -- The empty trie; nodes are created only along inserted paths.
  emptyT : Trie
  emptyT = leaf []

  -- Add s to the bucket addressed by the low bits of b.
  put : ℕ → ℕ → S → Trie → Trie
  put zero b s (leaf xs) = leaf (s ∷ xs)
  put zero b s (node l r) = node (put zero b s l) r
  put (suc d) b s (leaf []) with b % 2
  ... | zero = node (put d (b / 2) s (leaf [])) (leaf [])
  ... | suc _ = node (leaf []) (put d (b / 2) s (leaf []))
  put (suc d) b s (leaf (x ∷ xs)) = leaf (s ∷ x ∷ xs)
  put (suc d) b s (node l r) with b % 2
  ... | zero = node (put d (b / 2) s l) r
  ... | suc _ = node l (put d (b / 2) s r)

  -- A decision as an optional proof.
  present : ∀ {p} {P : Set p} → Dec P → Maybe P
  present (yes p) = just p
  present (no _) = nothing

  -- Search the bucket addressed by b; a hit proves membership.
  find : ℕ → ℕ → (s : S) (t : Trie) → Maybe (s ∈ elems t)
  find zero b s (leaf xs) = present (s ∈? xs)
  find zero b s (node l r) = present (s ∈? elems (node l r))
  find (suc d) b s (leaf xs) = present (s ∈? xs)
  find (suc d) b s (node l r) with b % 2
  ... | zero = Maybe.map ∈-++⁺ˡ (find d (b / 2) s l)
  ... | suc _ = Maybe.map (∈-++⁺ʳ (elems l)) (find d (b / 2) s r)

  -- The empty trie stores nothing.
  emptyT-empty : ∀ {x} → x ∈ elems emptyT → ⊥
  emptyT-empty ()

  -- Growing the left subtree keeps every stored state.
  left-mono : ∀ {l l′ r} → (∀ {x} → x ∈ elems l → x ∈ elems l′) →
              ∀ {x} → x ∈ elems (node l r) → x ∈ elems (node l′ r)
  left-mono {l} {l′} g m with ∈-++⁻ (elems l) m
  ... | inj₁ k = ∈-++⁺ˡ (g k)
  ... | inj₂ k = ∈-++⁺ʳ (elems l′) k

  -- Growing the right subtree keeps every stored state.
  right-mono : ∀ {l r r′} → (∀ {x} → x ∈ elems r → x ∈ elems r′) →
               ∀ {x} → x ∈ elems (node l r) → x ∈ elems (node l r′)
  right-mono {l} g m with ∈-++⁻ (elems l) m
  ... | inj₁ k = ∈-++⁺ˡ k
  ... | inj₂ k = ∈-++⁺ʳ (elems l) (g k)

  -- A left subtree that gained only s gives a trie that gained only s.
  left-inv : ∀ {s l l′ r} → (∀ {x} → x ∈ elems l′ → x ≡ s ⊎ x ∈ elems l) →
             ∀ {x} → x ∈ elems (node l′ r) → x ≡ s ⊎ x ∈ elems (node l r)
  left-inv {l = l} {l′} g m with ∈-++⁻ (elems l′) m
  ... | inj₂ k = inj₂ (∈-++⁺ʳ (elems l) k)
  ... | inj₁ k with g k
  ...   | inj₁ eq = inj₁ eq
  ...   | inj₂ k′ = inj₂ (∈-++⁺ˡ k′)

  -- A right subtree that gained only s gives a trie that gained only s.
  right-inv : ∀ {s l r r′} → (∀ {x} → x ∈ elems r′ → x ≡ s ⊎ x ∈ elems r) →
              ∀ {x} → x ∈ elems (node l r′) → x ≡ s ⊎ x ∈ elems (node l r)
  right-inv {l = l} g m with ∈-++⁻ (elems l) m
  ... | inj₁ k = inj₂ (∈-++⁺ˡ k)
  ... | inj₂ k with g k
  ...   | inj₁ eq = inj₁ eq
  ...   | inj₂ k′ = inj₂ (∈-++⁺ʳ (elems l) k′)

  -- The added state is stored.
  put-has : ∀ d b s t → s ∈ elems (put d b s t)
  put-has zero b s (leaf xs) = here refl
  put-has zero b s (node l r) = ∈-++⁺ˡ (put-has zero b s l)
  put-has (suc d) b s (leaf []) with b % 2
  ... | zero = ∈-++⁺ˡ (put-has d (b / 2) s (leaf []))
  ... | suc _ = put-has d (b / 2) s (leaf [])
  put-has (suc d) b s (leaf (x ∷ xs)) = here refl
  put-has (suc d) b s (node l r) with b % 2
  ... | zero = ∈-++⁺ˡ (put-has d (b / 2) s l)
  ... | suc _ = ∈-++⁺ʳ (elems l) (put-has d (b / 2) s r)

  -- Adding a state keeps every stored state.
  put-mono : ∀ d b s t {x} → x ∈ elems t → x ∈ elems (put d b s t)
  put-mono zero b s (leaf xs) m = there m
  put-mono zero b s (node l r) m = left-mono {l} {put zero b s l} {r} (put-mono zero b s l) m
  put-mono (suc d) b s (leaf []) ()
  put-mono (suc d) b s (leaf (x ∷ xs)) m = there m
  put-mono (suc d) b s (node l r) m with b % 2
  ... | zero = left-mono {l} {put d (b / 2) s l} {r} (put-mono d (b / 2) s l) m
  ... | suc _ = right-mono {l} {r} {put d (b / 2) s r} (put-mono d (b / 2) s r) m

  -- Adding a state stores nothing else.
  put-inv : ∀ d b s t {x} → x ∈ elems (put d b s t) → x ≡ s ⊎ x ∈ elems t
  put-inv zero b s (leaf xs) (here eq) = inj₁ eq
  put-inv zero b s (leaf xs) (there m) = inj₂ m
  put-inv zero b s (node l r) m = left-inv {s} {l} {put zero b s l} {r} (put-inv zero b s l) m
  put-inv (suc d) b s (leaf []) m with b % 2
  ... | zero = left-inv {s} {leaf []} {put d (b / 2) s (leaf [])} {leaf []} (put-inv d (b / 2) s (leaf [])) m
  ... | suc _ = right-inv {s} {leaf []} {leaf []} {put d (b / 2) s (leaf [])} (put-inv d (b / 2) s (leaf [])) m
  put-inv (suc d) b s (leaf (x ∷ xs)) (here eq) = inj₁ eq
  put-inv (suc d) b s (leaf (x ∷ xs)) (there m) = inj₂ m
  put-inv (suc d) b s (node l r) m with b % 2
  ... | zero = left-inv {s} {l} {put d (b / 2) s l} {r} (put-inv d (b / 2) s l) m
  ... | suc _ = right-inv {s} {l} {r} {put d (b / 2) s r} (put-inv d (b / 2) s r) m

  -- Insertion and lookup use the state's own hash.
  insert : S → Trie → Trie
  insert s = put depth (hash s) s

  -- Membership in the state's bucket.
  lookup : (s : S) (t : Trie) → Maybe (s ∈ elems t)
  lookup s = find depth (hash s) s

  ----------------------------------------------------------------------
  -- Computation

  -- Accessibility of every τ-successor of s.
  Succ : S → Set _
  Succ s = ∀ {t} → s -τ→ t → τAcc t
  -- A sublist of the listed τ-successors of s.
  Sub : S → List S → Set _
  Sub s ts = ∀ {t} → t ∈ ts → t ∈ taus s

  -- Add every state τ-reachable from s that is not yet stored. A state is
  -- added after its successors, so a τ-closed set stays τ-closed.
  explore : (s : S) → τAcc s → Trie → Trie
  -- Explore each listed τ-successor of s in turn, threading the visited set.
  visit : (s : S) → Succ s → (ts : List S) → Sub s ts → Trie → Trie

  explore s a V with lookup s V
  ... | just _  = V
  explore s (acc f) V | nothing = insert s (visit s f (taus s) (λ m → m) V)

  visit s f [] sub V = V
  visit s f (t ∷ ts) sub V =
    visit s f ts (λ m → sub (there m)) (explore t (f (taus-sound (sub (here refl)))) V)

  -- The τ-closure of a list of roots, added to V.
  closure : (∀ s → τAcc s) → List S → Trie → Trie
  closure cert [] V = V
  closure cert (r ∷ rs) V = closure cert rs (explore r (cert r) V)

  -- Every listed e-successor of the states of F.
  afterAll : List S → E → List S
  afterAll [] e = []
  afterAll (u ∷ F) e = after u e ++ afterAll F e

  -- One row: visible successors, then their τ-closure.
  step : (∀ s → τAcc s) → Trie → E → Trie
  step cert F e = closure cert (afterAll (elems F) e) emptyT

  -- Process the remaining rows from a frontier.
  frontierFrom : (∀ s → τAcc s) → Trie → List E → Trie
  frontierFrom cert F [] = F
  frontierFrom cert F (e ∷ es) = frontierFrom cert (step cert F e) es

  -- The frontier after a trace from s₀.
  frontier : (∀ s → τAcc s) → S → List E → Trie
  frontier cert s₀ es = frontierFrom cert (closure cert (s₀ ∷ []) emptyT) es

  ----------------------------------------------------------------------
  -- Closure facts

  -- The stored states are closed under τ.
  Closed : Trie → Set _
  Closed V = ∀ {u w} → u ∈ elems V → u -τ→ w → w ∈ elems V

  -- An empty trie is τ-closed.
  closed-empty : Closed emptyT
  closed-empty m _ = ⊥-elim (emptyT-empty m)

  -- Exploration never removes a state.
  explore-mono : ∀ s a V {x} → x ∈ elems V → x ∈ elems (explore s a V)
  -- Visiting never removes a state.
  visit-mono : ∀ s (f : Succ s) ts (sub : Sub s ts) V {x} → x ∈ elems V → x ∈ elems (visit s f ts sub V)

  explore-mono s a V m with lookup s V
  ... | just _  = m
  explore-mono s (acc f) V m | nothing = put-mono depth (hash s) s (visit s f (taus s) (λ k → k) V) (visit-mono s f (taus s) (λ k → k) V m)

  visit-mono s f [] sub V m = m
  visit-mono s f (t ∷ ts) sub V m =
    visit-mono s f ts _ _ (explore-mono t (f (taus-sound (sub (here refl)))) V m)

  -- The explored state is present afterwards.
  explore-has : ∀ s a V → s ∈ elems (explore s a V)
  explore-has s a V with lookup s V
  ... | just m  = m
  explore-has s (acc f) V | nothing = put-has depth (hash s) s (visit s f (taus s) (λ k → k) V)

  -- Every visited state is present afterwards.
  visit-has : ∀ s (f : Succ s) ts (sub : Sub s ts) V {t} → t ∈ ts → t ∈ elems (visit s f ts sub V)
  visit-has s f [] sub V ()
  visit-has s f (t ∷ ts) sub V (here refl) =
    visit-mono s f ts _ _ (explore-has t (f (taus-sound (sub (here refl)))) V)
  visit-has s f (t ∷ ts) sub V (there m) = visit-has s f ts _ _ m

  -- Exploration preserves τ-closedness.
  explore-closed : ∀ s a V → Closed V → Closed (explore s a V)
  -- Visiting preserves τ-closedness.
  visit-closed : ∀ s (f : Succ s) ts (sub : Sub s ts) V → Closed V → Closed (visit s f ts sub V)

  explore-closed s a V c with lookup s V
  ... | just _  = c
  explore-closed s (acc f) V c | nothing = closed′
    where
    W = visit s f (taus s) (λ k → k) V
    closed′ : Closed (insert s W)
    closed′ m st with put-inv depth (hash s) s W m
    ... | inj₁ refl = put-mono depth (hash s) s W
                        (visit-has s f (taus s) (λ k → k) V (taus-complete st))
    ... | inj₂ k = put-mono depth (hash s) s W (visit-closed s f (taus s) (λ k → k) V c k st)

  visit-closed s f [] sub V c = c
  visit-closed s f (t ∷ ts) sub V c =
    visit-closed s f ts _ _ (explore-closed t (f (taus-sound (sub (here refl)))) V c)

  -- Closure never removes a state.
  closure-mono : ∀ cert rs V {x} → x ∈ elems V → x ∈ elems (closure cert rs V)
  closure-mono cert [] V m = m
  closure-mono cert (r ∷ rs) V m = closure-mono cert rs _ (explore-mono r (cert r) V m)

  -- Every root is present after closure.
  closure-has : ∀ cert rs V {r} → r ∈ rs → r ∈ elems (closure cert rs V)
  closure-has cert [] V ()
  closure-has cert (r ∷ rs) V (here refl) = closure-mono cert rs _ (explore-has r (cert r) V)
  closure-has cert (r ∷ rs) V (there m) = closure-has cert rs _ m

  -- Closure preserves τ-closedness.
  closure-closed : ∀ cert rs V → Closed V → Closed (closure cert rs V)
  closure-closed cert [] V c = c
  closure-closed cert (r ∷ rs) V c = closure-closed cert rs _ (explore-closed r (cert r) V c)

  ----------------------------------------------------------------------
  -- Soundness: every stored state is reachable

  -- Membership-style universal property of a trie.
  Every : ∀ {p} → (S → Set p) → Trie → Set (ℓs ⊔ p)
  Every P V = ∀ {u} → u ∈ elems V → P u

  module _ (P : S → Set (ℓs ⊔ ℓe ⊔ ℓr))
           (P-τ : ∀ {u w} → P u → u -τ→ w → P w) where

    -- Exploration from a state satisfying P adds only states satisfying P.
    explore-every : ∀ s a V → P s → Every P V → Every P (explore s a V)
    -- Visiting successors of a state satisfying P adds only states satisfying P.
    visit-every : ∀ s (f : Succ s) ts (sub : Sub s ts) V → P s → Every P V → Every P (visit s f ts sub V)

    explore-every s a V ps ev with lookup s V
    ... | just _  = ev
    explore-every s (acc f) V ps ev | nothing = every′
      where
      W = visit s f (taus s) (λ k → k) V
      every′ : Every P (insert s W)
      every′ m with put-inv depth (hash s) s W m
      ... | inj₁ refl = ps
      ... | inj₂ k = visit-every s f (taus s) (λ k → k) V ps ev k

    visit-every s f [] sub V ps ev = ev
    visit-every s f (t ∷ ts) sub V ps ev =
      visit-every s f ts _ _ ps
        (explore-every t (f (taus-sound (sub (here refl)))) V
          (P-τ ps (taus-sound (sub (here refl)))) ev)

    -- Closure from roots satisfying P adds only states satisfying P.
    closure-every : ∀ cert rs V → (∀ {r} → r ∈ rs → P r) → Every P V → Every P (closure cert rs V)
    closure-every cert [] V pr ev = ev
    closure-every cert (r ∷ rs) V pr ev =
      closure-every cert rs _ (λ m → pr (there m)) (explore-every r (cert r) V (pr (here refl)) ev)

  -- A trailing τ step extends a run without changing its trace.
  τ-snoc : ∀ {x u w es} → x ⇒⟨ es ⟩ u → u -τ→ w → x ⇒⟨ es ⟩ w
  τ-snoc done st = tau st done
  τ-snoc (tau st′ p) st = tau st′ (τ-snoc p st)
  τ-snoc (vis st′ p) st = vis st′ (τ-snoc p st)

  -- Membership in afterAll names the listed source state and its step.
  afterAll-sound : ∀ F e {v} → v ∈ afterAll F e → Σ[ u ∈ S ] (u ∈ F × u -[ e ]→ v)
  afterAll-sound [] e ()
  afterAll-sound (u ∷ F) e m with ∈-++⁻ (after u e) m
  ... | inj₁ here′ = u , here refl , after-sound here′
  ... | inj₂ rest with afterAll-sound F e rest
  ...   | u′ , m′ , st = u′ , there m′ , st

  -- Every listed successor is in afterAll.
  afterAll-has : ∀ F e {u v} → u ∈ F → v ∈ after u e → v ∈ afterAll F e
  afterAll-has [] e () m
  afterAll-has (u ∷ F) e (here refl) m = ∈-++⁺ˡ m
  afterAll-has (u ∷ F) e (there k) m = ∈-++⁺ʳ (after u e) (afterAll-has F e k m)

  -- Every state after one row is reached by that row from the previous frontier.
  step-sound : ∀ cert F e {v} → v ∈ elems (step cert F e) →
               Σ[ u ∈ S ] (u ∈ elems F × u ⇒⟨ e ∷ [] ⟩ v)
  step-sound cert F e =
    closure-every (λ v → Σ[ u ∈ S ] (u ∈ elems F × u ⇒⟨ e ∷ [] ⟩ v))
      (λ { (u , m , p) st → u , m , τ-snoc p st })
      cert (afterAll (elems F) e) emptyT
      (λ m → let u , k , st = afterAll-sound (elems F) e m in u , k , vis st done)
      (λ m → ⊥-elim (emptyT-empty m))

  -- Every state after the remaining rows is reached from the frontier by them.
  frontierFrom-sound : ∀ cert F es {v} → v ∈ elems (frontierFrom cert F es) →
                       Σ[ u ∈ S ] (u ∈ elems F × u ⇒⟨ es ⟩ v)
  frontierFrom-sound cert F [] {v} m = v , m , done
  frontierFrom-sound cert F (e ∷ es) m with frontierFrom-sound cert (step cert F e) es m
  ... | x , k , q with step-sound cert F e k
  ...   | u , j , p = u , j , ⇒-++ p q

  -- Every state of the initial closure is τ-reachable from s₀.
  initial-sound : ∀ cert s₀ {u} → u ∈ elems (closure cert (s₀ ∷ []) emptyT) → s₀ ⇒⟨ [] ⟩ u
  initial-sound cert s₀ =
    closure-every (λ u → s₀ ⇒⟨ [] ⟩ u) τ-snoc cert (s₀ ∷ []) emptyT
      (λ { (here refl) → done }) (λ m → ⊥-elim (emptyT-empty m))

  -- Every frontier state ends a weak run of the whole trace from s₀.
  frontier-sound : ∀ cert s₀ es {v} → v ∈ elems (frontier cert s₀ es) → s₀ ⇒⟨ es ⟩ v
  frontier-sound cert s₀ es m with frontierFrom-sound cert _ es m
  ... | u , k , q = ⇒-++ (initial-sound cert s₀ k) q

  ----------------------------------------------------------------------
  -- Completeness: no reachable state is omitted

  -- From a τ-closed frontier, every run's end state is in the later frontier.
  frontierFrom-complete : ∀ cert F es {u v} → Closed F → u ∈ elems F → u ⇒⟨ es ⟩ v →
                          v ∈ elems (frontierFrom cert F es)
  frontierFrom-complete cert F [] c m done = m
  frontierFrom-complete cert F [] c m (tau st p) = frontierFrom-complete cert F [] c (c m st) p
  frontierFrom-complete cert F (e ∷ es) c m (tau st p) =
    frontierFrom-complete cert F (e ∷ es) c (c m st) p
  frontierFrom-complete cert F (e ∷ es) c m (vis st p) =
    frontierFrom-complete cert (step cert F e) es
      (closure-closed cert (afterAll (elems F) e) emptyT closed-empty)
      (closure-has cert (afterAll (elems F) e) emptyT
        (afterAll-has (elems F) e m (after-complete st))) p

  -- Every end state of a weak run of the trace from s₀ is in the frontier.
  frontier-complete : ∀ cert s₀ es {v} → s₀ ⇒⟨ es ⟩ v → v ∈ elems (frontier cert s₀ es)
  frontier-complete cert s₀ es p =
    frontierFrom-complete cert _ es
      (closure-closed cert (s₀ ∷ []) emptyT closed-empty)
      (closure-has cert (s₀ ∷ []) emptyT (here refl)) p

  ----------------------------------------------------------------------
  -- Decision

  -- A trace is accepted exactly when its frontier is nonempty.
  hasTrace? : (∀ s → τAcc s) → (s₀ : S) (es : List E) → Dec (HasTrace s₀ es)
  hasTrace? cert s₀ es with elems (frontier cert s₀ es) in eq
  ... | [] = no λ { (v , p) → empty (subst (v ∈_) eq (frontier-complete cert s₀ es p)) }
    where
    empty : ∀ {v} → v ∈ [] → ⊥
    empty ()
  ... | u ∷ _ = yes (u , frontier-sound cert s₀ es (subst (u ∈_) (sym eq) (here refl)))
