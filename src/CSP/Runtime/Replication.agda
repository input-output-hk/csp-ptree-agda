{-# OPTIONS --guardedness #-}

-- Independent lazy replication scheduler with exact native correspondence.
open import Level using (Level; _⊔_) renaming (suc to lsuc)
open import Data.Nat using (ℕ; suc)
open import Data.Maybe using (Maybe; just; nothing) renaming (map to mapMaybe)
open import Data.Maybe.Properties using (just-injective)
open import Data.List using (List; []; _∷_; map)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Data.Unit.Polymorphic using (⊤) renaming (tt to ptt)
open import Data.Product using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Class.DecEq.Core using (DecEq)
open import Process_Trees
open PTree using (force)

module CSP.Runtime.Replication {ℓ ℓe ℓr} {Ev : Set ℓ → Set ℓe}
  (Ev-≟ : (x y : AnyTypes Ev) → Dec (x ≡ y)) where

open import CSP.Operators Ev-≟
  using (Stop; Prefix; Output; Prefix-cont; Output-cont; _⦀_; ∅ES; viewV; viewT;
    par-pVis; par-brBoth)
open import CSP.Replication Ev-≟ using (Rep; rep-vis)
open import CSP.Laws.Traces.ReplicationSteps Ev-≟
  using (repBoth; ev→viewV; Rep-τ-elim; τRun; τFresh; repBoth-τ-elim;
    Rep-τRun-intro; Rep-τFresh-intro; repBoth-τ0; repBoth-τ1)
open import CSP.Laws.Traces.TraceLawsParallel Ev-≟
  using (par-brNode; fPar-nn; Par-τ-L; Par-τ-R; par-brNode-τL; par-brNode-τR)
open import CSP.Laws.Traces.TraceLawsParallelElim Ev-≟
  using (Par-τ-elim; τL; τR; viewV-ev)
open import CSP.Laws.Traces.TraceLawsParallelTrace Ev-≟ using (brBoth-τ-elim)
open import Semantics.LTS {E = Ev} {I = ExtI Ev}
  using (Event√; evLabel; evl; √; ev; τ; _─[_]─►_; sVis; sTau; sSil; sRet)
open import Semantics.Failures {E = Ev} {I = ExtI Ev}
  using (_⟹⟨_⟩_; ⟹-refl; ⟹-ev; ⟹-τ)


-- Scheduler trees never return; keep the return universe parametric.
Proc : Set (lsuc ℓ ⊔ ℓe ⊔ ℓr)
Proc = PTree Ev (ExtI Ev) (⊤ {ℓr})

-- Interleaving and Rep use the same unused return merger.
merge : ⊤ {ℓr} → ⊤ {ℓr} → ⊤ {ℓr}
merge _ _ = ptt

-- Prefix and output continuations describe local role stages; pools are lazy.
-- The family argument permits unbounded replication without a finite truncation.
data Runtime : Set (lsuc ℓ ⊔ ℓe) where
  stop : Runtime
  receive : ∀ {A : Set ℓ} → Ev A → (A → Runtime) → Runtime
  send : ∀ {A : Set ℓ} → (eq : DecEq A) → Ev A → A → Runtime → Runtime
  parallel : Runtime → Runtime → Runtime
  pool : (ℕ → Runtime) → ℕ → Runtime → Runtime
  par-choice : Runtime → Runtime → Runtime → Runtime → Runtime
  rep-choice : (ℕ → Runtime) → ℕ → Runtime → Runtime → Runtime → Runtime

-- Interpret scheduler states using exactly the library CSP operators.
denote : Runtime → Proc
denote stop = Stop
denote (receive e k) = Prefix e (λ a → denote (k a))
denote (send eq e a P) = Output ⦃ eq ⦄ e a (denote P)
denote (parallel P Q) = denote P ⦀ denote Q
denote (pool G k Q) = Rep merge (λ i → denote (G i)) k (denote Q)
denote (par-choice P Q P′ Q′) =
  par-brNode ∅ES merge (denote P) (denote Q) (denote P′) (denote Q′)
denote (rep-choice G k Q Q′ P′) =
  repBoth merge (λ i → denote (G i)) k (denote Q) (denote Q′) (denote P′)

-- A prefix menu compares channels and then accepts any value of that channel.
receive-menu : ∀ {A} → Ev A → (A → Runtime)
  → (at : AnyTypes Ev) → proj₁ at → Maybe Runtime
receive-menu {A} e k at a with Ev-≟ (A , e) at
... | yes refl = just (k a)
... | no _ = nothing

-- An output menu also checks that the offered value is the required payload.
send-menu : ∀ {A} → DecEq A → Ev A → A → Runtime
  → (at : AnyTypes Ev) → proj₁ at → Maybe Runtime
send-menu {A} eq e value P at a with Ev-≟ (A , e) at
... | no _ = nothing
... | yes refl with DecEq._≟_ eq a value
...   | yes _ = just P
...   | no _ = nothing

-- Outside synchronization, two offers form a pending internal commitment.
parallel-menu : Runtime → Runtime → Maybe Runtime → Maybe Runtime → Maybe Runtime
parallel-menu P Q (just P′) (just Q′) = just (par-choice P Q P′ Q′)
parallel-menu P Q (just P′) nothing = just (parallel P′ Q)
parallel-menu P Q nothing (just Q′) = just (parallel P Q′)
parallel-menu P Q nothing nothing = nothing

-- A fresh copy advances its counter only when it takes its first step.
pool-menu : (ℕ → Runtime) → ℕ → Runtime
  → Maybe Runtime → Maybe Runtime → Maybe Runtime
pool-menu G k Q (just Q′) (just P′) = just (rep-choice G k Q Q′ P′)
pool-menu G k Q (just Q′) nothing = just (pool G k Q′)
pool-menu G k Q nothing (just P′) = just (pool G (suc k) (parallel Q P′))
pool-menu G k Q nothing nothing = nothing

-- The independent operational visible successor menu, including fresh spawning.
visible : Runtime → (at : AnyTypes Ev) → proj₁ at → Maybe Runtime
visible stop at a = nothing
visible (receive e k) at a = receive-menu e k at a
visible (send eq e value P) at a = send-menu eq e value P at a
visible (parallel P Q) at a = parallel-menu P Q (visible P at a) (visible Q at a)
visible (pool G k Q) at a = pool-menu G k Q (visible Q at a) (visible (G k) at a)
visible (par-choice P Q P′ Q′) at a = nothing
visible (rep-choice G k Q Q′ P′) at a = nothing

-- Every interpreted scheduler state has a fused react node, never ret or sil.
Reactive : Proc → Set (lsuc ℓ ⊔ ℓe ⊔ ℓr)
Reactive P = Σ[ v ∈ ((at : AnyTypes Ev) → proj₁ at → Maybe Proc) ]
  Σ[ t ∈ ((i : AnyTypes (ExtI Ev)) → proj₁ i → Maybe Proc) ] (force P ≡ react v t)

-- A parallel composition of two react nodes is again a react node.
parallel-reactive : ∀ {P Q} → Reactive P → Reactive Q → Reactive (P ⦀ Q)
parallel-reactive (vp , tp , ep) (vq , tq , eq) = _ , _ , fPar-nn ∅ES merge ep eq tt tt

-- Reactivity is an invariant of all scheduler syntax, including pending choices.
denote-reactive : ∀ R → Reactive (denote R)
denote-reactive stop = _ , _ , refl
denote-reactive (receive e k) = _ , _ , refl
denote-reactive (send eq e a P) = _ , _ , refl
denote-reactive (parallel P Q) = parallel-reactive (denote-reactive P) (denote-reactive Q)
denote-reactive (pool G k Q) = _ , _ , refl
denote-reactive (par-choice P Q P′ Q′) = _ , _ , refl
denote-reactive (rep-choice G k Q Q′ P′) = _ , _ , refl

-- The native parallel successor calculation, named independently of its node.
parallel-native : Proc → Proc → Maybe Proc → Maybe Proc → Maybe Proc
parallel-native P Q (just P′) (just Q′) = just (par-brNode ∅ES merge P Q P′ Q′)
parallel-native P Q (just P′) nothing = just (P′ ⦀ Q)
parallel-native P Q nothing (just Q′) = just (P ⦀ Q′)
parallel-native P Q nothing nothing = nothing

-- The native parallel menu depends only on the two visible operand menus.
parallel-view : ∀ P Q → Reactive P → Reactive Q → ∀ at a
  → viewV (force (P ⦀ Q)) at a
    ≡ parallel-native P Q (viewV (force P) at a) (viewV (force Q) at a)
parallel-view P Q (vp , tp , ep) (vq , tq , eq) at a
  with force P | force Q | ep | eq
... | react _ _ | react _ _ | refl | refl with vp at a | vq at a
...   | just _ | just _ = refl
...   | just _ | nothing = refl
...   | nothing | just _ = refl
...   | nothing | nothing = refl

-- Mapping the syntax successors gives precisely the native parallel successors.
parallel-menu-denote : ∀ P Q x y
  → mapMaybe denote (parallel-menu P Q x y)
    ≡ parallel-native (denote P) (denote Q) (mapMaybe denote x) (mapMaybe denote y)
parallel-menu-denote P Q (just P′) (just Q′) = refl
parallel-menu-denote P Q (just P′) nothing = refl
parallel-menu-denote P Q nothing (just Q′) = refl
parallel-menu-denote P Q nothing nothing = refl

-- The native replication successor calculation keeps the actual counter.
pool-native : (ℕ → Proc) → ℕ → Proc → Maybe Proc → Maybe Proc → Maybe Proc
pool-native G k Q (just Q′) (just P′) = just (repBoth merge G k Q Q′ P′)
pool-native G k Q (just Q′) nothing = just (Rep merge G k Q′)
pool-native G k Q nothing (just P′) = just (Rep merge G (suc k) (Q ⦀ P′))
pool-native G k Q nothing nothing = nothing

-- The native Rep menu reads exactly the running and next-fresh menus.
pool-view : ∀ G k Q at a
  → viewV (force (Rep merge G k Q)) at a
    ≡ pool-native G k Q (viewV (force Q) at a) (viewV (force (G k)) at a)
pool-view G k Q at a with viewV (force Q) at a | viewV (force (G k)) at a
... | just _ | just _ = refl
... | just _ | nothing = refl
... | nothing | just _ = refl
... | nothing | nothing = refl

-- Syntax replication successors interpret to the exact native successors.
pool-menu-denote : ∀ G k Q x y
  → mapMaybe denote (pool-menu G k Q x y)
    ≡ pool-native (λ i → denote (G i)) k (denote Q) (mapMaybe denote x) (mapMaybe denote y)
pool-menu-denote G k Q (just Q′) (just P′) = refl
pool-menu-denote G k Q (just Q′) nothing = refl
pool-menu-denote G k Q nothing (just P′) = refl
pool-menu-denote G k Q nothing nothing = refl

-- A receive menu interprets to the library Prefix continuation pointwise.
receive-menu-denote : ∀ {A} (e : Ev A) k at a
  → mapMaybe denote (receive-menu e k at a)
    ≡ Prefix-cont e (λ x → denote (k x)) at a
receive-menu-denote {A} e k at a with Ev-≟ (A , e) at
... | yes refl = refl
... | no _ = refl

-- An output menu interprets to the library Output continuation pointwise.
send-menu-denote : ∀ {A} eq (e : Ev A) value P at a
  → mapMaybe denote (send-menu eq e value P at a)
    ≡ Output-cont ⦃ eq ⦄ e value (denote P) at a
send-menu-denote {A} eq e value P at a with Ev-≟ (A , e) at
... | no _ = refl
... | yes refl with DecEq._≟_ eq a value
...   | yes _ = refl
...   | no _ = refl

-- General visible-step correspondence, for every runtime and every event value.
visible-denote : ∀ R at a
  → mapMaybe denote (visible R at a) ≡ viewV (force (denote R)) at a
visible-denote stop at a = refl
visible-denote (receive e k) at a = receive-menu-denote e k at a
visible-denote (send eq e value P) at a = send-menu-denote eq e value P at a
visible-denote (parallel P Q) at a = trans (parallel-menu-denote P Q (visible P at a) (visible Q at a))
  (trans (cong₂ (parallel-native (denote P) (denote Q))
    (visible-denote P at a) (visible-denote Q at a))
    (sym (parallel-view (denote P) (denote Q) (denote-reactive P) (denote-reactive Q) at a)))
visible-denote (pool G k Q) at a = trans (pool-menu-denote G k Q (visible Q at a) (visible (G k) at a))
  (trans (cong₂ (pool-native (λ i → denote (G i)) k (denote Q))
    (visible-denote Q at a) (visible-denote (G k) at a))
    (sym (pool-view (λ i → denote (G i)) k (denote Q) at a)))
visible-denote (par-choice P Q P′ Q′) at a = refl
visible-denote (rep-choice G k Q Q′ P′) at a = refl

-- Operational silent steps propagate through accumulators or resolve a pending
-- collision; a fresh silent step also starts that copy and increments its pool.
data Silent : Runtime → Runtime → Set (lsuc ℓ ⊔ ℓe) where
  parallel-left : ∀ {P P′ Q} → Silent P P′ → Silent (parallel P Q) (parallel P′ Q)
  parallel-right : ∀ {P Q Q′} → Silent Q Q′ → Silent (parallel P Q) (parallel P Q′)
  pool-running : ∀ {G k Q Q′} → Silent Q Q′ → Silent (pool G k Q) (pool G k Q′)
  pool-fresh : ∀ {G k Q P′} → Silent (G k) P′
    → Silent (pool G k Q) (pool G (suc k) (parallel Q P′))
  par-commit-left : ∀ {P Q P′ Q′} → Silent (par-choice P Q P′ Q′) (parallel P′ Q)
  par-commit-right : ∀ {P Q P′ Q′} → Silent (par-choice P Q P′ Q′) (parallel P Q′)
  rep-commit-running : ∀ {G k Q Q′ P′} → Silent (rep-choice G k Q Q′ P′) (pool G k Q′)
  rep-commit-fresh : ∀ {G k Q Q′ P′}
    → Silent (rep-choice G k Q Q′ P′) (pool G (suc k) (parallel Q P′))

-- Every operational silent step is one genuine native LTS step.
silent-sound : ∀ {R S} → Silent R S → denote R ─[ τ ]─► denote S
silent-sound (parallel-left {P} {Q = Q} st) =
  Par-τ-L ∅ES merge (denote P) (denote Q) (silent-sound st)
silent-sound (parallel-right {P} {Q} st) =
  Par-τ-R ∅ES merge (denote P) (denote Q) (silent-sound st)
silent-sound (pool-running {G} {k} {Q} st) =
  Rep-τRun-intro merge (λ i → denote (G i)) k (denote Q) (silent-sound st)
silent-sound (pool-fresh {G} {k} {Q} st) =
  Rep-τFresh-intro merge (λ i → denote (G i)) k (denote Q) (silent-sound st)
silent-sound (par-commit-left {P} {Q} {P′} {Q′}) =
  par-brNode-τL ∅ES merge (denote P) (denote Q) (denote P′) (denote Q′)
silent-sound (par-commit-right {P} {Q} {P′} {Q′}) =
  par-brNode-τR ∅ES merge (denote P) (denote Q) (denote P′) (denote Q′)
silent-sound (rep-commit-running {G} {k} {Q} {Q′} {P′}) =
  repBoth-τ0 merge (λ i → denote (G i)) k (denote Q) (denote Q′) (denote P′)
silent-sound (rep-commit-fresh {G} {k} {Q} {Q′} {P′}) =
  repBoth-τ1 merge (λ i → denote (G i)) k (denote Q) (denote Q′) (denote P′)

-- Conversely every native silent successor has an exact operational residual.
silent-complete : ∀ R {Q} → denote R ─[ τ ]─► Q
  → Σ[ S ∈ Runtime ] (Silent R S × Q ≡ denote S)
silent-complete stop (sSil ())
silent-complete stop (sTau refl ())
silent-complete (receive e k) (sSil ())
silent-complete (receive e k) (sTau refl ())
silent-complete (send eq e a P) (sSil ())
silent-complete (send eq e a P) (sTau refl ())
silent-complete (parallel P Q) st with Par-τ-elim ∅ES merge (denote P) (denote Q) st
... | τL P′ pst refl with silent-complete P pst
...   | S , silent , refl = parallel S Q , parallel-left silent , refl
silent-complete (parallel P Q) st | τR Q′ qst refl with silent-complete Q qst
... | S , silent , refl = parallel P S , parallel-right silent , refl
silent-complete (pool G k Q) st with Rep-τ-elim merge (λ i → denote (G i)) k (denote Q) st
... | τRun qst with silent-complete Q qst
...   | S , silent , refl = pool G k S , pool-running silent , refl
silent-complete (pool G k Q) st | τFresh pst with silent-complete (G k) pst
... | S , silent , refl = pool G (suc k) (parallel Q S) , pool-fresh silent , refl
silent-complete (par-choice P Q P′ Q′) st
  with brBoth-τ-elim ∅ES merge (denote P) (denote Q) (denote P′) (denote Q′) st
... | inj₁ refl = parallel P′ Q , par-commit-left , refl
... | inj₂ refl = parallel P Q′ , par-commit-right , refl
silent-complete (rep-choice G k Q Q′ P′) st
  with repBoth-τ-elim merge (λ i → denote (G i)) k (denote Q) (denote Q′) (denote P′) st
... | inj₁ refl = pool G k Q′ , rep-commit-running , refl
... | inj₂ refl = pool G (suc k) (parallel Q P′) , rep-commit-fresh , refl

-- An operational visible successor is a native step to its exact interpretation.
visible-sound : ∀ {R S at a} → visible R at a ≡ just S
  → denote R ─[ ev (evl (evLabel (proj₁ at) (proj₂ at) a)) ]─► denote S
visible-sound {R} {at = at} {a} found = viewV-ev refl
  (trans (sym (visible-denote R at a)) (cong (mapMaybe denote) found))

-- Reflect a native offer, without assuming injectivity or eta for process trees.
visible-complete : ∀ R at a {Q} → viewV (force (denote R)) at a ≡ just Q
  → Σ[ S ∈ Runtime ] (visible R at a ≡ just S × Q ≡ denote S)
visible-complete R at a found with visible R at a in menu
... | just S = S , refl , sym (just-injective
  (trans (sym (cong (mapMaybe denote) menu)) (trans (visible-denote R at a) found)))
... | nothing with trans (sym (cong (mapMaybe denote) menu)) (trans (visible-denote R at a) found)
...   | ()

-- React and ret are disjoint even when their continuation functions are opaque.
react-not-ret : ∀ {v t r} → react {E = Ev} {I = ExtI Ev} {R = ⊤ {ℓr}}
  v t ≡ ret r → ⊥
react-not-ret ()

-- No interpreted scheduler state can perform observable termination.
denote-no-return : ∀ R {r Q} → denote R ─[ ev (√ r) ]─► Q → ⊥
denote-no-return R (sRet eq) with denote-reactive R
... | v , t , reactive = react-not-ret (trans (sym reactive) eq)

-- Raw-event clients choose a codec; channel/value encoding is proved explicitly.
module Encoded {x} (Raw : Set x)
  (raw-channel : Raw → AnyTypes Ev)
  (raw-value : (r : Raw) → proj₁ (raw-channel r))
  (event : Raw → Event√ (⊤ {ℓr}))
  (event-law : ∀ r → event r ≡ evl (evLabel (proj₁ (raw-channel r)) (proj₂ (raw-channel r)) (raw-value r))) where

  -- Raw operational lookup uses only syntax and the client's typed codec.
  raw-visible : Runtime → Raw → Maybe Runtime
  raw-visible R r = visible R (raw-channel r) (raw-value r)

  -- Codec correctness supplies a native step to the exact denoted successor.
  raw-visible-sound : ∀ {R S r} → raw-visible R r ≡ just S
    → denote R ─[ ev (event r) ]─► denote S
  raw-visible-sound {R} {r = r} found =
    subst (λ e → denote R ─[ ev e ]─► _) (sym (event-law r)) (visible-sound {R = R} found)

  -- Every native encoded action restores an exact syntax residual.
  raw-visible-complete : ∀ R r {Q} → denote R ─[ ev (event r) ]─► Q
    → Σ[ S ∈ Runtime ] (raw-visible R r ≡ just S × Q ≡ denote S)
  raw-visible-complete R r st = visible-complete R (raw-channel r) (raw-value r)
    (ev→viewV (subst (λ e → denote R ─[ ev e ]─► _) (event-law r) st))

  -- Finite operational executions retain every raw action and silent commitment.
  data Run : Runtime → List Raw → Runtime → Set (lsuc ℓ ⊔ ℓe ⊔ x) where
    done : ∀ {R} → Run R [] R
    internal : ∀ {R S T rs} → Silent R S → Run S rs T → Run R rs T
    advance : ∀ {R S T r rs} → raw-visible R r ≡ just S → Run S rs T → Run R (r ∷ rs) T

  -- General execution soundness preserves the exact native endpoint.
  run-sound : ∀ {R S rs} → Run R rs S → denote R ⟹⟨ map event rs ⟩ denote S
  run-sound done = ⟹-refl
  run-sound (internal st run) = ⟹-τ (silent-sound st) (run-sound run)
  run-sound (advance {R = R} {r = r} st run) =
    ⟹-ev (raw-visible-sound {R = R} {r = r} st) (run-sound run)

  -- General execution completeness retains the same raw log and exact endpoint.
  -- All counters, incomplete roles, and same-event commitment nodes are retained.
  run-complete : ∀ R rs {Q} → denote R ⟹⟨ map event rs ⟩ Q
    → Σ[ S ∈ Runtime ] (Run R rs S × Q ≡ denote S)
  run-complete R [] ⟹-refl = R , done , refl
  run-complete R [] (⟹-τ st rest) with silent-complete R st
  ... | S , silent , refl with run-complete S [] rest
  ...   | T , run , eq = T , internal silent run , eq
  run-complete R (r ∷ rs) (⟹-τ st rest) with silent-complete R st
  ... | S , silent , refl with run-complete S (r ∷ rs) rest
  ...   | T , run , eq = T , internal silent run , eq
  run-complete R (r ∷ rs) (⟹-ev st rest) with raw-visible-complete R r st
  ... | S , visible , refl with run-complete S rs rest
  ...   | T , run , eq = T , advance visible run , eq


-- Total codecs also account for every native event, not just an input log.
module Complete {x} (Raw : Set x)
  (raw-channel : Raw → AnyTypes Ev)
  (raw-value : (r : Raw) → proj₁ (raw-channel r))
  (event : Raw → Event√ (⊤ {ℓr}))
  (event-law : ∀ r → event r ≡ evl (evLabel (proj₁ (raw-channel r)) (proj₂ (raw-channel r)) (raw-value r)))
  (raw-of-event : ∀ {A} → (e : Ev A) → A → Raw)
  (event-of-raw : ∀ {A} (e : Ev A) a → event (raw-of-event e a) ≡ evl (evLabel A e a)) where
  open Encoded Raw raw-channel raw-value event event-law

  -- Completeness for ALL native finite LTS runs, rather than assuming a raw log in
  -- advance. Termination is excluded by the model, and every other typed action is
  -- represented by its exact raw event. Thus the raw codec omits no nontermination action.
  all-runs-complete : ∀ R {s Q} → denote R ⟹⟨ s ⟩ Q
    → Σ[ rs ∈ List Raw ] Σ[ S ∈ Runtime ] (Run R rs S × s ≡ map event rs × Q ≡ denote S)
  all-runs-complete R ⟹-refl = [] , R , done , refl , refl
  all-runs-complete R (⟹-τ st rest) with silent-complete R st
  ... | S , silent , refl with all-runs-complete S rest
  ...   | rs , T , run , labels , endpoint = rs , T , internal silent run , labels , endpoint
  all-runs-complete R (⟹-ev {e = √ r} st rest) = ⊥-elim (denote-no-return R st)
  all-runs-complete R (⟹-ev {q = P′} {e = evl (evLabel A e a)} st rest)
    with raw-visible-complete R (raw-of-event e a)
      (subst (λ label → denote R ─[ ev label ]─► P′) (sym (event-of-raw e a)) st)
  ... | S , found , refl with all-runs-complete S rest
  ...   | rs , T , run , labels , endpoint = raw-of-event e a ∷ rs , T , advance found run ,
    cong₂ _∷_ (sym (event-of-raw e a)) labels , endpoint

