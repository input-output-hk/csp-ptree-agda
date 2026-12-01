{-# OPTIONS --guardedness #-}

-- Conservative adapters: raw native labels, INCLUDING termination, with no tests.
-- The abstract observation core itself has no dependency on process trees.
open import Level using (0ℓ; _⊔_) renaming (suc to lsuc)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (refl)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_,_)
open import Process_Trees

module Semantics.Observation.Native {ℓ ℓe ℓi}
  {E : Set ℓ → Set ℓe} {I : Set ℓ → Set ℓi} where

open import Semantics.Observation.Core
open import Semantics.Observation.Execution
open import Semantics.Observation.Simulation
import Semantics.LTS {E = E} {I = I} as L
import Semantics.WeakBisim {E = E} {I = I} as W
import Semantics.WeakSim {E = E} {I = I} as S
import Semantics.Failures {E = E} {I = I} as F

module _ {ℓr} (R : Set ℓr) where

  -- Map internal labels only; Event√ keeps every visible payload and return value.
  label : Maybe (L.Event√ R) → L.Label R
  label nothing = L.τ
  label (just event) = L.ev event

  -- Empty tests recover the original native weak-matching theory exactly.
  native : System (L.Event√ R) ⊥ (lsuc ℓ ⊔ ℓe ⊔ ℓi ⊔ ℓr)
    (lsuc ℓ ⊔ ℓe ⊔ ℓi ⊔ ℓr) 0ℓ
  native .State = PTree E I R
  native .step p a q = L._─[_]─►_ p (label a) q
  native .passes p ()

  -- Generic internal reachability is a native τ path with identical endpoints.
  to-native-silent : ∀ {p q} → SilentStar native p q → W._─[τ*]─►_ p q
  to-native-silent stay = W.τ*-refl
  to-native-silent (advance event rest) = W.τ*-step event (to-native-silent rest)

  -- Every native τ path has a generic internal-path witness.
  from-native-silent : ∀ {p q} → W._─[τ*]─►_ p q → SilentStar native p q
  from-native-silent W.τ*-refl = stay
  from-native-silent (W.τ*-step event rest) = advance event (from-native-silent rest)

  -- Weak-step conversion preserves exact native labels and endpoints.
  to-native-weak : ∀ {p q a} → WeakStep native p a q → W._═[_]═►_ p (label a) q
  to-native-weak (quiet path) = W.wτ (to-native-silent path)
  to-native-weak (visible before event after) = W.wev (to-native-silent before) event (to-native-silent after)

  -- The converse includes observable termination rather than discarding it.
  from-native-weak : ∀ {p q a} → W._═[_]═►_ p (label a) q → WeakStep native p a q
  from-native-weak {a = nothing} (W.wτ path) = quiet (from-native-silent path)
  from-native-weak {a = just a} (W.wev before event after) =
    visible (from-native-silent before) event (from-native-silent after)

  -- Generic finite executions retain the exact existing native event trace.
  to-native-exec : ∀ {p q as} → Exec native p as q → F._⟹⟨_⟩_ p as q
  to-native-exec finished = F.⟹-refl
  to-native-exec (internal event rest) = F.⟹-τ event (to-native-exec rest)
  to-native-exec (emitted event rest) = F.⟹-ev event (to-native-exec rest)

  -- Every existing native finite execution has a generic execution witness.
  from-native-exec : ∀ {p q as} → F._⟹⟨_⟩_ p as q → Exec native p as q
  from-native-exec F.⟹-refl = finished
  from-native-exec (F.⟹-τ event rest) = internal event (from-native-exec rest)
  from-native-exec (F.⟹-ev event rest) = emitted event (from-native-exec rest)

  -- Existing native weak simulation supplies the generic simulation fields.
  wsim-to-observation : ∀ {p q} → S.WSim R p q → Sim native native p q
  wsim-to-observation sim .Sim.tests ()
  wsim-to-observation sim .Sim.match {l = nothing} event with sim .S.WSim.fwd .W.WSimF.on-tau event
  ... | q′ , weak , next = q′ , from-native-weak weak , wsim-to-observation next
  wsim-to-observation sim .Sim.match {l = just a} event with sim .S.WSim.fwd .W.WSimF.on-ev event
  ... | q′ , weak , next = q′ , from-native-weak weak , wsim-to-observation next

  -- Generic simulation with empty tests recovers the ORIGINAL WSim type.
  observation-to-wsim : ∀ {p q} → Sim native native p q → S.WSim R p q
  observation-to-wsim sim .S.WSim.fwd .W.WSimF.on-tau event with sim .Sim.match {l = nothing} event
  ... | q′ , weak , next = q′ , to-native-weak weak , observation-to-wsim next
  observation-to-wsim sim .S.WSim.fwd .W.WSimF.on-ev event with sim .Sim.match {l = just _} event
  ... | q′ , weak , next = q′ , to-native-weak weak , observation-to-wsim next

  -- Existing native bisimulation supplies a SHARED generic residual relation.
  wbisim-to-observation : ∀ {p q} → W.Wbisim R p q → Bisim native native p q
  wbisim-to-observation bis .Bisim.tests ()
  wbisim-to-observation bis .Bisim.forward {l = nothing} event with bis .W.Wbisim.fwd .W.WSimF.on-tau event
  ... | q′ , weak , next = q′ , from-native-weak weak , wbisim-to-observation next
  wbisim-to-observation bis .Bisim.forward {l = just a} event with bis .W.Wbisim.fwd .W.WSimF.on-ev event
  ... | q′ , weak , next = q′ , from-native-weak weak , wbisim-to-observation next
  wbisim-to-observation bis .Bisim.backward {l = nothing} event with bis .W.Wbisim.bwd .W.WSimF.on-tau event
  ... | p′ , weak , next = p′ , from-native-weak weak , wbisim-to-observation (W.wbisim-sym next)
  wbisim-to-observation bis .Bisim.backward {l = just a} event with bis .W.Wbisim.bwd .W.WSimF.on-ev event
  ... | p′ , weak , next = p′ , from-native-weak weak , wbisim-to-observation (W.wbisim-sym next)

  -- Generic bisimulation with empty tests recovers the ORIGINAL Wbisim type.
  observation-to-wbisim : ∀ {p q} → Bisim native native p q → W.Wbisim R p q
  observation-to-wbisim bis .W.Wbisim.fwd .W.WSimF.on-tau event with bis .Bisim.forward {l = nothing} event
  ... | q′ , weak , next = q′ , to-native-weak weak , observation-to-wbisim next
  observation-to-wbisim bis .W.Wbisim.fwd .W.WSimF.on-ev event with bis .Bisim.forward {l = just _} event
  ... | q′ , weak , next = q′ , to-native-weak weak , observation-to-wbisim next
  observation-to-wbisim bis .W.Wbisim.bwd .W.WSimF.on-tau event with bis .Bisim.backward {l = nothing} event
  ... | p′ , weak , next = p′ , to-native-weak weak , observation-to-wbisim (bisim-sym next)
  observation-to-wbisim bis .W.Wbisim.bwd .W.WSimF.on-ev event with bis .Bisim.backward {l = just _} event
  ... | p′ , weak , next = p′ , to-native-weak weak , observation-to-wbisim (bisim-sym next)

  -- Native termination remains a visible public action in this raw adapter.
  termination-visible : ∀ r → step native (ptree (ret r)) (just (L.√ r)) deadlock
  termination-visible r = L.sRet refl

  -- The corresponding finite observation records the exact returned value.
  termination-run : ∀ r → Exec native (ptree (ret r)) (L.√ r ∷ []) deadlock
  termination-run r = emitted (termination-visible r) finished
