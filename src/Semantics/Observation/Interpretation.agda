{-# OPTIONS --safe --guardedness #-}

-- Exact execution correspondence transports observation properties in both ways.
module Semantics.Observation.Interpretation where

open import Data.Product using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Semantics.Observation.Core as G
import Semantics.Observation.Execution as X
import Semantics.Observation.Simulation as S
import Semantics.Observation.MayTesting as M

module For {a t s r o s′ r′ o′} {Action : Set a} {Test : Set t}
  (source : G.System Action Test s r o) (target : G.System Action Test s′ r′ o′)
  (interpret : G.State source → G.State target)
  (tests : ∀ p test → (G.passes source p test → G.passes target (interpret p) test)
    × (G.passes target (interpret p) test → G.passes source p test))
  (sound : ∀ {p q actions} → X.Exec source p actions q
    → X.Exec target (interpret p) actions (interpret q))
  (complete : ∀ p {q actions} → X.Exec target (interpret p) actions q
    → Σ[ q′ ∈ G.State source ] (X.Exec source p actions q′ × q ≡ interpret q′)) where

  -- Frame/test correspondence preserves agreement without requiring state equality.
  agreement-to : ∀ {p q} → G.Agreement source source p q
    → G.Agreement target target (interpret p) (interpret q)
  agreement-to {p} {q} agreement test =
    (λ yes → proj₁ (tests q test) (proj₁ (agreement test) (proj₂ (tests p test) yes))) ,
    (λ yes → proj₁ (tests p test) (proj₂ (agreement test) (proj₂ (tests q test) yes)))

  -- Reflect agreement using the same test interpretation at each exact endpoint.
  agreement-from : ∀ {p q} → G.Agreement target target (interpret p) (interpret q)
    → G.Agreement source source p q
  agreement-from {p} {q} agreement test =
    (λ yes → proj₂ (tests q test) (proj₁ (agreement test) (proj₁ (tests p test) yes))) ,
    (λ yes → proj₂ (tests p test) (proj₂ (agreement test) (proj₁ (tests q test) yes)))

  -- Native steps restore source executions; replay preserves the residual relation.
  sim-to : ∀ {p q} → S.Sim source source p q
    → S.Sim target target (interpret p) (interpret q)
  sim-to sim .S.Sim.tests = agreement-to (sim .S.Sim.tests)
  sim-to {p} sim .S.Sim.match step
    with complete p (X.weak-exec target (X.step-weak target step))
  ... | p′ , sourceRun , refl with S.sim-replay source source sim sourceRun
  ...   | q′ , targetRun , next = interpret q′ , X.exec-weak target (sound targetRun) , sim-to next

  -- Reflection restores target residuals exactly, rather than selecting a new state.
  sim-from : ∀ {p q} → S.Sim target target (interpret p) (interpret q)
    → S.Sim source source p q
  sim-from sim .S.Sim.tests = agreement-from (sim .S.Sim.tests)
  sim-from {q = q} sim .S.Sim.match step
    with S.sim-replay target target sim (sound (X.weak-exec source (X.step-weak source step)))
  ... | q′ , targetRun , next with complete q targetRun
  ...   | q″ , sourceRun , refl = q″ , X.exec-weak source sourceRun , sim-from next

  -- Finite may inclusion transports with the same public word and terminal tests.
  may-to : ∀ {p q} → M.MayIncluded source source p q
    → M.MayIncluded target target (interpret p) (interpret q)
  may-to {p} included run with complete p run
  ... | p′ , sourceRun , refl with included sourceRun
  ...   | q′ , targetRun , agreement = interpret q′ , sound targetRun , agreement-to agreement

  -- Finite privacy reflection uses completeness on the matched target execution.
  may-from : ∀ {p q} → M.MayIncluded target target (interpret p) (interpret q)
    → M.MayIncluded source source p q
  may-from {q = q} included run with included (sound run)
  ... | q′ , targetRun , agreement with complete q targetRun
  ...   | q″ , sourceRun , refl = q″ , sourceRun , agreement-from agreement
