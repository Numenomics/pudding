module
prelude
public import Expected
import Anneal.AiPcc.MirPcc

namespace Proof

open Trusted.MirAst Trusted.MirSemantics

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, trivial⟩
  intro id body found
  cases id with
  | zero =>
      have same : Captured.body_0 = body := Option.some.inj found
      subst same
      exact Anneal.AiPcc.AutoProve.bodyVerified_of_autoVerifyAcyclic found rfl rfl
  | succ id => cases found

end Proof
