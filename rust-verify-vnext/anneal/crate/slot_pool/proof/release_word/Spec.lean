module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Safety only: `UnitTheorem` itself requires every captured body to be `BodyVerified`
(no UB, no failing `Assert` such as `RemByZero`/`DivByZero`, for every well-typed `usize`
argument). No functional property is claimed for this unit (`property := True`). -/
noncomputable def specs : Specs := ⟨fun _ _ => True, fun _ => True⟩

end Spec

end
