import Miri.Frontend.ImportMIR
import Miri.Verification.BodyVCGen
import Miri.OperationalSafety

set_option maxHeartbeats 10000000
set_option maxRecDepth 65536

open Miri.Frontend Miri.Verification

import_mir "/content/bakeoff/mir/philox_round.json" as program

#check program.document
#check BodyVCGen.ProgramNoUB
#check BodyVCGen.prepareRoot

#eval match BodyVCGen.loadProgram program 0 with
  | .error msg => "failure: " ++ msg
  | .ok _ => "BodyVCGen.loadProgram accepted the selected root"
