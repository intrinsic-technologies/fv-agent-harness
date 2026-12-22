import Kernel.Proofs.ColdGuardSlotLocate
import Kernel.Proofs.ColdGuardSlotCopy
import Kernel.Proofs.ColdGuardSlotLinks
import Kernel.Proofs.ColdGuardSlotExit
import Kernel.Proofs.SlotInit

namespace Kernel.Proofs.Direct.ColdGuard.SlotInit
open Kernel.Proofs.Direct.SlotInit (Clear Source Huge Caller Entered Post)
open NicExec (GuardCert)
set_option autoImplicit false

variable {s : Fin 16} {x y z : View}

theorem build (src : Source z.ram) (p : Clear s y 67 z) :
    GuardCert (27+(15+(7*32+(3+7*32)))) z (Huge s z 32) :=
  (locate (s := s) p.pc p.base p.stack src).bind fun _ loc =>
    (copy loc src p.data).bind fun _ first => links first

theorem afterClear (c : Caller s x) (en : Entered s x y) (p : Clear s y 67 z) :
    GuardCert ((27+(15+(7*32+(3+7*32)))) + 4) z (Post s x) :=
  (build (en.src c p) p).bind fun _ l => restore c en p l

end Kernel.Proofs.Direct.ColdGuard.SlotInit
