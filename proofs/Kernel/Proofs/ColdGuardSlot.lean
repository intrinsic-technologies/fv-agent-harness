import Kernel.Proofs.ColdGuardFill
import Kernel.Proofs.ColdGuardSlotBuild

namespace Kernel.Proofs.Direct.ColdGuard.SlotInit
open Kernel.Proofs.Direct.SlotInit (Caller cost Post)
open NicExec (GuardCert)
set_option autoImplicit false

theorem run {s : Fin 16} {x : View} (c : Caller s x) : GuardCert cost x (Post s x) :=
  (enter c).bind fun _ en =>
    (allPages en.clear).bind fun _ p => afterClear c en p

end Kernel.Proofs.Direct.ColdGuard.SlotInit
