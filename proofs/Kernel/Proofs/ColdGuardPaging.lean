import Kernel.Proofs.ColdGuardPagingStack
import Kernel.Proofs.ColdGuardSlot

namespace Kernel.Proofs.Direct.ColdGuard.Paging
open Kernel.Proofs.Direct.Paging (Caller Started Loop Post slotCost cost)
open NicExec (GuardCert)
set_option autoImplicit false

variable {x y : View} {k : Nat}

theorem step (hk : k < 16) (h : Loop x k y) : GuardCert slotCost y (Loop x (k+1)) :=
  (call hk h).bind fun _ c =>
    (ColdGuard.SlotInit.run c.input).bind fun _ r => cycle hk h c r

theorem slots (c : Caller x) (h : Started x y) : GuardCert (slotCost*16) y (Loop x 16) :=
  GuardCert.iterate (Loop x) (fun lt => step lt) 16 rfl (h.beginLoop c)

theorem run (c : Caller x) : GuardCert cost x (Post x) :=
  (prepare c).bind fun _ p =>
    (slots c p).bind fun _ loop => restore loop c

end Kernel.Proofs.Direct.ColdGuard.Paging
