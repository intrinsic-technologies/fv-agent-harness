import Kernel.Proofs.UserFaultCleanupJoin
import Kernel.Proofs.UserFaultContext
import Kernel.Proofs.ProcessRunExitStack
import Kernel.Proofs.SlotModelTrapState

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun (RoleBytes entryAddr)
open Kernel.Proofs.Direct.UserMap (countAddr)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (ExitSaved ExitArea)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState}
  {s i t : Fin 16} {a ret : Addr} {r : Regs}

theorem ExitStack.area (ha : ExitStack a) : ExitArea a := by
  have := ha.lo
  have := ha.hi
  exact ⟨by omega,by omega⟩

namespace Cleaned
variable [Kernel.Proofs.NetworkConfig] (h : Cleaned w e s i a b c)
include h

theorem stack (ha : ExitStack a) :
    Frame (Window a.toNat (0x1240000 - a.toNat)) b.cpu.external c.cpu.external :=
  h.effect.frame.mono fun _ hp => OffExit.stack ha hp

theorem saved (ha : ExitStack a) (old : ExitSaved r a ret b.cpu.external) :
    ExitSaved r a ret c.cpu.external := by
  apply old.frame ha.area
  apply (h.stack ha).mono
  intro p hp
  have := ha.hi
  unfold Window at *
  omega

theorem table (ha : ExitStack a) :
    Frame (fun p => Window 0x20d210 (912*16) p ∧ ¬ Window (countAddr i).toNat 8 p)
      b.cpu.external c.cpu.external :=
  h.effect.frame.mono fun _ hp => OffExit.table ha hp.1 hp.2

theorem roles (ha : ExitStack a) : Frame RoleBytes b.cpu.external c.cpu.external :=
  h.effect.frame.mono fun _ hp => OffExit.role ha hp

theorem peer (ha : ExitStack a) (ne : t ≠ i) :
    Frame (SlotInit.pages t) b.cpu.external c.cpu.external :=
  h.effect.frame.mono fun _ hp => OffExit.peer ha ne hp

theorem paging (ha : ExitStack a) (lay : Paging.LayoutWords b.cpu.external) :
    Paging.LayoutWords c.cpu.external :=
  OffExit.paging ha h.effect.frame lay

theorem registers (bx : b.cpu.GPR[3] = entryAddr i) (idx : b.cpu.GPR[15] = bump i.val) :
    c.cpu.GPR[3] = entryAddr i ∧ c.cpu.GPR[15] = bump i.val ∧
    c.cpu.GPR[14] = b.cpu.GPR[14] ∧ c.cpu.GPR[12] = b.cpu.GPR[12] ∧
    c.cpu.GPR[13] = b.cpu.GPR[13] :=
  ⟨(h.effect.keep 3 (by decide) (by decide)).trans bx,
    (h.effect.keep 15 (by decide) (by decide)).trans idx,
    h.effect.keep 14 (by decide) (by decide),h.effect.keep 12 (by decide) (by decide),
    h.effect.keep 13 (by decide) (by decide)⟩

end Cleaned

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
