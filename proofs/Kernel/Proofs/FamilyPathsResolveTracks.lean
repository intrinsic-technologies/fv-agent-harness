import Kernel.Proofs.FamilyPathsStringSlot
import Kernel.Proofs.FamilyPathsVisitTicks

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open StackCopy (PhysKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {k j : Nat} {o : StepObs} {s ret : Addr} {i : Fin 16}
  {x y : View} {p : Addr}

theorem copyEntryS (pc : x.pc = 0x203f10) (sp : x.regs[4] = s+184) (st : Stack s) :
    CopyTrackS w 17 x (Called x s) :=
  StackCopy.UserCopy.Str.entryTameS pc sp st fun _ h hs => PhysKeep.stack_off hs h

theorem copyBodyS (call : Called x s y) (st : Stack s) (target : memLoad x.ram (s+184) 64 = ret)
    (caller : x.regs[7] = proc lm i) (buf : Buffer x.regs[2])
    (layout : Direct.UserMap.LayoutWords x.ram) (tree : UserState.Tree x.ram i)
    (back : UserRun.SlotBacked x.ram i) (slot : i ≠ 0) :
    ∃ n, 0 < n ∧ CopyTrackS w n y (Copied x s ret) :=
  StackCopy.UserCopy.Str.copiedTameS call st target caller buf layout tree back
    (fun _ => slot) (fun _ h hs => PhysKeep.stack_off hs h) (pathOff buf)

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
