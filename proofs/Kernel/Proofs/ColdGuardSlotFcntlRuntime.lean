import Kernel.Proofs.ColdGuardSlotFcntlChannels
import Kernel.Proofs.ColdGuardSlotFcntlPlan
import Kernel.Proofs.FsRunTables

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRun (lm Balanced Ends)
open Kernel.Proofs.Direct.FsRecovery (descriptor_nat descriptor_reads reference_count reference_nat)

open Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution
open Kernel.Proofs.Direct.FsRun (RuntimeTables)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {x y z : View} {p : Fin 16} {ret : Addr} {r : Ram} {a : Action}

theorem Updates.runtime (u : Updates x p ret r a) (old : RuntimeTables w x.ram) :
    RuntimeTables w r :=
  ⟨u.boot old.balanced old.files old.boot,old.dir.metadata u.metadata,
    u.tables old.balanced old.files,u.balanced old.balanced,u.ends old.balanced old.ends⟩

theorem Scheduled.runtime (h : Scheduled x p ret z) (old : RuntimeTables w x.ram) :
    RuntimeTables w z.ram := h.toUpdates.runtime old

theorem Caller.actual (c : Caller x p ret) (mt : Matches x y) : Caller y p ret := by
  refine ⟨by rw [mt.regs,c.arg],by rw [mt.regs]; exact c.stack,c.low,?_⟩
  rw [mt.regs]
  exact (mt.mem.load c.stack.top).trans c.word

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
