import Kernel.Proofs.ProcessParentOccupied
import Kernel.Proofs.UserCopyOccupied

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard.Occupied
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.ProcessRun (entryAddr lm)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.Orphan (scanCost frame_live active_state)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied
  (throughKernel throughTrap KernelResult TrapResult KernelTick TrapTick SafeKernelTick SafeTrapTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a : PlatformState} {i : Fin 16} {code : BitVec 32}

theorem followKernelSafe (handler : KernelHandler w e sig) (h : Ready w e a) (seg : KernelState a)
    (pc : a.cpu.RIP = 0x200ff7) (bx : a.cpu.GPR[3] = entryAddr i)
    (st : a.cpu.GPR[14] = code.setWidth 64) (alive : Transport.live lm a i) :
    Resume.PlanCost e sig (WithNoEntry (SafeKernelTick w e sig)) (2 + (scanCost i 16 a.cpu.external + 5)) k a
      (KernelResult w e a i code) := by
  have active := active_state ((frame_live (c := a) (.refl _) i).mp alive)
  have cert := orphanScan (x := view a) (i := i) (code := code) pc bx st active.1 active.2
  have plan : Resume.PlanCost e sig (WithNoEntry (KernelTick w e sig)) (2 + (scanCost i 16 a.cpu.external + 5)) k a
      (KernelResult w e a i code) := followKernel handler h seg cert (.refl _)
  have short := throughKernel (k := k) handler h seg pc bx
  exact (short.protect (code := code) alive plan (fun hit => hit.1.scanTick)
    (fun hit => hit.1.action.kept) (fun out => out.roles)).map
    fun _ _ _ _ _ hit => ⟨⟨hit.1.1,hit.2⟩,hit.1.2⟩

theorem followTrapSafe (handler : Trap.Handler w e sig) (h : Ready w e a)
    (back : UserRun.TrapBacked a.cpu.external) (seg : Trap.Segments a)
    (pc : a.cpu.RIP = 0x200ff7) (bx : a.cpu.GPR[3] = entryAddr i)
    (st : a.cpu.GPR[14] = code.setWidth 64) (alive : Transport.live lm a i) :
    Resume.PlanCost e sig (WithNoEntry (SafeTrapTick w e sig)) (2 + (scanCost i 16 a.cpu.external + 5)) k a
      (TrapResult w e a i code) := by
  have active := active_state ((frame_live (c := a) (.refl _) i).mp alive)
  have cert := orphanScan (x := view a) (i := i) (code := code) pc bx st active.1 active.2
  have plan : Resume.PlanCost e sig (WithNoEntry (TrapTick w e sig)) (2 + (scanCost i 16 a.cpu.external + 5)) k a
      (TrapResult w e a i code) := followTrap handler h back seg cert (.refl _)
  have short := throughTrap (k := k) handler h back seg pc bx
  exact (short.protect (code := code) alive plan (fun hit => hit.1.scanTick)
    (fun hit => hit.1.action.kept) (fun out => out.roles)).map
    fun _ _ _ _ _ hit => ⟨⟨hit.1.1,hit.2⟩,hit.1.2⟩

end Kernel.Proofs.Direct.CopyGuard.Occupied
