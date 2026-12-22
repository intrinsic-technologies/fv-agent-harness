import Kernel.Proofs.AssemblySliceCostReload
import Kernel.Proofs.UserMapRunMatched
import Kernel.Proofs.UserFaultCleanupPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserMap.CheckedUnmap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
open SlotModel
open SlotModel.FaultDispatch (ControlledCleanup followTrap)
open Assembly.Slice (CheckedTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i k : Nat} {model b c : PlatformState} {o : StepObs} {x : View} {s : Fin 16} {bp ret : Addr}

theorem reload (he : EnvValid c6iMetalLayout e) (ready : SlotModel.Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (mt : Trap.Matches x (view b)) (pc : x.pc = 0x2074ec)
    (arg : x.regs[7] = c6iMetalLayout.slotPml4 s) (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s)
    (sp : Inside Direct.Inputs x.regs[4] 8) (rd : memLoad x.ram x.regs[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (Step w e sig model) 2 i b
      (fun _ c => SlotModel.Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧ Trap.Caches b c ∧
        ∃ y, Schedule.Back x ret y ∧ Trap.Matches y (view c)) := by
  refine (once (i := i) (model := model) he ready back seg mt pc arg root).bind (m := 1) ?_
  rintro k a ⟨ha,ba,sa,ka,da,ca,ma⟩
  have last := Schedule.ret_block (x := {x with pc := 0x2074ef}) Schedule.ip2074ef rfl sp rd low
  have run := followTrap (k := k) (sig := sig) he ha ba sa (.ofSlot last) ma
  refine (run.map (Q := Step w e sig model) (fun _ _ _ _ _ p => trap p.1 p.2)).weaken ?_
  rintro _ c ⟨hc,bc,sc,kc,dc,cc,y,post,mc⟩
  exact ⟨hc,bc,sc,ka.trans kc,da.trans dc,ca.trans cc,y,
    ⟨post.pc,post.sp,post.keep,post.ram⟩,mc⟩

end Kernel.Proofs.Direct.UserMap.CheckedUnmap

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserMap (UnmapCaller current unmapCost active_cost active_root ReloadEvent ReturnedUnmap)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
variable {model b : PlatformState} {x : View} {s i : Fin 16} {bp ret : Addr}

end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserMap (cr3Addr current_iff)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {model b c : PlatformState} {s i : Fin 16} {a : Addr} {y : View}

def CheckedCleanup (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) : Check := fun k b c o =>
  CleanupStep w e sig k b c o ∧ Assembly.Slice.CheckedTick w e sig model k b c o

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
