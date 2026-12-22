import Kernel.Proofs.RegistryPCMxRule
import Kernel.Proofs.RegistryActive
import Kernel.Proofs.RegistryPCJournalRestore
import Kernel.Proofs.RegistryPCJournalPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Execution Kernel.Spec.PageTable Direct Direct.Schedule.UserReturn
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

registry_mx SlotModel.Schedule.initial_return

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {online : Bool}
  {b a : PlatformState} {i : Nat} {ip sp : Addr}

theorem Scheduled.restoreLogged (h : Scheduled w e sig b online i a)
    (handler : SlotModel.KernelHandler w e sig)
    (pc : a.cpu.RIP = 0x201fc1) (r12 : a.cpu.GPR[12] = SlotModel.Schedule.stride 0)
    (tf : a.cpu.GPR[3] = Schedule.stackTF) (rsp : a.cpu.GPR[4] = 0x123ff20)
    (rd : memLoad a.cpu.external 0x123ff48 64 = 0x2071e4)
    (ctx : RoleLoader.Context a.cpu.external 0 ip sp) (ipLow : ip.toNat < 2^47)
    (spLow : sp.toNat < 2^47) (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 0)
    (cur : memLoad a.cpu.external 0x20d1f0 32 = 0) :
    Resume.PlanCost e sig (PC.Journal.Step w e sig) 156 i a
      (fun j c => Scheduled w e sig b online j c ∧ SlotModel.Kept a c ∧
        SlotModel.DataKept a c ∧ c.cpu.MXCSR = a.cpu.MXCSR ∧ c.cpu.RIP = 0x2071c6 ∧ c.cpu.GPR[0] = 0 ∧
        c.cpu.CR3 = c6iMetalLayout.slotPml4 0 ∧ memLoad c.cpu.external 0x20d1f0 32 = 0 ∧
        AtReturn (input e c) ip sp (SysTransition.sanitize 2) ∧
        ∃ y z, SlotModel.Schedule.Restored 0 0x2071e4 (view a) y ∧
          SlotModel.Schedule.Popped (SlotModel.Schedule.flagsRam y.ram) z ∧ Matches z (view c)) := by
  have cert := PC.Journal.Checked.SlotModel.Schedule.initial_return (x := view a) pc r12 tf rsp rd ctx ipLow spLow
  have plan := PC.Journal.follow (i := i) handler h.ready h.kernel cert (.refl _)
  apply plan.history.weaken
  rintro j c ⟨path,_,ready,kernel,keep,data,mx,z,⟨y,r,p,stack,zero⟩,mt⟩
  have hf : Frame schedulerBytes a.cpu.external c.cpu.external :=
    (scheduler_return r p).trans (mt.mem.mono fun _ => scheduler_inputs)
  have current : Inside schedulerBytes 0x20d1f0 4 :=
    ⟨by decide,by decide,fun _ lo hi => .inr (.inr (.inr ⟨lo,hi⟩))⟩
  have ax : c.cpu.GPR[0] = 0 := (congrArg (·[0]) mt.regs).trans zero
  have sp' : c.cpu.GPR[4] = 0x123ffd8 := (congrArg (·[4]) mt.regs).trans p.sp
  exact ⟨h.block (path.map fun _ _ _ _ _ t => t.1.kernel) ready kernel hf,keep,data,mx,mt.pc.trans p.pc,ax,keep.root.trans root,
    (hf.load (n := 32) current).trans cur,
    AtReturn.of_slot ready kernel.segments kernel.data (stack.frame mt.mem) sp' ipLow,
    y,z,r,p,mt⟩

end Kernel.Proofs.Registry
