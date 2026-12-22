import Kernel.Proofs.UserMapRunReload
import Kernel.Proofs.SlotModelTrapLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b c : PlatformState} {x : View} {s : Fin 16}

theorem trap_reload_step (ready : SlotModel.Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (mt : SlotModel.Trap.Matches x (view b))
    (pc : x.pc = 0x2074ec) (arg : x.regs[7] = c6iMetalLayout.slotPml4 s)
    (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s)
    (clear : ¬ Resume.Pending (raiseSignal (sig i) b)) :
    ∃ c o, Edge e sig i b c o ∧ ReloadChecked w e sig i b c o ∧
      SlotModel.Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧
      SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧
      c.cpu.CS = b.cpu.CS ∧ c.cpu.SS = b.cpu.SS ∧
      SlotModel.Trap.Matches {x with pc := 0x2074ef} (view c) ∧ Resume.Carries sig i b c := by
  let z := raiseSignal (sig i) b
  have hz : SlotModel.Ready w e z := ready.raise _
  have mz : SlotModel.Trap.Matches x (view z) := by
    unfold z
    rw [view_raise]
    exact mt
  have ipZ : z.cpu.RIP = 0x2074ec := mz.pc.trans pc
  have argZ : z.cpu.GPR[7] = c6iMetalLayout.slotPml4 s := (congrArg (·[7]) mz.regs).trans arg
  have rootZ := (SlotModel.Kept.raise b (sig i)).root.trans root
  have issue := reload_issue hz clear ipZ argZ rootZ
  have replay : BootPair.ModelReplay w e sig i b :=
    BootPair.ModelReplay.switchRoot (i := some s) hz.world
      ⟨hz.cpuInput clear,ipZ,hz.vmx,argZ,reload_installed hz rootZ⟩
  obtain ⟨c,o,edge,tracked,_,res,carry,svc⟩ :=
    SlotModel.retire (sig := sig) (i := i) ready.toBoundary issue hz.core.rpl hz.core.priv
  have hc := issue.ready hz svc
  have eq := issue.fixed svc
  have keep := (SlotModel.Kept.raise b (sig i)).trans
    (SlotModel.Kept.ofFixed eq (issue.tables hz.world svc))
  have dc := (SlotModel.DataKept.raise b (sig i)).trans (SlotModel.DataKept.fixed eq)
  have cs : z.cpu.CS = b.cpu.CS ∧ z.cpu.SS = b.cpu.SS := by
    unfold z
    rcases sig i with _ | (_ | _) <;> exact ⟨rfl,rfl⟩
  have ram : (Schedule.switched e z (some s)).external.ram = b.cpu.external :=
    issue.ram.trans (raised_fields (sig i) b).2.2.2.2.1
  have frame : Frame SlotModel.Trap.Inputs b.cpu.external c.cpu.external := by
    rw [← ram]
    exact svc.frame.mono fun _ hp => (SlotModel.Trap.Inputs.stable hz.world hp).2
  have present : SlotModel.Trap.Present c.cpu.external := by
    intro p hp
    rw [frame p hp]
    exact SlotModel.Trap.Present.ofTrap ready.present back p hp
  exact ⟨c,o,edge,⟨tracked,⟨ready.core.priv,hc.core.priv⟩,keep.root,
    .realizes issue.uniform.1 issue.raw,replay⟩,hc,present.trap,keep,dc,
    Eq.trans (congrArg (·.CS) eq) cs.1,Eq.trans (congrArg (·.SS) eq) cs.2,
    ⟨res.pc,res.regs.trans mz.regs,res.flags.trans mz.flags,mt.mem.trans frame⟩,carry⟩

end Kernel.Proofs.Direct.UserMap
