import Kernel.Proofs.LoaderBoundaryColdLaunch
import Kernel.Proofs.LoaderBoundaryColdHigh
import Kernel.Proofs.RoleLoaderJournalInit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions RoleLoader
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {a b : PlatformState} {x : View} {reg : Regs}

theorem Direction.prepare_role (r : Role) (pc : x.pc = r.start)
    (sp : x.regs[4] = 0x123ffd0) (d : RoleData w r.slot.val x.ram) :
    Direction.LowGuard 6330 x (fun y => Validating w r x y ∧ RoleData w (r.slot.val+1) y.ram) := by
  have proof : Direction.LowGuard 6330 x (Validating w r x) := by
    refine (Direction.begin_role r pc sp (d.images r)).bind (k := 6299) fun t call => ?_
    obtain ⟨layout,code,rows⟩ := call.inputs d.layout d.code d.rows
    refine (Journal.proc_init_boot call layout code rows).bind (k := 20) fun _ init => ?_
    exact Direction.invoke_validating init call (d.images r)
  exact (Direction.LowGuard.present proof d.present).weaken fun _ h => ⟨h.1,h.1.data d h.2⟩

theorem launchValidateCold (hb : Booted pin w e a) (start : Registry.LoaderStart w a b.cpu.external)
    (h : HighCert.Ready w e b) (pc : b.cpu.RIP = 0x208f12) (sp : b.cpu.GPR[4] = 0x123fe90)
    (saved : NicExec.Saved reg b.cpu.external) (bp : reg[5] = 0x123fff0)
    (mem : Registry.BootMemory b.cpu.external) (fs : FsRun.BootState w b.cpu.external)
    (strings : EntryRestore.Handoff.StringReady b) :
    Resume.PlanCost e sig (ColdEvidence.controlled w e sig) 6341 i b
      (fun _ c => Arrival w e b (ServiceValidate w a (view b)) c) := by
  refine ColdEvidence.appendCost (m := 6330) (launchCold hb start h pc sp saved bp strings) ?_
  intro k u y linked ready launched mt fr
  have d := launched.data h.cpu.code mem fs (mt.backed linked.present).direct
  have init := Direction.prepare_role .service launched.pc launched.sp d
  exact ColdEvidence.low hb.2.1 linked ready (init.weaken fun _ post => ⟨y,launched,post⟩) mt fr

end Kernel.Proofs.Direct.LoaderBoundary
