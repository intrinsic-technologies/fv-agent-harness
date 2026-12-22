import Kernel.Proofs.FlowCertTransportEarlyColdRecords
import Kernel.Proofs.FlowCertTransportEarlyColdCaller
import Kernel.Proofs.FlowCertTransportEarlyColdLaunch
import Kernel.Proofs.RoleLoaderJournalPublish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.Cold
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open LoaderBoundary
open LoaderBoundary.Direction (Marked)
open EntryRestore.Handoff (StringReady)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

open RoleLoader
early_guard_full Kernel.Proofs.Direct.RoleLoader.Journal.run_to_pid
early_guard_full Kernel.Proofs.Direct.RoleLoader.Journal.run_after_pid

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c model : PlatformState} {x : View} {i j k n m : Nat}
  {Q R : View → Prop} {S : Resume.Post}

theorem proc_init_boot {w : InitialWorld} {r : Role} {a x : View}
    (call : InitCall w r a x) (layout : UserMap.LayoutWords x.ram)
    (code : Immutable x.ram) (loading : Registry.Loading r.slot.val x.ram) :
    LowGuard 6279 x (Initialized w r x) := by
  refine (LowGuard.ofDirect (Local.Kernel.Proofs.Direct.RoleLoader.Journal.run_to_pid call)).bind (k := 2601) ?_
  rintro u ⟨ip,y,cl,eq,mem⟩
  refine (allocate ip).bind (k := 2598) fun v pid => ?_
  exact LowGuard.ofDirect
    (Local.Kernel.Proofs.Direct.RoleLoader.Journal.run_after_pid call layout code loading cl eq mem pid)

variable {reg : Regs}

theorem prepare_role (r : Role) (pc : x.pc = r.start)
    (sp : x.regs[4] = 0x123ffd0) (d : RoleData w r.slot.val x.ram) :
    LowGuard 6330 x (fun y => Validating w r x y ∧ RoleData w (r.slot.val+1) y.ram) := by
  have proof : LowGuard 6330 x (Validating w r x) := by
    refine (begin_role r pc sp (d.images r)).bind (k := 6299) fun t call => ?_
    obtain ⟨layout,code,rows⟩ := call.inputs d.layout d.code d.rows
    refine (proc_init_boot call layout code rows).bind (k := 20) fun _ init => ?_
    exact invoke_validating init call (d.images r)
  exact (LowGuard.present proof d.present).weaken fun _ h => ⟨h.1,h.1.data d h.2⟩

theorem launchValidateCold (hb : Booted pin w e a) (start : Registry.LoaderStart w a b.cpu.external)
    (h : HighCert.Ready w e b) (pc : b.cpu.RIP = 0x208f12) (sp : b.cpu.GPR[4] = 0x123fe90)
    (saved : NicExec.Saved reg b.cpu.external) (bp : reg[5] = 0x123fff0)
    (mem : Registry.BootMemory b.cpu.external) (fs : FsRun.BootState w b.cpu.external)
    (strings : EntryRestore.Handoff.StringReady b) :
    Resume.PlanCost e sig (Early.Kept (ColdEvidence.controlled w e sig)) 6341 i b
      (fun _ c => Arrival w e b (ServiceValidate w a (view b)) c) := by
  refine appendCost (m := 6330) (launchCold hb start h pc sp saved bp strings) ?_
  intro k u y linked ready launched mt fr
  have d := launched.data h.cpu.code mem fs (mt.backed linked.present).direct
  have init := prepare_role .service launched.pc launched.sp d
  exact low hb.2.1 linked ready (init.weaken fun _ post => ⟨y,launched,post⟩) mt fr

end Kernel.Proofs.Direct.NetRun.Early.Cold
