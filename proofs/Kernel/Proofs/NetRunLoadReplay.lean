import Kernel.Proofs.NetRunLoad
import Kernel.Proofs.FlowCertPhase
import Kernel.Proofs.HighCertSlotReplay
import Kernel.Proofs.NicAdminLoadReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule NicAdmin.LoadSite.replay

namespace NicAdmin
open Kernel.Proofs.Direct.FlowCert
variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState} {o : StepObs}
  {t : BusCpu} {op : Form} {eff : Effect}

theorem loadBoundary (issue : Direct.NicAdmin.LoadIssue e b t eff) (h : Boundary w e b)
    (svc : Nmi.LiveServiced w e b t c o) : Boundary w e c := by
  have eq := issue.fixed svc
  have region := svc.region h.world
  rw [issue.ram] at region
  have ev : c.cpu.Current_Event = b.cpu.Current_Event := congrArg (·.Current_Event) eq
  have fi : interruptFlag c.cpu = interruptFlag b.cpu :=
    extractLsb'_rflags_of_fixedPart eq 9 (by decide) (by decide) (by decide)
  refine ⟨h.world,svc.immutable h.world ?_,svc.present h.world ?_,?_,
    Eq.trans (congrArg (fun x => x.AET_EVENT_CTRL.ENABLE) eq) h.aet,
    fi.trans h.masked,Eq.trans (congrArg (fun x => x.Event_Blocked.NMI_BLOCKED) eq) h.free,
    Eq.trans (congrArg (·.VMX_Operation_Mode) eq) h.vmx,?_,
    h.tables.transfer (t := input e c) eq (region.mono fun _ hp => .inr (.inl hp)),
    h.backed.frame (region.mono fun _ hp => .inr (.inr hp)),
    (extractLsb'_rflags_of_fixedPart eq 14 (by decide) (by decide) (by decide)).trans h.nt,
    (extractLsb'_rflags_of_fixedPart eq 17 (by decide) (by decide) (by decide)).trans h.vm,
    svc.precise,svc.dma h.dma,svc.bar h.bar⟩
  · rw [issue.ram]
    exact h.code
  · rw [issue.ram]
    exact h.present
  · exact executionReady_of_fixedPart h.run
      (congrArg (fun s => {s with Current_Event := Asynchronous_Event_Type.No_Event}) eq)
  · rw [ev]
    exact h.event

theorem loadReady (issue : Direct.NicAdmin.LoadIssue e b t eff) (h : HighCert.Ready w e b)
    (seg : Segments b) (svc : Nmi.LiveServiced w e b t c o) :
    HighCert.Ready w e c ∧ Segments c ∧ Kept b c := by
  have eq := issue.fixed svc
  have region := svc.region h.world
  rw [issue.ram] at region
  have hf : Frame Protected b.cpu.external c.cpu.external :=
    region.mono fun _ hp => .inl (.inr (.inl hp.1))
  have kept := Kept.ofFixed eq hf
  refine ⟨⟨⟨loadBoundary issue h.toBoundary svc,fun tick =>
    SlotModel.transfer (inst := mkStepBindings e.staticBindings tick) (t := input e c)
      (h.atTime tick) eq hf⟩,?_,backedAfter svc issue.step ?_⟩,
    seg.transfer (congrArg (·.CS) eq) (congrArg (·.SS) eq),kept⟩
  · rw [kept.root]
    exact h.root.frame hf
  · rw [issue.ram]
    exact h.aperture

end NicAdmin
end Kernel.Proofs.Direct.SlotModel
