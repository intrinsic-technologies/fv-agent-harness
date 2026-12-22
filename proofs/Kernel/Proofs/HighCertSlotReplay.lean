import Kernel.Proofs.HighCertSlotDma
import Kernel.Proofs.HighCertService
import Kernel.Proofs.SlotModelContext

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem Kernel.Proofs.Direct.SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

export Kernel.Proofs.Direct.HighCert (Footprint Uniform Served)

def Target (p : Addr) := Writable p ∨ (2^32 ≤ p.toNat ∧ p.toNat < 2^38)

structure Issued (J : Addr → UInt8 → Prop) (e : PlatformEnv) (b : PlatformState)
    (t : BusCpu) (eff : Effect) : Prop where
  uniform : Uniform e b t
  allowed : Allowed b.cpu.external eff.write
  recorded : Journal J eff.write
  raw : Realizes (input e b) t eff

omit [Kernel.Proofs.NetworkConfig] in
theorem Input.alternate [Bindings] {s : BusCpu} (h : Input s) (other : Uart.Bus)
    (fr : Frame Direct.Support s.external.ram other.ram) :
    Input {s with external := other} :=
  ⟨SlotModel.CpuInput.alternate h.toCpuInput other fr,
   h.root.frame (fr.mono fun _ hp => .inr (.inl hp.1)),
   h.tables.frame (fr.mono fun _ hp => .inr (.inl hp))⟩

slot_rule HighCert.Target.footprint
slot_rule HighCert.Allowed.frame
slot_rule HighCert.replay
slot_rule HighCert.Origin.issue
slot_rule HighCert.Issued.ram
slot_rule HighCert.Issued.frame
slot_rule HighCert.Issued.log
slot_rule HighCert.Issued.journal
slot_rule HighCert.Issued.poll
slot_rule HighCert.Issued.fixed

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState} {t : BusCpu}
variable {p : Addr} {o : StepObs} {eff : Effect} {J : Addr → UInt8 → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem Target.tables (h : Protected p) : ¬ Target p := by
  rintro ((hp|dma)|high)
  · exact Workspace.tables h hp
  · have hp := h.1
    unfold BootPT.area at hp
    unfold Direct.HighCert.Dma at dma
    omega
  · have hp := h.1
    unfold BootPT.area at hp
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Target.code (h : imm p) : ¬ Target p := by
  rintro ((hp|dma)|high)
  · exact Workspace.code h hp
  · unfold imm inText inRO at h
    unfold Direct.HighCert.Dma at dma
    omega
  · unfold imm inText inRO at h
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Target.descriptors (h : Descriptors.Area p) : ¬ Target p := by
  rintro ((hp|dma)|high)
  · exact Workspace.descriptors h hp
  · unfold Descriptors.Area at h
    unfold Direct.HighCert.Dma at dma
    omega
  · unfold Descriptors.Area at h
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Target.scratch (h : NmiFrameBytes awsInterruptProfile p) : ¬ Target p := by
  rintro ((hp|dma)|high)
  · exact Workspace.scratch h hp
  · rw [InterruptFrame.inside] at h
    unfold Direct.HighCert.Dma at dma
    omega
  · rw [InterruptFrame.inside] at h
    omega

structure Ready (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) : Prop
    extends SlotModel.Ready w e b where
  root : HighRoot b.cpu.external b.cpu.CR3
  aperture : FlowCert.DmaBacked b.cpu.external

theorem Ready.ofImage (h : SlotModel.Ready w e b) (image : UserState.Image b.cpu.external)
    (aperture : FlowCert.DmaBacked b.cpu.external) : Ready w e b :=
  ⟨h,HighRoot.ofImage image h.core.mapping,aperture⟩

theorem Ready.raise (h : Ready w e b) (x : Option AsyncSignal) : Ready w e (raiseSignal x b) := by
  refine ⟨h.toReady.raise x,?_,?_⟩
  · rcases x with _ | (_ | _) <;> exact h.root
  · rw [(raised_fields x b).2.2.2.2.1]
    exact h.aperture

theorem Ready.cpuInput (h : Ready w e b) (clear : ¬ Resume.Pending b) :
    letI : Bindings := bindAt e b
    Input (input e b) :=
  letI : Bindings := bindAt e b
  ⟨h.toReady.cpuInput clear,h.root,h.core.mapping.boot⟩

namespace Issued
variable (issue : Issued J e b t eff)
include issue

theorem service (h : Ready w e b) :
    Served w e b t (complete e b t).1 (complete e b t).2 := by
  have fr := issue.poll h.world h.bar
  obtain ⟨frame,tail,post⟩ := Service.precise_poll (e := e) (t := t) h.world h.precise fr
  obtain ⟨rd,wr⟩ := issue.raw.port.empty
  have priv : t.CPL = 0 := Eq.trans (congrArg (·.CPL) issue.raw.fixed) h.core.priv
  refine ⟨issue.uniform.1.retire,issue.uniform.1.safe h.core.rpl (.inl priv),
    issue.uniform.staging h.world h.dma h.bar issue.uniform.1.retire,issue.uniform.noMmio h.world,
    ⟨rd,wr,Service.precise_mmio_poll (t := t) h.precise fr⟩,?_,rfl,rfl,frame,post,tail⟩
  change t.external.writesRev.reverse = []
  rw [issue.raw.bus,(issue.allowed.log _).2]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem tables (hw : valid w) (svc : Served w e b t c o) :
    Frame Protected b.cpu.external c.cpu.external :=
  (issue.frame.mono fun _ => Target.tables).trans
    ((Nmi.liveRegion hw svc.frame).mono fun _ hp => .inl (.inr (.inl hp.1)))

omit [Kernel.Proofs.NetworkConfig] in
theorem descriptors (hw : valid w) (svc : Served w e b t c o) :
    Frame Descriptors.Area b.cpu.external c.cpu.external :=
  (issue.frame.mono fun _ => Target.descriptors).trans
    ((Nmi.liveRegion hw svc.frame).mono fun _ hp => .inr (.inl hp))

omit [Kernel.Proofs.NetworkConfig] in
theorem scratch (hw : valid w) (svc : Served w e b t c o) :
    Frame (NmiFrameBytes awsInterruptProfile) b.cpu.external c.cpu.external :=
  (issue.frame.mono fun _ => Target.scratch).trans
    ((Nmi.liveRegion hw svc.frame).mono fun _ hp => .inr (.inr hp))

omit [Kernel.Proofs.NetworkConfig] in
theorem kept (hw : valid w) (seg : Segments b) (svc : Served w e b t c o) :
    Kept b c ∧ Segments c :=
  ⟨Kept.ofFixed (issue.fixed svc) (issue.tables hw svc),
    seg.transfer (congrArg (·.CS) (issue.fixed svc)) (congrArg (·.SS) (issue.fixed svc))⟩

theorem ready (h : Ready w e b) (svc : Served w e b t c o) : Ready w e c := by
  have eq := issue.fixed svc
  have hf := issue.tables h.world svc
  have ev : c.cpu.Current_Event = b.cpu.Current_Event := congrArg (·.Current_Event) eq
  have fi : interruptFlag c.cpu = interruptFlag b.cpu :=
    extractLsb'_rflags_of_fixedPart eq 9 (by decide) (by decide) (by decide)
  refine ⟨⟨⟨h.world,Nmi.liveImmutable h.world (h.code.frame (issue.frame.mono fun _ => Target.code))
    svc.frame,Nmi.livePresent h.world ?_ svc.frame,?_,
    Eq.trans (congrArg (fun x => x.AET_EVENT_CTRL.ENABLE) eq) h.aet,
    fi.trans h.masked,Eq.trans (congrArg (fun x => x.Event_Blocked.NMI_BLOCKED) eq) h.free,
    Eq.trans (congrArg (·.VMX_Operation_Mode) eq) h.vmx,?_,
    h.tables.transfer (t := input e c) eq (issue.descriptors h.world svc),
    h.backed.frame (issue.scratch h.world svc),
    (extractLsb'_rflags_of_fixedPart eq 14 (by decide) (by decide) (by decide)).trans h.nt,
    (extractLsb'_rflags_of_fixedPart eq 17 (by decide) (by decide) (by decide)).trans h.vm,
    svc.precise,by rw [svc.cfg,h.dma],by rw [svc.cfg,h.bar]⟩,fun tick =>
    SlotModel.transfer (inst := mkStepBindings e.staticBindings tick) (t := input e c)
      (h.atTime tick) eq hf⟩,?_,svc.backed issue.uniform.1 ?_⟩
  · rw [issue.ram]
    exact eff.write.present h.present
  · exact executionReady_of_fixedPart h.run
      (congrArg (fun s => {s with Current_Event := Asynchronous_Event_Type.No_Event}) eq)
  · rw [ev]
    exact h.event
  · rw [show c.cpu.CR3 = b.cpu.CR3 from congrArg (·.CR3) eq]
    exact h.root.frame hf
  · intro p hp
    rw [issue.ram,issue.allowed.support]
    exact h.aperture p hp
end Issued

end Kernel.Proofs.Direct.SlotModel.HighCert
