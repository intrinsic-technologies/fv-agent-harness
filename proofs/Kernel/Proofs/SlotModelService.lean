import Kernel.Proofs.SlotModelWrites
import Kernel.Proofs.SlotModelReuse
import Kernel.Proofs.LiveCertificateReady

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState} {o : StepObs}
variable {t : BusCpu} {eff : Effect}

theorem Support.workspace {p} (h : Workspace p) : Support p :=
  .inr (.inr h.input)

slot_rule Realizes.replay

theorem liveService (hw : valid w) (pre : Service.Precise w b)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : b.nic.cfg.mmioBase = w.nicMmioBase)
    (step : InterruptReplay.Uniform e b t) (cs : b.cpu.CS.selector.extractLsb' 0 2 = 0)
    (priv : t.CPL = 0 ∨ t.CPL = 3)
    (keep : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) b.cpu.external t.external.ram)
    (uart : t.external.writesRev = [])
    (log : NoPort b.cpu.traceEventsRev t.traceEventsRev) :
    Nmi.LiveServiced w e b t (complete e b t).1 (complete e b t).2 := by
  obtain ⟨frame,tail,post⟩ := Service.precise (e := e) (t := t) hw pre keep
  obtain ⟨rd,wr⟩ := log.empty
  have mmio := Service.precise_mmio (e := e) (t := t) hw pre keep
  exact ⟨step.1.retire,step.1.safe cs priv,step.privateOfConfig hw dma bar step.1.retire,
    step.noMmio hw,⟨rd,wr,mmio⟩,congrArg List.reverse uart,rfl,rfl,rfl,rfl,rfl,frame,post,tail⟩

structure Issued (e : PlatformEnv) (b : PlatformState) (t : BusCpu) (eff : Effect) : Prop where
  uniform : InterruptReplay.Uniform e b t
  allowed : Allowed eff.write
  raw : Realizes (input e b) t eff

namespace Issued

variable (issue : Issued e b t eff)
include issue

theorem ram : t.external.ram = eff.write.ram b.cpu.external := by
  rw [issue.raw.bus,Write.projection]
  rfl

theorem frame : Frame (fun p => ¬ Workspace p) b.cpu.external t.external.ram := by
  rw [issue.ram]
  exact issue.allowed.keep _

theorem log : storesAt e b = eff.write.journal := by
  rw [issue.uniform.1.stores,issue.raw.bus,(issue.allowed.log _).1]
  change (eff.write.journal.reverse ++ []).reverse = _
  simp

theorem service (hw : valid w) (pre : Service.Precise w b)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : b.nic.cfg.mmioBase = w.nicMmioBase)
    (cs : b.cpu.CS.selector.extractLsb' 0 2 = 0) (priv : b.cpu.CPL = 0) :
    Nmi.LiveServiced w e b t (complete e b t).1 (complete e b t).2 := by
  have post : t.CPL = 0 := Eq.trans (congrArg (·.CPL) issue.raw.fixed) priv
  refine liveService hw pre dma bar issue.uniform cs (.inl post)
    (issue.frame.mono fun _ => Workspace.device hw) ?_ issue.raw.port
  rw [issue.raw.bus,(issue.allowed.log _).2]
  rfl

theorem result (hw : valid w) (svc : Nmi.LiveServiced w e b t c o) :
    Matches (eff.apply (view b)) (view c) := by
  refine ⟨Eq.trans (congrArg (·.RIP) svc.cpu) issue.raw.pc,
    Eq.trans (congrArg (·.GPR) svc.cpu) issue.raw.regs,
    Eq.trans (congrArg (·.RFLAGS) svc.cpu) issue.raw.flags,?_⟩
  change Frame Inputs (eff.write.ram b.cpu.external) c.cpu.external
  rw [← issue.ram]
  exact svc.frame.mono fun _ hp => (Inputs.stable hw hp).2

theorem fixed (svc : Nmi.LiveServiced w e b t c o) : fixedPart c.cpu = fixedPart b.cpu := by
  rw [svc.cpu]
  exact issue.raw.fixed

theorem tables (hw : valid w) (svc : Nmi.LiveServiced w e b t c o) :
    Frame Protected b.cpu.external c.cpu.external :=
  (issue.frame.mono fun _ => Workspace.tables).trans
    ((svc.region hw).mono fun _ hp => .inl (.inr (.inl hp.1)))

theorem descriptors (hw : valid w) (svc : Nmi.LiveServiced w e b t c o) :
    Frame Descriptors.Area b.cpu.external c.cpu.external :=
  (issue.frame.mono fun _ => Workspace.descriptors).trans
    ((svc.region hw).mono fun _ hp => .inr (.inl hp))

theorem scratch (hw : valid w) (svc : Nmi.LiveServiced w e b t c o) :
    Frame (NmiFrameBytes awsInterruptProfile) b.cpu.external c.cpu.external :=
  (issue.frame.mono fun _ => Workspace.scratch).trans
    ((svc.region hw).mono fun _ hp => .inr (.inr hp))

end Issued

end Kernel.Proofs.Direct.SlotModel
