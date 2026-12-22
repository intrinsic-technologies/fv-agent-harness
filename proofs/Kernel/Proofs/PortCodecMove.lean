import Kernel.Proofs.PortCodec
import Kernel.Proofs.PrepPlanStep

namespace Kernel.Proofs.Direct.PortCodec
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.GrubBoot
set_option autoImplicit false

variable {e : PlatformEnv} {h : Hardware} {a : Option AsyncSignal}
  {s : GrubBoot.State} {t : X86.State Ram} {p : Pci}
  {port : UInt16} {width : Nat} {value : UInt32}

theorem moveRead (active : terminal s = false)
    (cpu : letI := bindings e h s.pci s.index
           X86.Machine.step (raiseCpuSignal a s.cpu) = some (.next t))
    (trace : t.traceEventsRev = ("platform.io_read",encodePortPayload port width value) ::
      (raiseCpuSignal a s.cpu).traceEventsRev)
    (pci : transaction h s.pci [⟨port,width,value⟩] [] = some p) :
    PrepPlan.Move e h a s {cpu := t, pci := p, index := s.index + 1} := by
  apply PrepPlan.Move.next active cpu
  obtain ⟨r,w⟩ := read s.cpu.traceEventsRev port width value
  rw [trace, PrepPlan.raised_trace, r, w]
  exact pci

theorem moveWrite (active : terminal s = false)
    (cpu : letI := bindings e h s.pci s.index
           X86.Machine.step (raiseCpuSignal a s.cpu) = some (.next t))
    (trace : t.traceEventsRev = ("platform.io_write",encodePortPayload port width value) ::
      (raiseCpuSignal a s.cpu).traceEventsRev)
    (pci : transaction h s.pci [] [⟨port,width,value⟩] = some p) :
    PrepPlan.Move e h a s {cpu := t, pci := p, index := s.index + 1} := by
  apply PrepPlan.Move.next active cpu
  obtain ⟨r,w⟩ := write s.cpu.traceEventsRev port width value
  rw [trace, PrepPlan.raised_trace, r, w]
  exact pci

end Kernel.Proofs.Direct.PortCodec
