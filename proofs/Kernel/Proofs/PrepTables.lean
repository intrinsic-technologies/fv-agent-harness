import Kernel.Proofs.PrepTablesMove
import Kernel.Proofs.PrepCertBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepTables

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Execution
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {e : PlatformEnv} {hw : GrubBoot.Hardware} {s : Cpu}

theorem Op.boundary (op : Op) (h : PrepCert.Boundary e hw s) :
    PrepCert.Boundary e hw (op.after s) := by
  have code : Immutable (op.after s).external := by
    cases op
    · exact h.code
    · exact busy_immutable (s := s) h.code
    · exact h.code
    · exact h.code
  have core : ∀ p k, PrepRam.Core (GrubBoot.bindings e hw p k) (op.after s) := by
    intro p k
    cases op
    · exact lgdt_core (h.atTime p k)
    · exact ltr_core (h.atTime p k)
    · exact lldt_core (h.atTime p k)
    · exact lidt_core (h.atTime p k)
  have q := h.run
  cases op <;>
    exact ⟨code,core,⟨rfl,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,
      q.busLock,q.tf,q.rf,q.repeatClear,q.msr⟩,h.aet,h.masked,h.free,h.vmx,h.event⟩

variable {w : InitialWorld} {l : GrubBoot.Loader} {orig : Ram}

theorem Op.ordinary (op : Op) {s : GrubBoot.State} (he : EnvValid c6iMetalLayout e)
    (pc : s.cpu.RIP = op.pc) (h : PrepCert.Boundary e hw s.cpu)
    (ctx : PrepNmi.Context true s.cpu) (safe : PrepPlan.Safe w l orig s)
    (guard : op.Guard s.cpu) (a : Option AsyncSignal)
    (clear : (raiseCpuSignal a s.cpu).Current_Event ≠ .NMI_Event) :
    PrepPlan.Move e hw a s (op.next s a) ∧ PrepPlan.Safe w l orig (op.next s a) ∧
      PrepCert.Boundary e hw (op.next s a).cpu := by
  have raised := h.raise a
  obtain ⟨move,post⟩ := op.retire he pc h.code ctx safe guard a (raised.armed s.pci s.index clear)
  exact ⟨move,post,op.boundary raised⟩

end Kernel.Proofs.Direct.PrepTables
