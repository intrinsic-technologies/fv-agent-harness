import Kernel.Proofs.EntryRestoreRepPrepStep
import Kernel.Proofs.PrepCertBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore.Rep.Prep
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.GrubBoot
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {j : BootFill} {i : Nat} {s : GrubBoot.State} {e : PlatformEnv}
  {hw : GrubBoot.Hardware}

theorem Cursor.move (h : Cursor j i s) (a : Option AsyncSignal)
    (ctx : PrepCert.Boundary e hw (PrepNmi.Normal s.cpu))
    (clear : (raiseCpuSignal a s.cpu).Current_Event ≠ .NMI_Event) :
    PrepPlan.Move e hw a s (post j i a s) := by
  have raised := ctx.raise a
  rw [← normalRaise] at raised
  exact h.moveArmed a ctx.code (raised.armed s.pci s.index clear)

theorem Cursor.boundary (h : Cursor j i s) (a : Option AsyncSignal)
    (ctx : PrepCert.Boundary e hw (PrepNmi.Normal s.cpu)) :
    PrepCert.Boundary e hw (PrepNmi.Normal (post j i a s).cpu) := by
  have frame := h.frameArea a
  have bound := j.range
  unfold BootFill.loc at bound
  apply (ctx.raise a).advance (normalFixed j i a s)
  · apply ctx.code.frame
    apply frame.mono
    intro p hp hit
    unfold imm inText inRO at hp
    unfold BootFill.area Window at hit
    omega
  · have eq : (raiseCpuSignal a (PrepNmi.Normal s.cpu)).external = s.cpu.external := by
      rcases a with _ | (_ | _) <;> rfl
    rw [eq]
    apply frame.mono
    intro p hp hit
    have sub := hp.area
    unfold BootPT.area at sub
    unfold BootFill.area Window at hit
    omega

end Kernel.Proofs.Direct.EntryRestore.Rep.Prep
