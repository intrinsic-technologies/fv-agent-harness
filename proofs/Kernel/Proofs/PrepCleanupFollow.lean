import Kernel.Proofs.RegistryPCJournal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Registry.PC.Journal (kept kept_input)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def TrapCursor (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧ Kept b c ∧
    DataKept b c ∧ Trap.Caches b c ∧ ∃ x, Registry.PC.Journal.Cert n x Q ∧ Trap.Matches x (view c)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c d : PlatformState} {o r : StepObs} {x : View} {Q : View → Prop} {z : Bool}

omit [Kernel.Proofs.NetworkConfig] in
theorem trapIssueFrame {P : Addr → Prop} {t : BusCpu} {eff : Effect}
    (h : Trap.Issued e (raiseSignal (sig k) a) t eff) (hw : valid w)
    (svc : Nmi.LiveServiced w e (raiseSignal (sig k) a) t c o)
    (inputs : ∀ p, P p → Inputs p)
    (safe : ∀ p v, (p,v) ∈ eff.write.journal → ¬ P p) :
    Frame P a.cpu.external c.cpu.external := by
  have mem := h.ram
  rw [(raised_fields (sig k) a).2.2.2.2.1] at mem
  have tail := svc.frame
  rw [mem] at tail
  exact (SysTransition.journalFrame _ safe).trans
    (tail.mono fun p hp => (Inputs.stable hw (inputs p hp)).2)

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup
