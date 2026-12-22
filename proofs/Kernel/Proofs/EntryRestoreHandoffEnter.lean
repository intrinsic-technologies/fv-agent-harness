import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.EntryRestoreHandoffPC
import Kernel.Proofs.BootContinuationNic
import Kernel.Proofs.EntryRestoreHandoffControl

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore.Handoff
open X86 X86.Machine X86.Helpers X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.PageTable Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry Rep NicExec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c a : PlatformState} {i j k : Nat} {o : StepObs}

namespace EntryCheck
variable (h : EntryCheck w e sig k a c o)
include h

theorem tracked : Live.Tracked w e sig k a c o :=
  h.elim (fun q => q.1.tracked) Wipe.Checked.tracked

theorem modelReplay : BootPair.ModelReplay w e sig k a := by
  rcases h with q | wipe
  · exact q.1.modelReplay
  · exact wipe.modelReplay

theorem barFrame : Console.BarFrame e sig k a :=
  h.elim (fun q => Console.quiet_bar q.1)
    Wipe.Checked.barFrame

theorem replays : MacLog.Replays e (raiseSignal (sig k) a) :=
  h.elim (fun q => (RunMac.quiet q.1).replay)
    Wipe.Checked.replays

theorem ring : a.cpu.CPL = 0 :=
  h.elim (fun q => q.1.ring) Wipe.Checked.ring

theorem control : RunControl a := by
  rcases h with g | wipe
  · exact Console.ReportStep.control (dest := Kernel.Proofs.selectedDestination) (b₀ := a) (.inl g)
  · exact wipe.control

theorem off_stack {p : Addr} {v : UInt8} (ordinary : ¬ Resume.Delivered a c)
    (mem : (p,v) ∈ storesAt e (raiseSignal (sig k) a)) :
    ¬ awsInterruptProfile.nmiStack.contains p := by
  rcases h with g | wipe
  · exact Console.ReportStep.off_stack (dest := Kernel.Proofs.selectedDestination) (b₀ := a) (.inl g) ordinary mem
  · exact wipe.off_stack ordinary mem

end EntryCheck

theorem Entered.bp (h : Entered w e sig i b j c) : c.cpu.GPR[5] = b.cpu.GPR[5] :=
  h.keep 5 (by decide) (by decide)

end Kernel.Proofs.Direct.EntryRestore.Handoff
