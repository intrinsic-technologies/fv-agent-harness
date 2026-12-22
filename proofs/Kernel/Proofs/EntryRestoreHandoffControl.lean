import Kernel.Proofs.EntryRestoreRepScheduled
import Kernel.Proofs.BootContinuationPrefix
import Kernel.Proofs.MacLogJournal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {i k : Nat} {o : StepObs} {p : Addr} {v : UInt8}

namespace Rep.Wipe
variable {j : Wipe}

theorem Cursor.control (h : Cursor j i a) (pre : Live.Ready w e (normalized a)) :
    RunControl a := by
  refine ⟨fun _ => h.text,?_⟩
  unfold interruptFlag
  rw [← PrepNmi.clean_bit _ 9 (by decide)]
  exact pre.cpu.masked

theorem Checked.control (h : Checked w e sig j k a c o) : RunControl a := by
  cases h with
  | ordinary hit => exact hit.cur.control hit.ready
  | enter cur pre _ => exact cur.control pre
  | @leave _ l b _ _ _ _ _ _ trip =>
    refine ⟨?_,?_⟩
    · intro _
      have ip : a.cpu.RIP = 0x207290 := trip.trip.delivery.rip
      rw [ip]
      unfold inText
      decide
    · rw [trip.enter.cpu]
      exact RunNmi.enter_masked e (raiseSignal (sig l) b)

theorem Checked.runEdge (h : Checked w e sig j k a c o) : RunEdge w e sig k a c o :=
  .live h.tracked

theorem Checked.off_stack (h : Checked w e sig j k a c o) (ordinary : ¬ Resume.Delivered a c)
    (mem : (p,v) ∈ storesAt e (raiseSignal (sig k) a)) :
    ¬ awsInterruptProfile.nmiStack.contains p := h.offStack ordinary p v mem

end Rep.Wipe

end Kernel.Proofs.Direct.EntryRestore
