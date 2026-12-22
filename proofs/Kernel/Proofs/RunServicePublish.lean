import Kernel.Proofs.NicBarSlotPlan
import Kernel.Proofs.RunServiceCounters

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j h t : Nat} {m : Ram}
  {live : List RxCompletion} {c : RxCompletion}

theorem Words.slotResult (words : Words x.cpu.external h t)
    {next : Addr} {off : Nat} {src : BitVec 3}
    (out : NicBar.SlotResult w e sig next off src k x j y) :
    Words y.cpu.external h t := by
  obtain ⟨_,_,_,_,_,_,stable,_,issued⟩ := out.last
  have hw := issued.before.live.world
  apply words.frame
  intro p hp
  have input := counter_input hp
  exact (issued.frame p (NicBar.regionOutside hw p (.inl (.inr (.inr input))))).trans
    (stable p (Inputs.stable hw input))

end Kernel.Proofs.Direct.RunService
