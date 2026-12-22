import Kernel.Proofs.BootContinuationHigh
import Kernel.Proofs.HighCertSlotWitness

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b c d : PlatformState} {o r : StepObs} {x : View} {pc : Addr} {op : Form}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

namespace SlotModel.HighCert

theorem Trace.retain (h : Trace D J w e sig i b c o) (hm : restricted w b.cpu.external) :
    restricted w c.cpu.external := by
  cases h with
  | issue t =>
    obtain ⟨u,issued,svc⟩ := t.bus
    have hw := t.ready.world
    have raised : restricted w (raiseSignal (sig i) b).cpu.external := by
      rw [(raised_fields (sig i) b).2.2.2.2.1]
      exact hm
    have cpu : restricted w u.external.ram := by
      rw [issued.ram]
      apply raised.frame
      intro p hp
      exact BootPair.slotHighKeep hw raised issued.allowed p (fun hr => hp hr.1)
    exact cpu.frame (svc.frame.mono fun p hp hit =>
      (outside_bounds hw hp).2.2.2.1
        (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit))
  | enter _ _ pause => exact hm.frame (pause.enter.frame.mono fun _ hp => .inr (.inr hp))
  | leave _ _ pause => exact hm.frame (pause.leave.frame.mono fun _ hp => .inr (.inr hp))

end SlotModel.HighCert

end Kernel.Proofs.Direct
