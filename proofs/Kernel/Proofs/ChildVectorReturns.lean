import Kernel.Proofs.ProcessPipeCallReadFrame
import Kernel.Proofs.HighCertBook
import Kernel.Proofs.HighCopyWritePool

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildVector
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {j l : Nat}

theorem handlerReads {D : Addr → Prop} (hw : valid w)
    (path : Span e sig (SlotModel.HighCert.TrapSecure D (SlotModel.HighCopy.PoolLog w) w e sig) j a l c)
    (pages : Frame BootPT.area a.cpu.external c.cpu.external) (v : Fin 16) :
    Frame (UserState.Reads v) a.cpu.external c.cpu.external := by
  rintro q (slot | page | desc)
  · suffices f : Frame (c6iMetalLayout.slotRange v).contains a.cpu.external c.cpu.external from f q slot
    refine path.fold (fun _ z => Frame (c6iMetalLayout.slotRange v).contains a.cpu.external z.cpu.external)
      (.refl _) ?_
    intro _ _ _ _ prev _ step
    obtain ⟨r,retired,fr⟩ := RunService.cpu_frame (D := (c6iMetalLayout.slotRange v).contains)
      step.replays (by
        intro p byte store insideSlot
        have off := SlotModel.NanoTime.slot_outside hw v p insideSlot
        have log := step.journal store off.2 off.1.1
        exact (Nat.not_le_of_lt log.2) (UserState.slot_high (s := v) insideSlot).1)
    refine prev.trans (fr.trans (device_frame_on step.edge retired step.dma
      (SlotModel.SysTransition.trap_bar step) ?_))
    intro p hp nic
    exact RunSecurity.nic_outside_slot hw nic v hp
  · exact pages q page.1
  exact (SlotModel.HighCert.TrapSecure.tables path).fields q desc

end Kernel.Proofs.Direct.ChildVector
