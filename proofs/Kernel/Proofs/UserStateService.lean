import Kernel.Proofs.UserStateRegion

namespace Kernel.Proofs.Direct.UserState
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Spec.Execution

variable {s : Fin 16} {m n : Ram} {u : Uart.Bus} {t : BusCpu} {a : Addr} {width : Nat}
variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState} {o : StepObs}

theorem Protected.walk (h : Image m) (hf : Frame Protected m n) (s : Fin 16) (va : Nat) :
    walkUserVa n (c6iMetalLayout.slotPml4 s) va = walkUserVa m (c6iMetalLayout.slotPml4 s) va := by
  have f : Frame (c6iMetalLayout.slotTables s).contains m n :=
    hf.mono fun _ hp => .inl (PageReads.slot hp).1
  unfold walkUserVa
  exact (h.slots s).holds.walk_frame f _ _ _ _

theorem service_frame (hw : valid w) (run : Kernel.Proofs.Checked.Platform.step e b = .next c o)
    (ret : retiredMemory e b = some m) (cfg : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : b.nic.cfg.mmioBase = w.nicMmioBase) : Frame Protected m c.cpu.external :=
  device_frame_on run ret cfg bar fun _ hp => hp.off_nic hw

end Kernel.Proofs.Direct.UserState
