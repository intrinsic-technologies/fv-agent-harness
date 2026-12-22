import Kernel.Proofs.ProcessSwitchFxRestore
import Kernel.Proofs.ProcessSwitchScalar

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open FxState
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k t : Nat} {a b c d x y z : PlatformState} {o obs : StepObs} {i : Fin 16}

omit [Kernel.Proofs.NetworkConfig] in
theorem Simd.refl (x : PlatformState) : Simd x x := ⟨fun _ => rfl,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Simd.trans (left : Simd x y) (right : Simd y z) : Simd x z :=
  ⟨fun g => (right.xmm g).trans (left.xmm g),right.mxcsr.trans left.mxcsr⟩

structure SavedSimd (i : Fin 16) (x : PlatformState) (m : Ram) : Prop where
  xmm : ∀ g : Fin 16, memLoad m (slot i + BitVec.ofNat 64 (160 + g.val*16)) 128 =
    (x.cpu.ZMM[g.val]'(by omega)).extractLsb' 0 128
  mxcsr : memLoad m (slot i + 24) 32 = x.cpu.MXCSR

theorem Simd.saved (h : Simd x a) (tick : SaveLive w e sig k a b o i) :
    SavedSimd i x b.cpu.external :=
  ⟨fun g => (liveXmm tick g).trans (h.xmm g),tick.image.trans h.mxcsr⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem SavedSimd.frame {m n : Ram} (h : SavedSimd i x m) (fr : Frame (Save.region i) m n) :
    SavedSimd i x n :=
  ⟨fun g => (fr.load (n := 128) (Save.region_part i (160 + g.val*16) 16 (by omega))).trans (h.xmm g),
    (fr.load (n := 32) (Save.region_part i 24 4 (by decide))).trans h.mxcsr⟩

theorem SavedSimd.restored (h : SavedSimd i x c.cpu.external) (ready : SlotModel.Ready w e c)
    (clear : ¬ Resume.Pending (raiseSignal (sig t) c)) (pc : c.cpu.RIP = 0x2074c0)
    (src : c.cpu.GPR[7] = slot i) (image : ValidSlot c.cpu.external i)
    (edge : Edge e sig t c d obs) : Simd x d := by
  obtain ⟨mx,lanes⟩ := liveRestoreSimd ready clear pc src image edge
  exact ⟨fun g => (lanes g).trans (h.xmm g),mx.trans h.mxcsr⟩

end Kernel.Proofs.Direct.ProcessSwitch
