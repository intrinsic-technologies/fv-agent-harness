import Kernel.Proofs.ScheduleRunFx
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open FxState
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure SavedReturn (i : Fin 16) (x : View) (ret : Addr) (mx : BitVec 32) (y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = x.regs[4] + 8
  keep : KeepsRegs [4] x.regs y.regs
  frame : Frame (OutsideSave i) x.ram y.ram
  image : memLoad y.ram (slot i + 24) 32 = mx

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {i : Fin 16} {x y : View} {ret : Addr} {mx : BitVec 32}

theorem SavedReturn.valid (h : SavedReturn i x ret mx y) (ok : ValidMXCSR mx) :
    ValidSlot y.ram i := by
  unfold ValidSlot
  rw [h.image]
  exact ok

theorem savedStack (i : Fin 16) {a : Addr} (lo : 0x1220000 ≤ a.toNat)
    (hi : a.toNat + 8 ≤ 0x1240000) : Inside (OutsideSave i) a 8 := by
  refine ⟨by omega,by omega,fun p l u => ⟨.inr (.inl (.inr ⟨by omega,by omega⟩)),?_⟩⟩
  intro hit
  have := Save.region_bounds i hit
  omega

end Kernel.Proofs.Direct.Schedule
