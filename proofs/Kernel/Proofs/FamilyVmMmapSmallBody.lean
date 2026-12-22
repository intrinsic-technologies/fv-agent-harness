import Kernel.Proofs.FamilyVmMmapSmallLoopJournal

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserAlloc (cursor4K cursor4K_nat)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin)
open Kernel.Proofs.Direct.Schedule (cell procTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {t : TraceStates} {j k : Nat} {ip : Addr} {b : PlatformState} {u : View}

theorem SmallExit.matches {z : View} {d : PlatformState} (h : SmallExit u z) (mt : Matches z (view d)) :
    SmallExit u (view d) :=
  ⟨by rw [mt.pc]; exact h.pc,by rw [mt.regs]; exact h.sp,by rw [mt.regs]; exact h.value⟩

theorem frameSymm {P : Addr → Prop} {m n : Ram} (f : Frame P m n) : Frame P n m :=
  fun p hp => (f p hp).symm

structure FixedFits (x : View) (i stop : Nat) : Prop where
  len : x.regs[6] ≠ 0
  anon : x.regs[10].setWidth 32 &&& 0x20#32 ≠ 0
  fixed : fixedOf x.regs[10] ≠ 0
  low : x.regs[7] >>> 33 = 0
  al : x.regs[7] <<< 52 = 0
  inside : ¬ (0xfffffffefc110000#64 + x.regs[7]).toNat < (0xfffffffffe110000#64 : Addr).toNat
  fits : ¬ (0x102000000#64 - x.regs[7] + 0x1ef0000#64).toNat < x.regs[6].toNat
  va : x.regs[7] = cursor4K i
  finish : Direct.UserAlloc.pageUp x.regs[6] + x.regs[7] = cursor4K stop
  lt : i < stop
  hs : stop ≤ 16384

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
