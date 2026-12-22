import Kernel.Proofs.NanoTimeFresh
import Kernel.Proofs.ColdGuardRngSession

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.Schedule (procTF procTF_nat procTF_inside cell stackTF procAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {u : Fin 16} {ip value : Addr} {x y z : View} {s : TraceStates} {j k : Nat}
variable {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState} {m n : Ram}

structure ClockBase (e : PlatformEnv) (sig : SignalSchedule) (model : PlatformState)
    (k : Nat) (m : Ram) : Prop where
  sample : Direct.Clock.Timestamp e sig model k
  boot : Direct.NanoTime.boot m = e.clock.sample k
  epoch : Direct.NanoTime.Sys.epoch m = e.bootEpochSec.toBitVec
  rate : Direct.NanoTime.mhz m = 2900

theorem ClockBase.ofSession (h : ColdGuard.Session e sig model k m) :
    ClockBase e sig model k m := ⟨h.sample,h.boot,h.epoch,h.mhz⟩

def clockBytes (p : Addr) : Prop := Window 0x20d200 8 p ∨ Window 0x629968 16 p

theorem ClockBase.frame (h : ClockBase e sig model k m) (fr : Frame clockBytes m n) :
    ClockBase e sig model k n := by
  refine ⟨h.sample,(fr.load (n := 64) ?_).trans h.boot,
    (fr.load (n := 64) ?_).trans h.epoch,(fr.load (n := 64) ?_).trans h.rate⟩
  all_goals
    refine ⟨by decide,by decide,?_⟩
    intro p a b
    simp only [BitVec.reduceToNat] at a b
    unfold clockBytes Window
    omega

structure Resumed (s : TraceStates) (j : Nat) (u : Fin 16) (ip value : Addr) (z : View) : Prop where
  pc : z.pc = 0x200cae
  sp : z.regs[4] = 0x123ff20
  bx : z.regs[3] = stackTF
  r14 : z.regs[14] = procAddr u
  r15 : z.regs[15] = Schedule.stride u
  ax : z.regs[0] = value
  ret : memLoad z.ram 0x123ff48 64 = 0x2070b2
  words : ∀ l, l < 22 → WordAt z.ram (cell (procTF u) l)
    (SysTransition.trapWord (Direct.SysTransition.savedRegs (s j).cpu ip) l)
  guards : Frame SysTransition.GuardBytes (s j).cpu.external z.ram

theorem intact_clock : ∀ p, clockBytes p → intact 0x123fed8 p := by
  intro p hp
  refine ⟨ColdGuard.SessionByte.inputs ?_,?_⟩
  · unfold clockBytes Window at hp
    unfold ColdGuard.SessionByte Window
    omega
  · change ¬ Window 0x123fe80 152 p
    unfold clockBytes Window at hp
    unfold Window
    omega

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
