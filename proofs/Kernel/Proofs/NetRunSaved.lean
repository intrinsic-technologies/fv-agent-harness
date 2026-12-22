import Kernel.Proofs.SysTransitionFirst
import Kernel.Proofs.SysTransitionTrace
import Kernel.Proofs.ScheduleRunSave

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Denial
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.Schedule (procTF)
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c boot : PlatformState} {i u : Fin 16} {j k t : Nat} {m n : Ram}
  {x y : View} {ret : Addr} {s : TraceStates}

def Saved (i : Fin 16) (m : Ram) : Prop :=
  memLoad m (procTF i + 112) 64 = denied

theorem Saved.atSchedule (a : DeniedAtSchedule i y) : Saved i y.ram :=
  a.value.read

theorem Saved.next (h : Saved i m)
    (eq : memLoad n (procTF i + 112) 64 = memLoad m (procTF i + 112) 64) :
    Saved i n := eq.trans h

theorem Saved.frame (h : Saved i m) (fr : Frame (Window (procTF i + 112).toNat 8) m n) :
    Saved i n := by
  have area := rax_inside i
  rw [rax_field] at area
  exact h.next (fr.load ⟨area.1,area.2.1,fun _ l r => ⟨l,r⟩⟩)

theorem Saved.other (h : Saved i x.ram) (call : Direct.Schedule.Saved u x y)
    (ne : u ≠ i) : Saved i y.ram := h.next (call.other_rax ne)

theorem Saved.restore (h : Saved i x.ram) (resume : Schedule.Restored u ret x y) :
    Saved i y.ram := h.next (resume.preserved_rax i)

end Kernel.Proofs.Direct.SlotModel.NetRun.Denial
