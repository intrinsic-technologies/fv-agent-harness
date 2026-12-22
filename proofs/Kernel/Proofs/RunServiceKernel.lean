import Kernel.Proofs.DmaRunSpan
import Kernel.Proofs.RunServiceUser
import Kernel.Proofs.RunServiceFollow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j h t n : Nat} {z : View} {Q : View → Prop}
  {live : List RxCompletion} {c : RxCompletion} {m : Ram}

theorem SlotRun.resident (out : SlotRun w e sig k x Q j y) (a : Resident e sig b h k x)
    (counters : ∀ v, Q v → Frame CounterBytes x.cpu.external v.ram)
    (down : ∀ v, Q v → Tx.nicOffline KernelLinkMap.pinned x → ramReadU32 v.ram MacLog.flag = 0) :
    Resident e sig b h j y := by
  obtain ⟨v,q,mt⟩ := out.result
  apply a.through (out.path.map fun _ _ _ _ _ chk => chk.preserves)
  · exact (counters v q).trans (mt.mem.mono fun _ hp => counter_input hp)
  · intro off
    exact (MacLog.flag_frame fun i => mt.mem _ (.inl (.inl (MacLog.flag_bss i)))).trans
      (down v q off)

structure KernelRun (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (x : PlatformState) (Q : View → Prop) (j : Nat) (y : PlatformState) : Prop
    extends SlotRun w e sig k x Q j y where
  kernel : SlotModel.KernelState y
  data : SlotModel.DataKept x y
  steps : Span e sig (SlotModel.KernelChecked w e sig) k x j y

end Kernel.Proofs.Direct.RunService
