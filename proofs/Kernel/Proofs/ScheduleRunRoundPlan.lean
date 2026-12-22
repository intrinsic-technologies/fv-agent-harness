import Kernel.Proofs.ScheduleRunRoundPass

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_workspace)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000

variable {x y z : View} {first n k : Nat} {v i : Fin 16} {bp : Addr}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b c : PlatformState}
  {m t : Ram}

theorem stateWord.frame (f : Frame Inputs m t) (v : Fin 16) : stateWord t v = stateWord m v :=
  f.load (n := 32) ((field_workspace v (off := 688) (n := 4) (by decide)).mono fun _ hp => .inl hp)

theorem RetryAt.matched (r : RetryAt first n bp y) (mt : Matches y z) : RetryAt first n bp z := by
  refine ⟨mt.pc.trans r.pc,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [mt.regs]
  exact r.bpAt
  exact r.base
  exact r.count
  exact r.state
  exact r.idx
  exact r.off

theorem RoundEnd.matched (p : RoundEnd first n bp y) (mt : Matches y z) :
    RoundEnd first n bp z := by
  rcases p with ⟨last,pc⟩ | ⟨lt,⟨blocked,retry⟩ | ⟨run,pc,idx⟩⟩
  · exact .inl ⟨last,mt.pc.trans pc⟩
  · exact .inr ⟨lt,.inl ⟨(stateWord.frame mt.mem _).trans blocked,retry.matched mt⟩⟩
  exact .inr ⟨lt,.inr ⟨(stateWord.frame mt.mem _).trans run,mt.pc.trans pc,
    by rw [mt.regs,idx]⟩⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
