import Kernel.Proofs.ScheduleRunRetryReload
import Kernel.Proofs.ScheduleRunRoundStop

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {x : View} {first n : Nat} {ret : Addr} {idle : Bool}

def retryIndex (first n : Nat) (m : Ram) :=
  if stateWord m (roundSlot first n) = 1 then n else n+1

def retryTailCost (first n : Nat) (m : Ram) :=
  if stateWord m (roundSlot first n) = 1 then 3
  else 6 + roundCost first m (16-(n+1)) (n+1)

theorem retry_resume (lt : n < 16) (h : Rechecked idle first n ret 0x2085f0 x) :
    Cert (retryTailCost first n x.ram) x (fun y =>
      Tried idle first (retryIndex first n x.ram) ret y ∧ y.ram = x.ram) := by
  unfold retryIndex retryTailCost
  by_cases run : stateWord x.ram (roundSlot first n) = 1
  · rw [ite_eq_left run,ite_eq_left run]
    apply (scan_runnable h.pc h.state h.idx run).weaken
    rintro y ⟨ip,bx,sp,mem⟩
    refine ⟨⟨n,Nat.le_refl _,fun j lo hi => by omega,?_,sp.trans h.sp,by rw [mem]; exact h.stack⟩,mem⟩
    exact .inr ⟨lt,.inr ⟨by rw [mem]; exact run,ip,bx⟩⟩
  rw [ite_eq_right run,ite_eq_right run]
  apply Cert.bind (scan_advance lt h.pc h.base h.count h.state run)
  intro y step
  have next : InScan idle first (n+1) ret y :=
    ⟨step.cursor,step.sp.trans h.sp,step.bp.trans h.bp,by rw [step.ram]; exact h.stack⟩
  rw [← step.ram]
  exact test_rest next (by omega)

end Kernel.Proofs.Direct.SlotModel.Schedule

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
registry_journal SlotModel.Schedule.retry_resume
end Kernel.Proofs.Registry.PC.Journal
