import Kernel.Proofs.ProcessSwitchServiceNetClock
import Kernel.Proofs.ProcessSwitchServiceNetRandom
import Kernel.Proofs.ProcessSwitchServiceNetSend
import Kernel.Proofs.ProcessSwitchServiceNetRxReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.NetRow (RxResident rxCallCutOfEntry rxAnswerBytes)
open Assembly.Slice (AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.structureInstances false

theorem netServiceFront {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {i n : Nat} {ip : Addr} {j : Nat} {x : Addr}
    (entry : PhysicalEntry LiveQueueVisits w e sig b i 0)
    (call : IssuedCall w e sig b i 0 n ip)
    (num : ProcessView.nr (traceWith e sig b) i ∈ [32,33,34,35])
    (ij : i < j) (cov : CoveredPrefix e sig b (j+1))
    (reg : (c6iMetalLayout.slotRange 0).contains x)
    (out : ¬ ProcessView.output (traceWith e sig b i) 0 x)
    (diff : PhysicalMemory.read (traceWith e sig b (j+1)).cpu.external x ≠
      PhysicalMemory.read (traceWith e sig b j).cpu.external x) :
    ∃ m a, i < m ∧ m ≤ j ∧ Approach w e sig b m a ∧
      SlotModel.Schedule.stateWord a.cpu.external 0 = 1 := by
  have close (plan : ∃ cost, Resume.PlanCost e sig
      (fun _ u v _ => peek v.cpu.external x = peek u.cpu.external x)
      cost (i+1) (traceWith e sig b (i+1)) (AnswerStop w e sig b i 0)) :
      ∃ m a, i < m ∧ m ≤ j ∧ Approach w e sig b m a ∧
        SlotModel.Schedule.stateWord a.cpu.external 0 = 1 := by
    obtain ⟨_,path⟩ := plan
    obtain ⟨m,a,lo,hi,_,_,ready⟩ := ServiceNet.beforeChange ij cov diff path fun step => step
    exact ⟨m,a,by omega,hi,approachAnswer ready,ready.runnable⟩
  simp only [ProcessView.nr,List.mem_cons,List.not_mem_nil,or_false] at num
  unfold ProcessView.output at out
  rcases num with h | h | h | h
  · rw [h] at out
    exact close (SlotModel.ClockRow.clockBeforeChange (handlerEntry entry) call
      (BitVec.eq_of_toNat_eq h) reg out)
  · rw [h] at out
    exact close (SlotModel.RandomRow.randomBeforeChange (handlerEntry entry) call
      (BitVec.eq_of_toNat_eq h) reg out)
  · exact ServiceNet.send entry call (BitVec.eq_of_toNat_eq h) ij cov reg diff
  rw [h] at out
  have o := call.start.origin
  have svc := (o.roles.active_service o.entered.2.1 o.runnable o.current).1
  have ent := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry entry
  have queue := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.queue entry
  have res : RxResident e sig b i (traceWith e sig b i) := by
    intro up
    obtain ⟨_,head,_,managed⟩ := queue.1 up
    exact ⟨head,managed.toMarked.toBetween.toResident⟩
  exact close (rxAnswerBytes (handlerEntry entry) call svc (BitVec.eq_of_toNat_eq h)
    (rxCallCutOfEntry ent call res) reg out)

end Kernel.Proofs.Direct.ProcessSwitch
