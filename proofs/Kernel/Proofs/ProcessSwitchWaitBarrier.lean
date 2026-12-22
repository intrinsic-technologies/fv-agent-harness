import Kernel.Proofs.ProcessSwitchWaitRow
import Kernel.Proofs.ProcessSwitchLastRetry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold (ParkHandler ParkReturn)
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (IssuedCall procWord)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessRun (field lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 570000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j k l n : Nat} {i v : Fin 16} {ip : Addr}

theorem LastRetry.wait (last : LastRetry w e sig b j i ip 24 l)
    (opts : (traceWith e sig b j).cpu.GPR[2] = 0)
    (user : (traceWith e sig b l).cpu.CPL = 3) (v : Fin 16) :
    ∃ k, j < k ∧ k < l ∧ ¬ LiveTarget (traceWith e sig b k).cpu.external i v
      (traceWith e sig b j).cpu.GPR[7] := by
  obtain ⟨u,ret,idle,first,n,flag,k,x,t,a,jk,kt,tl,same,saved,h,_,success⟩ := last
  subst i
  refine ⟨k,jk,by omega,?_⟩
  intro live
  rw [h.entry.facts.actual] at live
  have target := live.retry h
  obtain ⟨_,_,dx,_,_,di,_⟩ := SysTransition.saved_arguments (traceWith e sig b j).cpu ip
  have pid := (saved.words 9 (by decide)).read
  have options := (saved.words 11 (by decide)).read
  rw [saved.issue.origin.regs] at pid options
  have arg : (view a).regs[6] = (traceWith e sig b j).cpu.GPR[7] :=
    h.atHandler.first.trans (pid.trans di)
  have opt : (view a).regs[1] = 0 := h.atHandler.third.trans (options.trans (dx.trans opts))
  have nr : procWord (roundSlot first n) x.cpu.external 14 = 24 := saved.words.result.read
  rw [← arg] at target
  obtain ⟨_,pos,plan⟩ := target.park h nr opt
  obtain ⟨r,y,early,rl,_,_,out,block,_⟩ := byUser plan
    (fun tick => tick.1.1.1.1.priv.1) h.facts.actual h.facts.covered (Nat.le_of_lt tl) user
  exact success (by omega) rl out block

theorem waitMiss (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 24)
    (opts : (traceWith e sig b j).cpu.GPR[2] = 0)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (calls : CallsKeep w e sig b i (SavedIssue w e sig b j i ip 24 2) j l)
    (v : Fin 16) :
    ∃ k, j ≤ k ∧ k < l ∧ ¬ LiveTarget (traceWith e sig b k).cpu.external i v
      (traceWith e sig b j).cpu.GPR[7] := by
  have user := next.stop.1
  rw [(ProcessBoundary.replay entry.here.boot).state cov] at user
  by_cases target : LiveTarget (traceWith e sig b j).cpu.external i v (traceWith e sig b j).cpu.GPR[7]
  · obtain ⟨m,d,jm,ml,park,held⟩ := (waitCut entry call nr next.order user).2 ⟨opts,v,target⟩
    rw [nr] at held
    obtain ⟨k,jk,kl,no⟩ := (held.lastRetry park jm ml cov next calls).wait opts user v
    exact ⟨k,Nat.le_of_lt jk,kl,no⟩
  exact ⟨j,Nat.le_refl _,next.order,target⟩

theorem waitBarrier (boot : Booted pin w e b)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (call : ProcessView.Call pin (Kernel.Spec.Execution.traceWith e sig b) i j)
    (nr : ProcessView.nr (Kernel.Spec.Execution.traceWith e sig b) j = 24)
    (opts : (Kernel.Spec.Execution.traceWith e sig b j).cpu.GPR[2] = 0)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (calls : ∀ addr, CallsKeep w e sig b i (SavedIssue w e sig b j i addr 24 2) j l)
    (v : Fin 16) :
    let s := Kernel.Spec.Execution.traceWith e sig b
    ∃ k, j ≤ k ∧ k < l ∧ ¬ (Transport.live lm (s k) v ∧
      field (s k) v 696 = field (s k) i lm.procPidOff ∧
      (field (s k) v lm.procPidOff).toNat = (s j).cpu.GPR[7].toNat) := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  have lt := next.order
  have src := sim.state (cov.mono (Nat.le_of_lt lt))
  obtain ⟨entry,n,addr,issued⟩ := ProcessBoundary.issued boot (cov.mono lt) call
  unfold ProcessView.nr at nr
  rw [src] at nr opts
  have number : regRax (traceWith e sig b j).cpu = 24 := BitVec.eq_of_toNat_eq (by
    change (traceWith e sig b j).cpu.GPR[0].toNat = _
    rw [nr]
    rfl)
  obtain ⟨k,jk,kl,no⟩ := waitMiss entry issued number opts cov next (calls addr) v
  refine ⟨k,jk,kl,?_⟩
  rw [sim.state (cov.mono (Nat.le_of_lt kl)),src]
  rintro ⟨live,ppid,pid⟩
  exact no (LiveTarget.atCut boot (sim.covered.mp (cov.mono (Nat.le_of_lt kl)))
    ⟨j,jk,entry.src.user.cpu.ready.slot.user.cpl⟩ rfl live ppid pid)

end Kernel.Proofs.Direct.ProcessSwitch
