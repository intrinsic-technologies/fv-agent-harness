import Kernel.Proofs.ProcessSwitchServiceScan
import Kernel.Proofs.ProcessSwitchServiceRetry
import Kernel.Proofs.SysTransitionBlocked

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (RetryWords retryFields)
open RunGuardCold (ParkOutside)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {p : Addr} {i j r : Nat} {s : TraceStates}

private theorem retrySlot (hit : Transport.blockedRetry FsRun.lm pin s r) :
    (s r).cpu.CPL = 0 ∧ Transport.active (s r) 0 ∧ Transport.live ProcessRun.lm (s r) 0 := by
  obtain ⟨_,_,_,_,lo,_,_,_,_,_,_,path⟩ := hit
  obtain ⟨priv,active,blocked,_⟩ := path r lo (Nat.le_refl _)
  exact ⟨priv,active,.inr blocked⟩

private theorem retryAt (hit : Transport.blockedRetry FsRun.lm pin s r)
    (start : ProcessView.User s i 0) (away : ProcessView.Away s 0 i (j+1))
    (ir : i < r) (rj : r ≤ j) :
    RetryWords 0 (s i) (s r).cpu.external ∧ ProcessView.nr s i ∈ [0,1,2,3,30] := by
  obtain ⟨_,q,d,qd,dr,call,_,_,_,nr,pending,path⟩ := hit
  have eq : q = i := by
    rcases Nat.lt_trichotomy q i with lt | same | gt
    · exact (pending i lt (Nat.le_of_lt ir) start.1 start.2).elim
    · exact same
    exact (away q gt (by omega) ⟨call.1,call.2.1⟩).elim
  subst q
  exact ⟨retryFields.mpr (path r dr (Nat.le_refl _)).2.2.2,nr⟩

theorem ServiceChange.blocked (d : ServiceChange e sig b i j p)
    (start : ProcessView.User (traceWith e sig b) i 0)
    (away : ProcessView.Away (traceWith e sig b) 0 i (j+1))
    (ij : i < j)
    (allowed : ProcessView.nr (traceWith e sig b) i ∈ [0,1,25,32,33,34,35])
    (retry : NetRun.ServiceRetry e sig b j) : False := by
  obtain ⟨w,u,ret,idle,first,n,flag,k,x,t,a,h,zero,kind,tj,seen⟩ := retry
  have inside : ServiceInterval (traceWith e sig b) t j :=
    fun r tr rj => retrySlot (seen r tr rj)
  have it : i < t := by
    apply Nat.lt_of_not_ge
    intro early
    have bad := (inside i early (Nat.le_of_lt ij)).1
    rw [start.1] at bad
    contradiction
  obtain ⟨words,nr⟩ := retryAt (seen t (Nat.le_refl _) tj) start away it tj
  have num : ProcessView.nr (traceWith e sig b) i ∈ [0,1] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at nr allowed ⊢
    omega
  rw [h.facts.actual] at words
  have fr : Frame ParkOutside x.cpu.external a.cpu.external :=
    h.outside.mono fun _ hp => ParkOutside.dispatch idle hp
  have orig : RetryWords 0 (traceWith e sig b i) x.cpu.external :=
    words.frame fun q hp => (serviceFields (ParkOutside.peer fr 0) q hp).symm
  have state := h.entry.blocked
  rw [zero] at state
  have old : ServicePending (traceWith e sig b i) x := .inr ⟨state,orig,num⟩
  rcases kind with prior | poll
  · obtain ⟨l,c,tl,lj,next,again⟩ := d.retry h prior old tj
    exact d.scan again next lj (inside.tail (Nat.le_of_lt tl))
  rw [zero,orig.ax] at poll
  change (regRax (traceWith e sig b i).cpu).toNat ∈ [0,1] at num
  rw [poll] at num
  exact (by decide : ¬ (30 : Addr).toNat ∈ [0,1]) num

end Kernel.Proofs.Direct.ProcessSwitch
