import Kernel.Proofs.ProcessSwitchBlocked
import Kernel.Proofs.ProcessSwitchReadyPeers
import Kernel.Proofs.ProcessSwitchReplied

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.SysTransition (IssuedCall)
open Assembly.Slice (PeerFrame)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k l j : Nat} {i : Fin 16} {ip result : Addr}

theorem blockedCut
    (cut : PeerCut w e sig b (SavedIssue w e sig b j i ip result 2) k l)
    (lo : j ≤ k) (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (stop : ProcessView.User (traceWith e sig b) l i) :
    Woken w e sig b j i ip result l ∨
      PeerVisit e sig b (SavedIssue w e sig b j i ip result 2) k l := by
  obtain ⟨t,y,kt,tl,held,u,ret,facts,approach⟩ := cut
  suffices ∃ d a, k < d ∧ d ≤ l ∧ SavedIssue w e sig b j i ip result 2 a ∧
      ScanEnd w e sig b u ret d a by
    obtain ⟨d,a,kd,dl,old,hit⟩ := this
    rcases old.blockedVisit hit (by omega) dl cov next stop with done | ⟨p,dp,pl,user,same⟩
    · exact .inl done
    exact .inr ⟨p,by omega,pl,user,same⟩
  rcases approach with scan | ⟨v,run,pick⟩
  · obtain ⟨d,z,td,dl,_,hit,fr⟩ := scan.byUser facts.actual facts.covered tl stop.1
    exact ⟨d,z,by omega,dl,held.held (ParkOutside.peer fr i).held,hit⟩
  exact ⟨t,y,kt,tl,held,.inr (.inr ⟨v,facts,run,pick⟩)⟩

theorem SavedIssue.blockedComplete (s : SavedIssue w e sig b j i ip result 2 x)
    (p : ParkedCaller w e sig b i k x) (lo : j < k) (hi : k ≤ l)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (calls : CallsKeep w e sig b i (SavedIssue w e sig b j i ip result 2) j l) :
    Woken w e sig b j i ip result l := by
  have boot := p.scan.boot
  have sim := ProcessBoundary.replay (sig := sig) boot
  have stop := next.stop
  unfold ProcessView.User at stop
  rw [sim.state cov] at stop
  have first : PeerCut w e sig b (SavedIssue w e sig b j i ip result 2) j l :=
    ⟨k,x,lo,hi,s,approachParked p⟩
  rcases blockedCut first (Nat.le_refl _) cov next stop with done | ⟨d,jd,dl,user,old⟩
  · exact done
  have away : ∀ t, d ≤ t → t < l → ¬ ProcessView.User (traceWith e sig b) t i := by
    intro t dt tl
    have miss := next.away t (by omega) tl
    unfold ProcessView.User at miss
    rw [sim.state (cov.mono (Nat.le_of_lt tl))] at miss
    exact miss
  refine peerVisits boot (sim.covered.mp cov) dl user stop away old
    (fun h src path ne => (h.peerUser src path ne).1) ?_
  rintro t v dt tl ne ⟨entry,route⟩ pending
  apply blockedCut _ (by omega) cov next stop
  rcases route with ⟨_,_,call⟩ | trap
  · exact calls (by omega) tl ne entry call pending
  exact faultCut (retainedIssue (.inr rfl)) entry trap ne pending tl stop.1

theorem Woken.registers (h : Woken w e sig b j i ip result l)
    (boot : Booted pin w e b) :
    let s := Kernel.Spec.Execution.traceWith e sig b
    ProcessView.Registers s j l ∧ FetchClear (s l) ∧
      ∃ r, j < r ∧ r < l ∧ (s r).cpu.GPR[0] ≠ kBlock ∧
        (s l).cpu.GPR[0] = (s r).cpu.GPR[0] ∧ ProcessView.Unchanged i (s r) (s l) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,r,_,_,jk,kt,tr,rl,_,_,_,_,out,ans,land,frames,clear⟩ := h
  have sim := ProcessBoundary.replay (sig := sig) boot
  have cov := sim.covered.mpr land.covered
  have lower := Nat.le_of_lt rl
  obtain ⟨regs,rax,_⟩ := land.registers sim (by omega)
  have reads := frames.reads i
  rw [← out.facts.actual] at reads
  refine ⟨regs,?_,r,by omega,rl,?_,?_,land.unchanged sim lower reads⟩
  · rw [sim.state cov,land.actual]
    exact clear
  · rw [sim.state (cov.mono lower),out.facts.actual]
    exact ans
  rw [sim.state (cov.mono lower),out.facts.actual]
  exact rax

end Kernel.Proofs.Direct.ProcessSwitch
