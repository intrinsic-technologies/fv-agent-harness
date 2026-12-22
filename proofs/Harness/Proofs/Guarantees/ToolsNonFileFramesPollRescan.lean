import Kernel.Proofs.PipeRetryPeers
import Kernel.Proofs.ProcessSwitchRescan

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (roundSlot Rechecked retryWrite)
open SlotModel.SysTransition (procWord)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 540000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y : PlatformState} {i : Fin 16} {j k l m n q t first r : Nat}
  {ip result ret : Addr} {idle flag : Bool} {u : Option (Fin 16)}

variable [Kernel.Proofs.NetworkConfig]

theorem Waiting.pollRescan (old : Waiting w e sig b j (roundSlot first n) ip result 2 q x)
    (h : ParkHandler w e sig b u ret idle first n flag k x t a)
    (prev : ParkPrefix first n x.cpu.external)
    (out : ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
      t a m r y)
    (block : y.cpu.GPR[0] = kBlock)
    (le : r ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ d c, r < d ∧ d ≤ l ∧ ScanEnd w e sig b u ret d c ∧
      Waiting w e sig b j (roundSlot first n) ip result 2 r c := by
  have advance : ParkTraceCosted (roundSlot first n) w e sig (fun d c =>
      ParkFacts w e sig b u ret false d c ∧
      Rechecked idle first n ret 0x2085f0 (view c) ∧
      Frames (roundSlot first n) y c ∧
      Waiting w e sig b j (roundSlot first n) ip result 2 r c) r y := by
    have plan := (h.restoreTrace prev out).map (Q := ParkAdvanceTick (roundSlot first n) w e sig)
      fun _ _ _ _ _ step => .inl ⟨u,step⟩
    refine parkTraceAfter plan (by split <;> decide) ?_
    rintro _ z ⟨path,_,restore,facts,_,_,_⟩
    have kept := Frames.scan (w := w) h.facts.boot.1 path
      (restore.frame.mono fun _ hp => ParkOutside.retry idle hp) (roundSlot first n)
    have s := old.saved.retry h out restore
    refine ⟨_,(s.checkWakeTrace facts restore.cursor restore.pc restore.sp).weaken ?_⟩
    rintro d c ⟨after,hit,fr,post⟩
    have all := kept.trans fr
    have no : ¬ retryWrite z.cpu.external (roundSlot first n) z.cpu.GPR[0] :=
      fun yes => yes.2 (restore.result.trans block)
    rw [ite_eq_right no] at post
    refine ⟨after,hit,all,post.2,?_⟩
    rw [out.facts.actual]
    exact all.reads _
  obtain ⟨_,pos,plan⟩ := advance
  obtain ⟨d,c,lo,hi,_,_,facts,hit,keep,waiting⟩ := byUser plan
    (fun tick => (tick.checks (b := b) h.facts.boot.1).2.priv)
    out.facts.actual out.facts.covered le user
  have scan := scanAgain facts h.entry.lt (beforeRescan h prev out keep) hit
  obtain ⟨p,z,lower,upper,path,last,fr⟩ := scan.byUser facts.actual facts.covered hi user
  exact ⟨p,z,by omega,upper,last,waiting.scan h.facts.boot.1 path fr⟩

theorem Waiting.pollPeer (wait : Waiting w e sig b j i ip result 2 q x)
    (entry : ParkEntry w e sig b u ret idle first n flag k x)
    (prev : ParkPrefix first n x.cpu.external) (ne : i ≠ roundSlot first n)
    (kl : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ d c, k < d ∧ d ≤ l ∧ Waiting w e sig b j i ip result 2 q c ∧
      ScanEnd w e sig b u ret d c := by
  obtain ⟨t,a,m,r,y,dt,tr,rl,h,out,_,read⟩ := retryPeerByUser entry kl user
  obtain ⟨_,pos,plan⟩ := advancePeers h prev out
  obtain ⟨z,f,lo,hi,_,_,facts,hit,prior,kept,other⟩ := byUser plan
    (fun step => (step.checks (b := b) h.facts.boot.1).2.priv)
    out.facts.actual out.facts.covered rl user
  have old : Waiting w e sig b j i ip result 2 q f :=
    ⟨wait.saved.held ((retryPeerFrame (i := i) h out (.inr wait.saved.state)).trans (other i ne)).held,
      (wait.reads.trans (read i ne)).trans (kept.reads i)⟩
  obtain ⟨d,c,zd,dl,path,atScan,fr⟩ :=
    (scanAgain facts h.entry.lt prior hit).byUser facts.actual facts.covered hi user
  exact ⟨d,c,by omega,dl,old.scan h.facts.boot.1 path fr,atScan⟩

end Kernel.Proofs.Direct.ProcessSwitch
