import Kernel.Proofs.ProcessSwitchServicePeer
import Kernel.Proofs.ProcessSwitchAdvance
import Kernel.Proofs.ProcessPipeCallArgs

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (roundSlot stateWord WakeOutside wake_outside)
open SlotModel.SysTransition (procWord RetryWords SavedFrame)
open Assembly.Slice (PeerFrame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a y z : PlatformState} {u : Option (Fin 16)} {ret p ip : Addr}
  {idle flag : Bool} {first n k j t r cost i : Nat}

def ServicePending (src x : PlatformState) : Prop :=
  stateWord x.cpu.external 0 = 1 ∨
    (stateWord x.cpu.external 0 = 2 ∧ RetryWords 0 src x.cpu.external ∧
      (regRax src.cpu).toNat ∈ [0,1])

theorem serviceFields (h : PeerFrame 0 x.cpu.external y.cpu.external) :
    Frame (SavedFrame 0) x.cpu.external y.cpu.external := by
  apply h.held.mono
  intro q hp
  right
  unfold SavedFrame Window at hp
  unfold Window
  omega

theorem ServicePending.peer (s : ServicePending z x)
    (h : PeerFrame 0 x.cpu.external y.cpu.external) : ServicePending z y := by
  rcases s with run | ⟨blocked,words,nr⟩
  · exact .inl (h.state.trans run)
  exact .inr ⟨h.state.trans blocked,words.frame (serviceFields h),nr⟩

variable [Kernel.Proofs.NetworkConfig]

theorem SavedIssue.service (s : SavedIssue w e sig b i 0 ip
    (regRax (traceWith e sig b i).cpu) 2 x)
    (nr : ProcessView.nr (traceWith e sig b) i ∈ [0,1]) :
    ServicePending (traceWith e sig b i) x := by
  obtain ⟨_,_,dx,_,si,di,_⟩ :=
    Direct.SysTransition.saved_arguments (traceWith e sig b i).cpu ip
  have fd := (s.words 9 (by decide)).read
  have buf := (s.words 10 (by decide)).read
  have len := (s.words 11 (by decide)).read
  rw [s.issue.origin.regs] at fd buf len
  exact .inr ⟨s.state,⟨(s.words 14 (by decide)).read,fd.trans di,buf.trans si,len.trans dx⟩,nr⟩

theorem serviceRescan (h : ParkHandler w e sig b u ret idle first n flag k x t a)
    (prev : ParkPrefix first n x.cpu.external)
    (out : ParkReturn w e sig b u ret idle flag
      (procWord (roundSlot first n) x.cpu.external 14) t a cost r y)
    (old : ServicePending z x)
    (rj : r ≤ j) (region : (c6iMetalLayout.slotRange 0).contains p)
    (diff : peek (traceWith e sig b (j+1)).cpu.external p ≠ peek (traceWith e sig b j).cpu.external p) :
    ∃ l c, r ≤ l ∧ l ≤ j ∧ ServicePending z c ∧ Approach w e sig b l c := by
  have hw := h.facts.boot.1
  have byReturn : ServicePending z y := old.peer (retryPeerFrame h out (Or.imp_right And.left old))
  obtain ⟨d,v,rd,dj,_,_,_,_,restore,facts,_,prior,_⟩ :=
    beforeByte (h.restoreTrace prev out) out.facts.actual out.facts.covered rj diff
      fun _ step => serviceScanSlot hw step p region
  have outside : Frame ParkOutside y.cpu.external v.cpu.external :=
    restore.frame.mono fun _ hp => ParkOutside.retry idle hp
  have still : ServicePending z v := byReturn.peer (ParkOutside.peer outside 0)
  obtain ⟨l,c,dl,lj,_,_,after,fr,hit⟩ :=
    beforeByte (facts.checkWakeTrace restore.cursor restore.pc restore.sp) facts.actual
      facts.covered dj diff fun _ step => serviceAdvanceSlot hw step p region
  have write : Frame (WakeOutside (roundSlot first n)) v.cpu.external c.cpu.external := by
    split at fr
    · exact wake_outside fr
    exact fr.mono fun _ hp => hp.1
  have before : NoRunBefore first n c.cpu.external := by
    intro q lt
    have eq : stateWord c.cpu.external (roundSlot first q) =
        stateWord v.cpu.external (roundSlot first q) :=
      (ParkWake.other write (roundSlot.distinct lt h.entry.lt first)).state
    rw [eq]
    exact prior q lt
  refine ⟨l,c,by omega,lj,?_,u,ret,after,.inl (scanAgain after h.entry.lt before hit)⟩
  by_cases zero : roundSlot first n = 0
  · split at fr
    · left
      rw [← zero]
      exact ParkWake.run fr
    exact still.peer (ParkOutside.peer (fr.mono fun _ hp => hp.1) 0)
  exact still.peer (ParkWake.other write (Ne.symm zero))

end Kernel.Proofs.Direct.ProcessSwitch
