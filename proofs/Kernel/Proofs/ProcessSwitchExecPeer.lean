import Kernel.Proofs.ProcessSwitchReplies
import Kernel.Proofs.AssemblyExecLive
import Kernel.Proofs.FamilyExecDeniedQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit
open SlotModel.SysTransition (IssuedCall)
open SlotModel.ProcessRun.Family
open Assembly.Slice (ExecClosed ExitedStop)
open SlotModel.ProcessRun.Orphan (frame_live)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 660000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {i v : Fin 16} {j last n k : Nat}
    {ip addr result : Addr} {status : BitVec 32}

theorem execCloexec {l : Nat} {a : PlatformState} (hb : Booted pin w e b)
    (cut : CommitInput w e sig b k i ip l a)
    (kl : k < l) (hi : l ≤ last) (user : (traceWith e sig b last).cpu.CPL = 3) :
    let s := traceWith e sig b
    ∃ t, k < t ∧ t < last ∧ (s t).cpu.RIP = ProcessView.link.execCloexecPc ∧
      (s t).cpu.GPR[7] = Transport.proc ProcessView.link i := by
  obtain ⟨_,_,start⟩ := cut.ready
  have plan := imageSetupLeaf (j := l) (SlotModel.kernelHandler (sig := sig) hb.2.1)
    cut.selected.ready cut.selected.kernel start
  obtain ⟨t,d,lo,upper,_,atD,rd,_,_,_,_,y,sweep,mt⟩ :=
    byUser plan (fun step => (Leaf.checked (b := b) hb.1 step).2.priv)
      cut.state cut.covered hi user
  have lt : t < last := by
    apply (Nat.eq_or_lt_of_le upper).resolve_left
    intro eq
    subst t
    rw [atD,show d.cpu.CPL = 0 from rd.core.priv] at user
    contradiction
  refine ⟨t,by omega,lt,?_⟩
  rw [atD]
  exact ⟨mt.pc.trans sweep.pc,by change (view d).regs[7] = _; rw [mt.regs]; exact sweep.arg⟩

def ExecCut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (i : Fin 16) (ip : Addr) (last : Nat) : Prop :=
  CallCut w e sig b k i ip last ∨
  ∃ r f, k < r ∧ r ≤ last ∧ traceWith e sig b r = f ∧
    ((ExecFreshVisit w e sig b k i r f ∧
      ∃ l a, k < l ∧ l ≤ r ∧ CommitInput w e sig b k i ip l a) ∨
    (ExitedStop w e sig b k i r f ∧ ∀ u, u ≠ i →
      Transport.live ProcessRun.lm (traceWith e sig b k) u →
      Frame (SlotModel.FaultDispatch.SurvivorBytes u)
        (traceWith e sig b k).cpu.external f.cpu.external))

theorem execCut (original : PhysicalEntry LiveQueueVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip) (nr : (regRax (traceWith e sig b k).cpu).toNat = 23)
    (lt : k < last) (user : (traceWith e sig b last).cpu.CPL = 3) :
    ExecCut w e sig b k i ip last := by
  have entry := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry
    original
  by_cases closed : ExecClosed i (traceWith e sig b) k
  · have eq : regRax (traceWith e sig b k).cpu = 23 := BitVec.eq_of_toNat_eq (by rw [nr]; rfl)
    obtain ⟨_,_,path⟩ := SlotModel.ProcessRun.execDeniedTyped call eq closed
    have plan := ordinaryCallPlan (handlerEntry original) (debugProtection entry.here.boot) path
      fun s => s
    obtain ⟨l,d,kl,hi,_,_,out⟩ :=
      byUser plan (fun s => s.priv) rfl entry.here.covered lt user
    have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
    obtain ⟨sys,registered,_⟩ := out.commons entry.here.boot entry.src.user chk entry.src.registered
    have pick : RunGuardCold.ExecPick w e sig b k n i ip 1 l d :=
      ⟨entry.here,entry.src,out.history,by have := out.length; omega,out,out.conditions,sys,registered,
        out.peers entry.src.peers⟩
    exact .inl (scheduledCut call (pick.answer (by decide)) out.result
      (fun u apart => out.held u apart) (by omega) hi)
  obtain ⟨_,_,front⟩ := execFrontExact entry call nr closed
  obtain ⟨l,a,kl,hi,phys,atA,out,branch⟩ :=
    byUser front (fun s => s.priv) rfl entry.here.covered lt user
  have p := out.progress phys
  have frame := (CommitInput.frames out.2.1).2
  rcases branch with ⟨rv,answer,scheduled⟩ | ⟨cut,other,⟨num,inode,ordinary⟩,words⟩
  · exact .inl ⟨l,a,by omega,hi,fun u apart _ => (frame u apart).mono fun _ hp => hp.survivor,
      .inr ⟨rv,answer,call.start,scheduled.answer.words,scheduled.pid i,
        answer.runnable,answer.peers.mode⟩⟩
  have image := cut.sweepQ entry other inode ordinary p
  have at0 := entry.backedVisit.forgetBacking.cut phys
  obtain ⟨m,c,lm,hi1,_,atC,img,prog⟩ :=
    byUser image (fun s => s.priv) atA at0.covered hi user
  obtain ⟨_,load⟩ := img.loadQ cut entry.here.boot
  have run := prog.body (Q := ExecLoadOutcome w e sig b i l a num) entry other load
  have at1 := entry.backedVisit.forgetBacking.cut prog.physical
  obtain ⟨t,d,mt,hi2,_,atD,res,stage⟩ :=
    byUser run (fun s => s.priv) atC at1.covered hi1 user
  have at2 := entry.backedVisit.forgetBacking.cut stage.physical
  rcases res with done | failed
  · obtain ⟨_,context⟩ := done.contextQ cut words
    have rest := stage.body (Q := ExecFreshVisit w e sig b k i) entry other context
    obtain ⟨r,f,tr,hi3,_,atF,fresh,_⟩ :=
      byUser rest (fun s => s.priv) atD at2.covered hi2 user
    exact .inr ⟨r,f,by omega,hi3,atF,.inl ⟨fresh,l,a,by omega,by omega,cut⟩⟩
  · have live : SlotModel.Schedule.stateWord d.cpu.external i = 1 :=
      (ProcessRun.field_load d i (off := 688) (by decide)).trans
        (congrArg UInt32.toBitVec (failed.runnableFrom cut))
    have peers := cut.survivors.trans (ExecSurvivors.ofHeader failed.header)
    have park := stage.park entry failed.selected.ready.core.priv live peers
    obtain ⟨_,_,rest⟩ := failed.exitPark cut words at2 (SlotModel.ProcessRun.ExecPre.execOrigin entry stage.guarded) park
    obtain ⟨r,f,tr,hi3,_,atF,exit,_,_,_,_,_,orphan,back⟩ :=
      byUser rest (fun s => s.priv) atD at2.covered hi2 user
    obtain ⟨_,_,scan,_,_,fr⟩ := back.route
    refine .inr ⟨r,f,by omega,hi3,atF,.inr ⟨exit,?_⟩⟩
    intro u ne alive
    have before : Transport.live ProcessRun.lm d u :=
      (frame_live stage.roles u).mpr
        ((frame_live (c := traceWith e sig b k) (.refl _) u).mp alive)
    exact (peers u ne).trans
      (SlotModel.FaultDispatch.exitSurvivorFrame execExitStack orphan.entry scan.mem fr ne before)

theorem execPeerCut (original : PhysicalEntry LiveQueueVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip) (nr : (regRax (traceWith e sig b k).cpu).toNat = 23)
    (ne : v ≠ i) (kind : status = 1 ∨ status = 2)
    (old : SavedIssue w e sig b j v addr result status (traceWith e sig b (k+1)))
    (lt : k < last) (user : (traceWith e sig b last).cpu.CPL = 3) :
    PeerCut w e sig b (SavedIssue w e sig b j v addr result status) k last := by
  have prior := beforePeer (retainedIssue kind) original ne old
  rcases execCut original call nr lt user with deny | ⟨r,f,kr,hi,_,stop⟩
  · exact deny.peer ne kind prior
  rcases stop with ⟨fresh,_⟩ | ⟨exit,peers⟩
  · exact ⟨r,f,kr,hi,prior.survivor (fresh.survivors v ne),approachFresh fresh.toExecFreshReady⟩
  exact ⟨r,f,kr,hi,prior.survivor (peers v ne ((retainedIssue kind).live prior)),
    approachExited exit.1 exit.2.1⟩

end Kernel.Proofs.Direct.ProcessSwitch
