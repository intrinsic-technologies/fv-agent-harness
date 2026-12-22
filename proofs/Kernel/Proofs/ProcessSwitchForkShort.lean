import Kernel.Proofs.ProcessSwitchBefore
import Kernel.Proofs.ProcessSwitchImageSimple
import Kernel.Proofs.ProcessForkCounts
import Kernel.Proofs.ProcessPipeCallCommit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.Fork
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open SlotModel.SysTransition (IssuedCall ForkNM)
open SlotModel.ProcessRun.Family (ForkRunL FStep exhaustedFrame exhaustedPost)
open SlotModel.Schedule (stateWord ParkedBytes HeldBytes)
open NetRun.DenialVisit
open PipeRetry (Bound OtherCut NoTransfer KeepsCount BlockedIO)
open ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 680000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x : PlatformState} {p : Fin 16} {j k n l d : Nat} {ip r : Addr}

theorem keep (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hit : ForkRunL w e sig b p k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k)) :
    (traceWith e sig b k).cpu.CPL = 0 ∧ KeepsCount (traceWith e sig b) k := by
  refine ⟨(ForkRunL.checked hb.2.1 hb.1 edge hit).2.priv,?_⟩
  intro _ _ _ _ q _
  rw [ProcessPipeCall.countEq,ProcessPipeCall.countEq,forkRunCounts hb.1 hb.2.1 edge hit]

theorem finish (jl : j < l) (ld : l ≤ d)
    (quiet : NoTransfer (Execution.traceWith e sig b) (j+1) l)
    (ready : RunGuardCold.AnswerReady w e sig b (Assembly.Slice.UserResources w) p r l x)
    (peers : ForkPeers p (traceWith e sig b j) x)
    (old : ∀ v, v ≠ p → BlockedIO x v → stateWord (traceWith e sig b j).cpu.external v = 2) :
    OtherCut w e sig b p j d := by
  refine ⟨l,x,jl,ld,approachAnswer ready,?_,fun t lo hi => quiet t lo hi⟩
  intro v wait
  have ne : v ≠ p := by
    rintro rfl
    exact absurd (ready.runnable.symm.trans wait.1) (by decide)
  have live := (SlotModel.ProcessRun.Orphan.frame_live (c := traceWith e sig b j)
    (.refl _) v).mpr (.inr (old v ne wait))
  obtain ⟨fr,reads,_⟩ := peers v ne live
  exact ⟨ne,fr.mono (fun _ hp => hp.survivor),reads⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem oldState (fr : Frame (ForkNM p) a.cpu.external x.cpu.external)
    (v : Fin 16) (ne : v ≠ p) (wait : BlockedIO x v) :
    stateWord a.cpu.external v = 2 := by
  have held := ForkNM.held fr ne
  exact (held.load (n := 32) ((ParkedBytes.state v).mono fun _ hp =>
    HeldBytes.ofParked hp)).symm.trans wait.1

theorem refused (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (call : IssuedCall w e sig b j p n ip)
    (jk : j < k) (kd : k ≤ d) (bound : Bound e sig b d)
    (cov : CoveredPrefix e sig b k)
    (quiet : NoTransfer (Execution.traceWith e sig b) (j+1) k)
    (out : ForkRefusedAt w e sig b j p ip r k (traceWith e sig b k))
    (err : r = 0xffffffffffffffff ∨ r = 0xfffffffffffffff5) :
    OtherCut w e sig b p j d := by
  have hb := ent.here.boot
  obtain ⟨l,y,_,ld,_,_,suffix,len,pids,q,cond,_⟩ :=
    beforePrefix bound hb (out.reply err call.env).toPrefix
      (fun _ edge hit => keep (p := p) hb edge (.inl (.inl (.inr hit)))) rfl cov kd
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
    SlotModel.ProcessRun.exec_interval call hb ent.src.user chk ent.src.registered pids
  have post : RunGuardCold.AnswerPost w e sig b j p (traceWith e sig b k).cpu.GPR[0] 14 l y :=
    ⟨pids,by omega,q,cond,
      ⟨roles,ch,files,bal,ends,tables,q.selected.memory,svc.finish (q.counters call),
        ProcessDescriptors.Fixed.pidRegistry call pids ent.src.user.system.fixed⟩,
      svc.registration,SlotModel.SysTransition.History.queuedPeer ent.src.peers q⟩
  have ready := RunGuardCold.refusedReady ent.here ent.src call (by decide) post
  exact finish (by omega) ld (noTransferJoin quiet suffix) ready (forkQueuedPeers ent call pids q)
    (oldState (q.frame.mono fun _ hp => ⟨hp.1,hp.2.1⟩))

theorem exhausted (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (call : IssuedCall w e sig b j p n ip)
    (jk : j < k) (kd : k ≤ d) (bound : Bound e sig b d)
    (cov : CoveredPrefix e sig b k)
    (quiet : NoTransfer (Execution.traceWith e sig b) (j+1) k)
    (out : ForkExhaustedAt w e sig b j p ip k (traceWith e sig b k)) :
    OtherCut w e sig b p j d := by
  obtain ⟨h,z,⟨⟨u,f,pre,src,head⟩,fa⟩,scan,sel,kp,data,mx,v,ret,mt⟩ := out
  have answer := exhaustedReply (t := k) (sig := sig) fa.entry ret sel mt kp data mx call.env
  obtain ⟨l,y,_,ld,tail,_,suffix,len,ex⟩ := beforePrefix bound ent.here.boot answer.toPrefix
    (fun _ edge hit => keep (p := p) ent.here.boot edge (.inl (.inl (.inr hit)))) rfl cov kd
  have scanEnd := scan.trans ((SlotModel.SysTransition.Driver.Framed.Step.path tail).map
    (Q := FStep w e sig) fun _ _ _ _ _ hit => .inl hit)
  obtain ⟨post,res⟩ := exhaustedPost (cost := 14) ent.src call pre src head fa scanEnd ex (by omega)
  have ready := RunGuardCold.Altered.Pick.ready
    ⟨ent.here,ent.src,(ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1,call,post⟩
    (by decide) res
  have fr : Frame (ForkNM p) (traceWith e sig b j).cpu.external y.cpu.external := by
    apply (exhaustedFrame fa ex).mono
    intro q hp
    exact ⟨hp.1,hp.2.1,fun win => hp.2.2 (.inl (by unfold Window at *; omega))⟩
  have peers := preparedPeers ent pre ((head.trans scanEnd).map (Q := Schedule.SaveCheck w e sig p)
    fun _ _ _ _ _ hit => .inl hit.altered.kernel) fr
  exact finish (by omega) ld (noTransferJoin quiet suffix) ready peers (oldState fr)

end Kernel.Proofs.Direct.ProcessSwitch.Fork
