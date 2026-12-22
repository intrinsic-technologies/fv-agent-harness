import Kernel.Proofs.ProcessSwitchReplied
import Kernel.Proofs.VisitVectorReadLocalBody
import Kernel.Proofs.VisitVectorWriteLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold (ParkedCaller AnswerReady)
open Assembly.Slice (UserResources RetryNumber)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.Schedule (HeldBytes)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits VisitInvariant PhysicalTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 520000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k l j n : Nat} {i v : Fin 16} {ip : Addr}

def IssueBytes (i : Fin 16) (p : Addr) : Prop :=
  SlotModel.SysTransition.SavedFrame i p ∨ SlotModel.Schedule.ParkedBytes i p

omit [Kernel.Proofs.NetworkConfig] in
theorem IssueBytes.held {p : Addr} (h : IssueBytes i p) : HeldBytes i p := by
  rcases h with saved | parked
  · right
    unfold SlotModel.SysTransition.SavedFrame Window at saved
    unfold Window
    omega
  exact SlotModel.Schedule.HeldBytes.ofParked parked

omit [Kernel.Proofs.NetworkConfig] in
theorem IssueBytes.survivor {p : Addr} (h : IssueBytes i p) :
    SlotModel.FaultDispatch.SurvivorBytes i p := by
  have tf := Schedule.procTF_nat i
  have proc := RoleLoader.proc_nat i
  unfold IssueBytes SlotModel.SysTransition.SavedFrame SlotModel.Schedule.ParkedBytes Window at h
  unfold SlotModel.FaultDispatch.SurvivorBytes RoleLoader.ContextRegion RoleLoader.SavedRegion
    SlotModel.ProcessRun.Orphan.identity Window
  omega

theorem SavedIssue.frame {r : Addr} {status : BitVec 32} {y : PlatformState}
    (s : SavedIssue w e sig b j i ip r status x)
    (fr : Frame (IssueBytes i) x.cpu.external y.cpu.external) :
    SavedIssue w e sig b j i ip r status y := by
  have kept := fr.mono (Q := SlotModel.Schedule.ParkedBytes i) fun _ hp => .inr hp
  refine ⟨s.issue,RunGuardCold.Blocked.answerSaved (fr.mono fun _ hp => .inl hp) s.words,?_,
    (kept.load (n := 32) (SlotModel.Schedule.ParkedBytes.state i)).trans s.state,
    (kept.load (n := 32) (SlotModel.Schedule.ParkedBytes.mode i)).trans s.mode⟩
  refine Eq.trans ?_ s.pid
  exact UInt32.toBitVec_inj.mp ((ProcessRun.field_load y i (off := 692) (by decide)).symm.trans
    ((kept.load (n := 32) (SlotModel.Schedule.ParkedBytes.processId i)).trans
      (ProcessRun.field_load x i (off := 692) (by decide))))

def CallCut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (i : Fin 16) (ip : Addr) (l : Nat) : Prop :=
  let s := traceWith e sig b
  ∃ m, ∃ a : PlatformState, j < m ∧ m ≤ l ∧
    (∀ v, v ≠ i → Transport.live ProcessRun.lm (s j) v →
      Frame (IssueBytes v) (s j).cpu.external a.cpu.external) ∧
    ((ParkedCaller w e sig b i m a ∧ SavedIssue w e sig b j i ip (regRax (s j).cpu) 2 a) ∨
     ∃ r, AnswerReady w e sig b (UserResources w) i r m a ∧ SavedIssue w e sig b j i ip r 1 a)

theorem ReplyCut.callCut (h : ReplyCut w e sig b j i ip l) : CallCut w e sig b j i ip l := by
  obtain ⟨_,_,m,a,lo,mid,hi,_,_,keep,stop⟩ := h
  refine ⟨m,a,by omega,hi,fun _ ne _ => (keep _ ne).mono fun _ hp => hp.held,?_⟩
  rcases stop with ⟨_,park,held⟩ | ⟨_,ready,held⟩
  · exact .inl ⟨park,held⟩
  exact .inr ⟨_,ready,held⟩

theorem CallCut.peer {r : Nat} {addr result : Addr} {status : BitVec 32}
    (h : CallCut w e sig b j i ip l) (ne : v ≠ i)
    (kind : status = 1 ∨ status = 2)
    (s : SavedIssue w e sig b r v addr result status (traceWith e sig b j)) :
    PeerCut w e sig b (SavedIssue w e sig b r v addr result status) j l := by
  obtain ⟨m,a,lo,hi,keep,stop⟩ := h
  refine ⟨m,a,lo,hi,s.frame (keep v ne ((retainedIssue kind).live s)),?_⟩
  rcases stop with ⟨park,_⟩ | ⟨_,ready,_⟩
  · exact approachParked park
  exact approachAnswer ready

theorem vectorCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 2 ∨ regRax (traceWith e sig b j).cpu = 3)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ReplyCut w e sig b j i ip l := by
  have physical : PhysicalEntry VisitInvariant w e sig b j i :=
    (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry
      entry).backedVisit.forgetBacking
  rcases nr with rd | wr
  · obtain ⟨_,pos,plan⟩ := RunGuardCold.Fresh.VectorVisit.readvRepliedLocal physical call rd
    exact repliedCut entry call (by rw [rd]; unfold RetryNumber; decide) pos
      (plan.weaken fun out => out.2.1) lt user
  obtain ⟨_,pos,plan⟩ := RunGuardCold.Fresh.VectorWriteVisit.writevRepliedLocal physical call wr
  exact repliedCut entry call (by rw [wr]; unfold RetryNumber; decide) pos
    (plan.weaken fun out => out.2.1) lt user

end Kernel.Proofs.Direct.ProcessSwitch
