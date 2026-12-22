import Kernel.Proofs.ProcessPipeFreshQuiet
import Kernel.Proofs.ProcessPipeFreshPeers
import Kernel.Proofs.ProcessPipeCallPark
import Kernel.Proofs.ProcessFilesReply

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold (AnswerReady)
open RunGuardCold.Fresh (Tick Replied FreshKeep)
open Assembly.Slice (RetryNumber UserResources)
open ProcessSwitch (Waiting SavedIssue)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n r m l : Nat} {ip : Addr} {i : Slot}

theorem freshChannels (sim : Refinement.Match e sig b)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (cov : CoveredPrefix e sig b r)
    (rp : Replied w e sig b j i ip r (traceWith e sig b r)) (lo : j < r)
    (tail : FreshQuiet (traceWith e sig b) r m) (hi : r ≤ m) :
    let s := traceWith e sig b
    ∀ q v, Endpoint s i j q v ↔
      selected (s m).cpu.external i (s j).cpu.GPR[7] q v ∧ Transport.bootPipe link s m q.val := by
  obtain ⟨d,a,pre,ent,body,_,_,_,_,same,_⟩ := rp.route
  have atJ := sim.state (cov.mono (Nat.le_of_lt lo))
  have atNext := sim.state (sim.covered.mpr call.covered)
  have path := (pre.map (Q := Tick w e sig b) fun _ _ _ _ _ step => .inl step).trans body
  have stable : FsRun.ChannelPath (traceWith e sig b) (j+1) r := by
    intro t lower upper
    exact ((freshStep sim cov atNext path lower upper).park entry.here.boot.1).2.2.2.2.2
  have channels : FsRun.SameChannels (traceWith e sig b j).cpu.external
      (traceWith e sig b m).cpu.external := by
    rw [atJ]
    exact ((call.pidFiles entry.src.user pre).2.2.2.trans same).trans
      (.of_files (tail.frame hi (Nat.le_refl _)))
  have back : FsRun.SameChannels (traceWith e sig b m).cpu.external
      (traceWith e sig b j).cpu.external :=
    ⟨fun i f => (channels.fd i f).symm,fun o => (channels.refs o).symm,
      fun o => (channels.kind o).symm,fun o => (channels.obj o).symm,
      fun q => (channels.used q).symm⟩
  have bal : FsRun.Balanced (traceWith e sig b j).cpu.external := by
    rw [atJ]
    exact entry.src.user.system.balanced
  have user : (traceWith e sig b j).cpu.CPL = 3 := by rw [atJ]; exact call.call.entered.1
  dsimp only
  intro q v
  constructor
  · intro ep
    have beginAt := (freshIssueQuiet sim call).boot (Nat.le_succ _) (p := q) ep.1
    have through := FsRun.boot_after beginAt lo (stable.keeps beginAt)
    exact ⟨selectedFrame channels (selectedOfEndpoint ep),tail.boot hi through⟩
  rintro ⟨sel,used⟩
  exact endpointOfSelected (FsRun.boot_before user (by omega) used) bal (selectedFrame back sel)

section
open X86
open RunGuardCold (ParkedCaller)
open SlotModel.SysTransition (IssuedAt procWord stateCell state_field raxCell rax_field slotWord)

theorem blockTraceFx {k : Nat} {x : PlatformState}
    (issue : IssuedAt w e (Checked.Execution.traceWith e sig b) j i ip)
    (rp : Replied w e sig b j i ip k x) (p : RunGuardCold.Blocked.Ready w e sig b i j k x) :
    Resume.PlanCost e sig (RunGuardCold.Fresh.VisitWrite.BlockTick w e sig) 16 k x (fun l y =>
      ParkedCaller w e sig b i l y ∧
      SavedIssue w e sig b j i ip (regRax (Checked.Execution.traceWith e sig b j).cpu) 2 y ∧
      ProcessSwitch.Frames i x y ∧
      ∀ v, Frame (FxState.Save.region v) x.cpu.external y.cpu.external) := by
  have run : memLoad x.cpu.external (stateCell i) 32 = 1 := by
    rw [state_field]
    exact p.runnable
  have nr : memLoad x.cpu.external (raxCell i) 64 ≠ 6 := by
    rw [rax_field]
    change procWord i x.cpu.external 14 ≠ 6
    rw [p.retry.ax]
    intro six
    have el := p.retry.eligible
    rw [six] at el
    revert el
    unfold Assembly.Slice.RetryNumber
    decide
  apply (RunGuardCold.Fresh.VisitWrite.blockPlan (sig := sig) (l := k) p.boot.2.1
    p.selected p.reply p.ret run p.block nr).history.weaken
  rintro l y ⟨path,_,sel,kept,data,store⟩
  have raw := path.map (Q := RunGuardCold.Blocked.Tick w e sig) fun _ _ _ _ _ s => s.raw
  have mx := raw.fold (fun _ z => z.cpu.MXCSR = x.cpu.MXCSR) rfl
    fun _ _ _ _ prev _ hit => hit.mxcsr.trans prev
  exact ⟨RunGuardCold.Blocked.scanBlocked p.waitingScan raw sel kept data mx store
      p.runnable p.saved p.retry,
    (SavedIssue.atReply issue rp p).block store,
    ProcessSwitch.Frames.block p.selected.ready sel.ready raw store,
    RunGuardCold.ParkWake.fx (RunGuardCold.Blocked.blockOutside store.stored)⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem freshOtherOwner {v : Slot} {o : BitVec 32}
    (owned : o = slotWord (some i)) (ne : v ≠ i) : o ≠ slotWord (some v) := by
  intro eq
  have same := congrArg BitVec.toNat (eq.symm.trans owned)
  simp only [slotWord,BitVec.toNat_ofNat] at same
  exact ne (Fin.ext (by omega))

end

def FreshReplyPeers (s : TraceStates) (i : Slot) (j r : Nat) (a : PlatformState) : Prop :=
  ∀ v, v ≠ i → Frame (ProcessSwitch.IssueBytes v) (s j).cpu.external a.cpu.external ∧
    Frame (UserState.Reads v) (s r).cpu.external a.cpu.external ∧
    Frame (FxState.Save.region v) (s j).cpu.external a.cpu.external ∧
    SlotModel.Schedule.owner a.cpu.external ≠ SlotModel.SysTransition.slotWord (some v)

omit [Kernel.Proofs.NetworkConfig] in
theorem FreshReplyPeers.full {s : TraceStates} {a : PlatformState}
    (peers : FreshReplyPeers s i j r a) (frame : AttemptFrame i (s j) (s r)) :
    FreshPeers s i j a :=
  fun v ne => ⟨(peers v ne).1,(frame.peer v ne).trans (peers v ne).2.1,
    (peers v ne).2.2⟩

def FreshTail (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (i : Slot) (ip : Addr) (r l : Nat) : Prop :=
  let s := traceWith e sig b
  (∃ m a, r < m ∧ m ≤ l ∧ FreshQuiet s r m ∧
    (((s r).cpu.GPR[0] = kBlock ∧ FreshPark w e sig b j i ip m a) ∨
     ((s r).cpu.GPR[0] ≠ kBlock ∧
       AnswerReady w e sig b (UserResources w) i (s r).cpu.GPR[0] m a ∧
       Waiting w e sig b j i ip (s r).cpu.GPR[0] 1 r a))) ∨
  ((s l).cpu.CPL ≠ 3 ∧ FreshQuiet s r l)

def FreshTailPeers (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (i : Slot) (ip : Addr) (r l : Nat) : Prop :=
  let s := traceWith e sig b
  (∃ m a, r < m ∧ m ≤ l ∧ FreshQuiet s r m ∧ FreshReplyPeers s i j r a ∧
    (((s r).cpu.GPR[0] = kBlock ∧ FreshPark w e sig b j i ip m a) ∨
     ((s r).cpu.GPR[0] ≠ kBlock ∧
       AnswerReady w e sig b (UserResources w) i (s r).cpu.GPR[0] m a ∧
       Waiting w e sig b j i ip (s r).cpu.GPR[0] 1 r a))) ∨
  ((s l).cpu.CPL ≠ 3 ∧ FreshQuiet s r l)

theorem freshTailPeers (sim : Refinement.Match e sig b)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (cov : CoveredPrefix e sig b l)
    (eligible : RetryNumber (regRax (Checked.Execution.traceWith e sig b j).cpu))
    (rp : Replied w e sig b j i ip r (traceWith e sig b r))
    (lo : j+1+1 ≤ r) (hi : r ≤ l)
    (blocked : (traceWith e sig b r).cpu.GPR[0] = kBlock →
      Frame (UserState.Reads i) (traceWith e sig b j).cpu.external
        (traceWith e sig b r).cpu.external) :
    FreshTailPeers w e sig b j i ip r l := by
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  by_cases block : (traceWith e sig b r).cpu.GPR[0] = kBlock
  · have ready := rp.blocked entry.here entry.src chk call (by decide) lo eligible block
    rcases freshUntil sim cov hi rfl (blockTraceFx call.start rp ready)
        (fun step => step.raw.kernel.priv.1) with
      ⟨m,rm,ml,path,park,saved,fr,fx⟩ | ⟨stop,path⟩
    · have quiet := FreshQuiet.span sim (cov.mono ml) rfl path (fun step => step.raw.files)
      have same := freshChannels sim entry call (cov.mono hi) rp (by omega) quiet (by omega)
      have atJ := sim.state (cov.mono (show j ≤ l by omega))
      refine .inl ⟨m,_,by omega,ml,quiet,?_,.inl ⟨block,park,?_,same⟩⟩
      · intro v ne
        rw [atJ]
        obtain ⟨_,_,_,ent,_,_,keep,_⟩ := rp.route
        have frame : Frame (FreshKeep i) (Checked.Execution.traceWith e sig b j).cpu.external
            (traceWith e sig b r).cpu.external := (ent.frame.mono fun _ hp => hp.1).trans keep
        exact ⟨((FreshKeep.held frame ne).trans (fr.peer v ne)).mono (fun _ hp => hp.held),
          fr.reads v,(FreshKeep.fx frame v).trans (fx v),freshOtherOwner park.scan.owner ne⟩
      have before := blocked block
      rw [atJ] at before ⊢
      exact ⟨saved,before.trans (fr.reads i)⟩
    exact .inr ⟨stop,FreshQuiet.span sim cov rfl path (fun step => step.raw.files)⟩
  have plan := SlotModel.RandomRow.Replied.answerFramed call.env entry.here entry.src chk
    call rp lo block
  rcases freshUntil sim cov hi rfl plan (fun step => (step.guarded entry.here.boot.1).priv) with
    ⟨m,rm,ml,path,pick,res,fr⟩ | ⟨stop,path⟩
  · have quiet := FreshQuiet.span sim (cov.mono ml) rfl path (fun step => step.1.1.1.files)
    have ready := pick.ready (R := UserResources w) (by decide) res
    refine .inl ⟨m,_,by omega,ml,quiet,?_,.inr ⟨block,ready,
      ⟨SavedIssue.pick pick,?_⟩⟩⟩
    · intro v ne
      rw [sim.state (cov.mono (show j ≤ l by omega))]
      have word := (by decide +kernel : ∀ q : Fin 16,
        (SlotModel.SysTransition.slotNum q).setWidth 32 = SlotModel.SysTransition.slotWord (some q)) i
      exact ⟨(FreshKeep.held fr ne).mono (fun _ hp => hp.held),
        ProcessFiles.replyReads call.env entry.here.boot.1 path v,FreshKeep.fx fr v,
        freshOtherOwner (ready.peers.owned.trans word) ne⟩
    rw [← sim.state (cov.mono hi)]
    exact ProcessFiles.replyReads call.env entry.here.boot.1 path i
  exact .inr ⟨stop,FreshQuiet.span sim cov rfl path (fun step => step.1.1.1.files)⟩

theorem freshTail (sim : Refinement.Match e sig b)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (cov : CoveredPrefix e sig b l)
    (eligible : RetryNumber (regRax (Checked.Execution.traceWith e sig b j).cpu))
    (rp : Replied w e sig b j i ip r (traceWith e sig b r))
    (lo : j+1+1 ≤ r) (hi : r ≤ l)
    (blocked : (traceWith e sig b r).cpu.GPR[0] = kBlock →
      Frame (UserState.Reads i) (traceWith e sig b j).cpu.external
        (traceWith e sig b r).cpu.external) :
    FreshTail w e sig b j i ip r l := by
  rcases freshTailPeers sim entry call cov eligible rp lo hi blocked with
    ⟨m,a,rm,ml,quiet,_,out⟩ | pending
  · exact .inl ⟨m,a,rm,ml,quiet,out⟩
  exact .inr pending

end Kernel.Proofs.Direct.ProcessPipeCall
