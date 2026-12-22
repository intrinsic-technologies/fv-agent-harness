import Kernel.Proofs.FileExecRows
import Kernel.Proofs.FileExecPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
open SlotModel.ProcessRun (ExecRoute)
open SlotModel.ProcessRun.ExecPre (ExecSpan outsidePre ExecPreScratch outsideFromStack commitReplyWords
  refusalPeerFds refusalQueueFrame)
open SlotModel.ProcessRun.ExecPre (PreCheckS execOrigin preCheckSpan)
open SlotModel.ProcessRun.Family (CommitInput ExecProgress mixedCommitInput)
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d : PlatformState} {i : Fin 16} {j k l n : Nat} {ip : Addr} {o : StepObs} {claim : Prop}

theorem service (entry : PhysicalEntry LiveQueueVisits w e sig b j i) :
    PhysicalEntry ServiceVisits w e sig b j i :=
  ⟨entry.start,entry.src,entry.tr,entry.log,entry.here,entry.before,entry.balance,
    entry.calibrated,entry.pid,⟨entry.prior.1,entry.prior.2.1⟩,
    ⟨entry.current.1,entry.current.2.1⟩⟩

theorem bodyStep (hw : valid w) (mem : restricted w a.cpu.external)
    (edge : Edge e sig k a c o) (step : Body w e sig i k a c o) :
    (StrongTick w e sig b k a c o ∧ RunService.GuardedCpu w e sig k a c o) ∧
      restricted w c.cpu.external := by
  rcases step with pre | hit
  · have passive := pre.passive (b := b) hw
    have tick : RunGuardCold.Fresh.Tick w e sig b k a c o := by
      rcases pre with db | low
      · exact .inl (.inl db.1.1)
      exact .inl (.inr low.1.1.1)
    exact ⟨⟨passive.2.1,passive.1⟩,
      mem.frame ((tick.park hw).1.1.step.frame.mono fun _ hp => .inr (.inr hp))⟩
  exact ⟨PreCheckS.checked b hw mem edge hit,PreCheckS.restrictedStep b hw mem edge hit⟩

theorem effects (hb : Booted pin w e b) (mem : restricted w (traceWith e sig b k).cpu.external)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hit : Body w e sig i k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    GuardedUpdate VisitInvariant w e sig b k := by
  rcases hit with pre | step
  · exact (prefixVisitEffects hb (debugProtection hb) edge pre).update
  exact (PreCheckS.effects hb mem edge step).update

structure Progress (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j l : Nat) (d : PlatformState) : Prop where
  physical : Span e sig (PhysicalTick VisitInvariant w e sig b) (j+1) (traceWith e sig b (j+1)) l d
  guarded : Span e sig (RunService.GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) l d
  memory : restricted w d.cpu.external

theorem progress (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (path : Span e sig (Body w e sig i) (j+1) (traceWith e sig b (j+1)) l d) :
    Progress w e sig b j l d := by
  have hb := entry.here.boot
  have src := service entry
  have origin := execOrigin src (Span.zero (j+1) (traceWith e sig b (j+1)))
  refine path.fold (Progress w e sig b j) ⟨.zero _ _,.zero _ _,entry.here.restricted⟩ ?_
  intro k a c o old edge hit
  have cut := src.backedVisit.forgetBacking.cut old.physical
  have eq := cut.actual
  obtain ⟨_,atC,atObs⟩ := edge.actual eq cut.covered
  subst a c o
  obtain ⟨⟨strong,cpu⟩,mem⟩ := bodyStep (b := b) hb.1 old.memory edge hit
  have facts := effects hb old.memory edge hit
  obtain ⟨_,_,ctx⟩ := origin.interval hb old.guarded
  obtain ⟨sent,done,retained⟩ :=
    cut.held.guarded hb ctx.toScheduled ctx.history ctx.ready ctx.debt edge cpu
  have guard := guardPassive hb cut.balance cpu edge facts.site sent done
  have cal := (cut.extra ⟨j,cut.order,entry.src.user.cpu.ready.slot.user.cpl⟩).calibrated
  exact ⟨old.physical.snoc edge ⟨cpu.priv,⟨strong,guard⟩,(facts.clock cal).cut,facts.pid,
    fun prev => ⟨retained,facts.extra prev.2⟩⟩,old.guarded.snoc edge cpu,mem⟩

theorem dispatchMemory (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (path : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a) :
    restricted w a.cpu.external := by
  have ticks := path.map (Q := RunGuardCold.Fresh.Tick w e sig b) fun _ _ _ _ _ hit => Or.inl hit
  exact ticks.fold (fun _ x => restricted w x.cpu.external) entry.here.restricted
    fun _ _ _ _ old _ hit =>
      old.frame ((hit.park entry.here.boot.1).1.1.step.frame.mono fun _ hp => .inr (.inr hp))

def AcceptedAt (claim : Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun l d =>
  CommitStop w e sig b j i ip l d ∧
  (claim → ProcessPath.Links (traceWith e sig b j).cpu.external → Authorized (traceWith e sig b j) i)

def RefusalAt (claim : Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun l d =>
  ∃ k a u, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
    AtDispatchEntry w e sig b j i ip k a ∧ j+1+1 ≤ l ∧ ExecSpan w e sig b k a l d ∧
    ExecRoute i (view a) u ∧
    Frame c6iMetalLayout.ramfsPool.contains (traceWith e sig b j).cpu.external d.cpu.external ∧
    Refused claim w e i u d

omit [Kernel.Proofs.NetworkConfig] in
theorem readFrame {m r : Ram} (i : Fin 16)
    (fr : Frame (fun p => Inputs p ∧ outsidePre i p) m r) : Frame SlotModel.SysSeek.ReadByte m r := by
  apply fr.mono
  intro p hp
  have keep := SlotModel.SysSeek.onReads i hp
  refine ⟨keep.1,keep.2,?_,?_⟩
  · have recd : FsRun.Records p := hp.elim FsRun.TableBytes.records
      (fun h => ⟨by omega,by omega⟩)
    unfold FsRun.Records at recd
    unfold Window
    omega
  · unfold ExecPreScratch Window
    rcases hp with ((hd|hd) | ⟨v,fd⟩ | ⟨o,obj⟩ | ⟨q,pipe⟩) | row
    all_goals first | omega | (unfold Window at *; omega)

theorem endpoint (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : (regRax (traceWith e sig b j).cpu).toNat = 23)
    (path : Span e sig (Body w e sig i) (j+1) (traceWith e sig b (j+1)) l d)
    (result : CheckedDecision claim w e sig b j i ip l d) :
    RefusalAt claim w e sig b j i ip l d ∨ AcceptedAt claim w e sig b j i ip l d := by
  obtain ⟨k,a,u,pre,dispatch,long,steps,route,slot,pool,branch⟩ := result
  have span := (preCheckSpan b entry.here.boot.1 (dispatchMemory entry pre)
    (steps.map fun _ _ _ _ _ hit => hit.old)).1
  rcases branch with failed | ⟨sel,ready,inode,kept,auth⟩
  · exact .inl ⟨k,a,u,pre,dispatch,long,span,route,pool,failed⟩
  have fr := outsideFromStack dispatch route kept
  have accepted := mixedCommitInput entry call pre dispatch span sel fr long ⟨_,_,ready⟩ nr
  have reply := accepted.replyWords (commitReplyWords dispatch route kept)
  have p := progress entry path
  have advance : ExecProgress w e sig b j i l d :=
    ⟨p.physical,p.guarded,(CommitInput.frames fr).1.mono fun _ hp => .inr hp,
      refusalPeerFds fr,refusalQueueFrame fr⟩
  exact .inr ⟨⟨accepted,advance,slot,inode,reply,readFrame i fr,pool⟩,auth⟩

end Kernel.Proofs.Direct.ProcessFiles.Exec
