import Harness.Proofs.ServiceHighPostFacts
import Harness.Proofs.HighHttpProtected
import Harness.Proofs.HighLinesEqual
import Harness.Proofs.HighLinesSize
import Harness.Proofs.ProcessScrubQuiet
import Harness.Proofs.ProcessTransportAppFinishHistoryClose
import Harness.Proofs.ProcessTransportConnectTraceConfigure
import Harness.Proofs.ProcessTransportInitTraceCall
import Harness.Proofs.ProcessTransportPollTraceCalls
import Harness.Proofs.ProcessTransportPollTraceTail
import Harness.Proofs.ProcessTransportTraceSender

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.ProcessScrub
  (ServiceCallThrough serviceCallThrough serviceQuiet certQuiet Regular AtCall)
open _root_.Harness.Spec.ServiceSecurity (SetupOp)
open _root_.Harness.Proofs.Headline.Transport (Reach)
open JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
  (Pointer TraceObjectCall TraceTarget TraceStage pointer)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k n t : Nat} {s : Slot.CPU}

private theorem traceInitializer {a u : Slot.CPU} {j f ra i : Nat}
    {arg : Word} {op : SetupOp} (h : Pointer s a j arg) (push : Pushed a u f (pcAt ra))
    (edge : ServiceStep a u) (kind : TraceObjectCall op f arg) (target : TraceTarget i ra arg)
    (one : ServiceCallThrough) (offline : TlsTraceOffline)
    (run : ServiceTrace.Run r k t) (key : Main.bootKey r k ≠ none)
    (kn : k ≤ n) (nt : n ≤ t) (here : Boundary r n s)
    (state : Secure.Setup.State s i) (sp : stackPtr s = 0x103fef930)
    (site : TlsEntrySp.Direct j ra := by decide) (low : j < 0x4c6e := by decide)
    (ok : ProtectedOffset j := by decide) :
    ServiceTrace.Through (Regular r k t) (fun b => ¬ AtCall r b) n t fun m =>
      ∃ v, Boundary r m v ∧ TraceStage s v ra := by
  refine ServiceTrace.Through.bind
    (h.traceCall push edge kind target run key one kn nt here state sp site low ok) ?_
  rintro m _ mt _ ⟨l,_,rfl,after,pending,outer⟩
  have entry := h.call push
  have off : WithoutBio op.fn := by cases kind <;> decide

  have reach : Reach (AppWalk.config r k) {} := .initial
  refine ServiceTrace.Through.bind (offline run mt after reach pending outer off entry.frame.mapped) ?_
  rintro b _ bt _ ⟨v,_,back,same,ret,_⟩
  have popped := ret.back.2.trans entry.sp
  have kept := thenKept entry.saved ret.result.1
  have dist := Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_of_eq entry.dist)
  have delta := entry.delta.join ((ret.ordinary off.1).widen dist)
  have flags := entry.flags.then ret.flags
  have resumed := state.carry (.stable delta popped flags) ret.ready
    (ret.back.1.trans entry.frame.bank.top)
    ((kept 3 (by decide)).trans state.bx) (kept 14 (by decide)) (kept 5 (by decide))
  exact .inr ⟨b,Nat.le_refl _,bt,.empty,v,back,resumed,popped,kept,delta,flags,entry.same.trans same⟩

section
variable (one : ServiceCallThrough) (offline : TlsTraceOffline)
    (run : ServiceTrace.Run r k t) (key : Main.bootKey r k ≠ none)

include one offline run key in
private theorem traceStream (kn : k ≤ n) (nt : n ≤ t) (here : Boundary r n s)
    (p : Secure.Setup.State s 0x13d4) (sp : stackPtr s = 0x103fef930) :
    ServiceTrace.Through (Regular r k t) (fun b => ¬ AtCall r b) n t fun m =>
      ∃ v, Boundary r m v ∧ TraceStage s v 0x13e0 := by
  obtain ⟨a,h⟩ := pointer p 0x13db 0x100160130 (op := op13d4 p.wide)
    (pinned13d4 p.wide) p.rip rfl rfl (pos := Nat.zero_lt_succ _)
  have q := h.point
  obtain ⟨b,c⟩ := q.here.call q.bank.room 0x1ebaa 0x13e0 0x1d7ca
    (pinned13db q.wide) rfl rfl (by decide)
  have edge := ServiceStep.ofStep q.here (op13db q.wide)
    ⟨q.rip,q.bank.room⟩ (pinned13db q.wide) c.step (pos := Nat.zero_lt_succ _) (flow := by rw [c.rip]; decide)
  exact traceInitializer h c edge .stream .stream one offline run key kn nt here p sp

include one offline run key in
private theorem traceConfig (kn : k ≤ n) (nt : n ≤ t) (here : Boundary r n s)
    (p : Secure.Setup.State s 0x13e0) (sp : stackPtr s = 0x103fef930) :
    ServiceTrace.Through (Regular r k t) (fun b => ¬ AtCall r b) n t fun m =>
      ∃ v, Boundary r m v ∧ TraceStage s v 0x13ec := by
  obtain ⟨a,h⟩ := pointer p 0x13e7 0x1001602c0 (op := op13e0 p.wide)
    (pinned13e0 p.wide) p.rip rfl rfl (pos := Nat.zero_lt_succ _)
  have q := h.point
  obtain ⟨b,c⟩ := q.here.call q.bank.room 0x1f26f 0x13ec 0x1de83
    (pinned13e7 q.wide) rfl rfl (by decide)
  have edge := ServiceStep.ofStep q.here (op13e7 q.wide)
    ⟨q.rip,q.bank.room⟩ (pinned13e7 q.wide) c.step (pos := Nat.zero_lt_succ _) (flow := by rw [c.rip]; decide)
  exact traceInitializer h c edge .config .config one offline run key kn nt here p sp

include one offline run key in
private theorem traceRoots (kn : k ≤ n) (nt : n ≤ t) (here : Boundary r n s)
    (p : Secure.Setup.State s 0x13ec) (sp : stackPtr s = 0x103fef930) :
    ServiceTrace.Through (Regular r k t) (fun b => ¬ AtCall r b) n t fun m =>
      ∃ v, Boundary r m v ∧ TraceStage s v 0x13f8 := by
  obtain ⟨a,h⟩ := pointer p 0x13f3 0x100160390 (op := op13ec p.wide)
    (pinned13ec p.wide) p.rip rfl rfl (pos := Nat.zero_lt_succ _)
  have q := h.point
  obtain ⟨b,c⟩ := q.here.call q.bank.room 0x260f5 0x13f8 0x24cfd
    (pinned13f3 q.wide) rfl rfl (by decide)
  have edge := ServiceStep.ofStep q.here (op13f3 q.wide)
    ⟨q.rip,q.bank.room⟩ (pinned13f3 q.wide) c.step (pos := Nat.zero_lt_succ _) (flow := by rw [c.rip]; decide)
  exact traceInitializer h c edge .roots .roots one offline run key kn nt here p sp

end

theorem sequenceThrough (offline : TlsTraceOffline) : Init.SequenceThrough := by
  have one : ServiceCallThrough := serviceCallThrough ServiceTrace.advanceThrough serviceQuiet
  intro r k t i s run key ki it before p sp
  refine ServiceTrace.Through.bind
    (traceStream one offline run key ki it before p sp) ?_
  rintro m im mt _ ⟨a,mid,stream⟩
  refine ServiceTrace.Through.bind
    (traceConfig one offline run key (Nat.le_trans ki im) mt mid stream.state
      (stream.sp.trans sp)) ?_
  rintro n mn nt _ ⟨b,after,config⟩
  have first := stream.join config
  refine ServiceTrace.Through.bind
    (traceRoots one offline run key (by omega) nt after config.state
      (first.sp.trans sp)) ?_
  rintro l _ lt _ ⟨v,last,roots⟩
  exact .inr ⟨l,Nat.le_refl _,lt,.empty,v,last,first.join roots⟩

theorem post (online : TlsTraceOnline) (offline : TlsTraceOffline) : ServiceTrace.Post := by
  have advance : ServiceTrace.AdvanceThrough := ServiceTrace.advanceThrough
  have tx : TraceSendSegment := traceSendSegment advance certQuiet
  have opening : TracePollOpening := tracePollOpening advance certQuiet tx Poll.traceTailCallAbove
  have connected : TracePollOnline := tracePollOnline advance certQuiet tx Poll.traceTailCallAbove
  have configure : ConfigureThrough :=
    configureThrough serviceQuiet certQuiet ServiceTrace.dispatch tx opening
  have close : AppFinish.CleanClose := AppFinish.cleanClose serviceQuiet certQuiet tx connected
  have parse : HighHttp.ProtectedParser := HighHttp.protectedParser
    HighLines.equalWalk HighLines.sizeWalk HighLines.protectedEqual HighLines.protectedSizeAbove
  intro r k t j z root caller s loop wire run edge rest supply loaded posting sp reach
  exact HighPost.postOfCalls (sequenceThrough offline) configure close offline online parse
    run edge rest supply loaded posting sp reach

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS
