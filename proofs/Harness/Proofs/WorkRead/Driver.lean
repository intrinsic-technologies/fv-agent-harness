import Harness.Proofs.WorkRead.Guard
import Harness.Proofs.WorkRead.Slots
import Harness.Proofs.WorkRead.Prefix
import Harness.Proofs.ProcessWorkspaceSession
import Harness.Proofs.ProcessWorkspaceReceipt

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.WorkRead
open _root_.JobChannel.Harness
open Harness.Spec.Headline Harness.Spec.Runtime
open Harness.Proofs.ProcessWorkspace Harness.Proofs.ProcessToolFiles
open Kernel.Spec.Guarantees.ProcessView (Call)
open ProcessResults (Live Entry Request Resume Route SavedSlots)
open ToolsShared (CPU)

variable {r : KernelRun} {k n i j m pc : Nat} {f : Frame} {a : Tools.Action}
  {live : Live} {s t origin : CPU} {es : List ResultIO.Event} {e : ResultIO.Event}

structure Driver (r : KernelRun) (k n i : Nat) (f : Frame) (a : Tools.Action) (live : Live) (origin : CPU) : Prop where
  kernel : JobChannel.HTTPS.Agent.Kernel
  cov : r.Covered (k+n)
  session : Harness.Proofs.ProcessWorkspace.Session r k n i f a live origin
  tool : a.tool = .readFile
  service : Service r k n
  trap : OpenTrap
  errors : ErrorReplies

def Held (r : KernelRun) (k i : Nat) (f : Frame) (a : Tools.Action)
    (es : List ResultIO.Event) : Prop :=
  ∃ e ∈ es, ToolIO.Accepted r k e.issue i f a ∧ e.nr r = 4 ∧
    ToolIO.WorkPath (r.state e.issue) 1 (e.fd r) (Workspace.work a.first) ∧
    (r.state e.resume).cpu.GPR[0] = 2 ∧
    ∀ d ∈ es, d.nr r ∉ [5,23,25,28,29]

theorem Held.start (accepted : ToolIO.Accepted r k e.issue i f a)
    (call : ResultIO.FileCall r k e (.openFile 2 (Workspace.work a.first) {} 0))
    (two : (r.state e.resume).cpu.GPR[0] = 2) : Held r k i f a [e] := by
  have nr : e.nr r = 4 := call.1.1
  refine ⟨e,List.mem_cons_self,accepted,nr,call.1.2.1,two,?_⟩
  intro d hit
  obtain rfl := List.mem_singleton.mp hit
  rw [nr]
  decide

theorem Held.read (h : Held r k i f a es)
    (call : ResultIO.FileCall r k e (.read 2 8192)) :
    Held r k i f a (es ++ [e]) := by
  obtain ⟨openCall,mem,accepted,nr,path,two,kept⟩ := h
  refine ⟨openCall,List.mem_append_left _ mem,accepted,nr,path,two,?_⟩
  intro d hit
  rcases List.mem_append.mp hit with old | last
  · exact kept d old
  · have atE := List.mem_singleton.mp last
    rw [atE,show e.nr r = 0 from call.1.1]
    decide

theorem Held.record (h : Held r k i f a es) (kernel : JobChannel.HTTPS.Agent.Kernel)
    (cov : r.Covered j) (tool : a.tool = .readFile)
    (user : Kernel.Spec.Guarantees.ProcessView.User r.state j 1)
    (past : ProcessResults.Past r k j i f es) :
    OpenRecord r k j 1 (.read 2 8192) ∧ OpenRecord r k j 1 (.close 2) := by
  obtain ⟨e,mem,accepted,nr,path,two,kept⟩ := h
  have use := open_use (fd := 2) (e := e) kernel cov user past mem nr path
    (by rw [ResultIO.Event.code,two]; decide) (by rw [two]; rfl) (fun u hu _ => kept u hu)
  exact ⟨read_record (fd := 2) (want := 8192) (e := e) past accepted tool use,
    rfl,Workspace.work a.first,e.issue,use⟩

theorem Driver.record (d : Driver r k n i f a live origin) (h : Held r k i f a es)
    (now : live es j s) :
    OpenRecord r k j 1 (.read 2 8192) ∧ OpenRecord r k j 1 (.close 2) :=
  h.record d.kernel (d.cov.mono (d.session.bound now)) d.tool
    (d.session.here now).user (d.session.past now)

theorem Answer.number {op : Workspace.Op} {ok : Bool} (h : Answer r k n i j op ok) :
    ToolIO.FileNumber (r.state j) 1 := by
  obtain ⟨_,_,issued,_⟩ := h.receipt
  exact fileNumber_of_arguments (op := op) issued.2.2

theorem Driver.call (d : Driver r k n i f a live origin) (now : live es j s)
    (req : Request s pc) {op : Workspace.Op}
    (answer : ∀ {h}, live es h s → Issue r k n i h f a s → ∃ ok, Answer r k n i h op ok) :
    Stopped r k n i (eventRows es) ∨
    ∃ h ok, j ≤ h ∧ Issue r k n i h f a s ∧ Answer r k n i h op ok ∧
      (Stopped r k n i (eventRows es ++ [(h,1)]) ∨
        ∃ l t, Resume r k n ⟨h,l⟩ s t pc ∧ live (es ++ [⟨h,l⟩]) l t) := by
  have issued {h} (cur : live es h s) (hi : h < k+n) (call : Call large r.state 1 h) :
      Issue r k n i h f a s :=
    ⟨(d.session.past cur).lo,hi,call,d.session.here cur,d.session.accepted cur,d.tool⟩
  have number := fun h (_ : j ≤ h) (hi : h < k+n) (cur : live es h s)
      (call : Call large r.state 1 h) =>
    (answer cur (issued cur hi call)).elim (fun _ ack => ack.number)
  rcases d.session.resume now req number with stop | ⟨h,lo,hi,cur,call,rest⟩
  · exact .inl stop
  have issue := issued cur hi call
  obtain ⟨ok,ack⟩ := answer cur issue
  exact .inr ⟨h,ok,lo,issue,ack,rest⟩

theorem Driver.finished (d : Driver r k n i f a live origin) (now : live es j s)
    (slots : SavedSlots origin s) (reply : Reply s) : rows r k n (i+1) = eventRows es := by
  obtain ⟨t,_,path,out⟩ := reply
  rcases d.session.route now (routeOfPath path) with stop | ⟨_,_,endVisit⟩
  · exact stop.1
  · exact d.session.finish endVisit (out.earlier slots)

theorem rows_snoc (es : List ResultIO.Event) (e : ResultIO.Event) :
    eventRows (es ++ [e]) = eventRows es ++ [(e.issue,1)] := by
  rw [eventRows,List.map_append]; rfl

end JobChannel.HTTPS.Agent.WorkRead
