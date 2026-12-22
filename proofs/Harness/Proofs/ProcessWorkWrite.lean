import Harness.Proofs.ProcessWorkWriteDriver
import Harness.Proofs.ProcessWorkWriteGuarded

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2100000

namespace Harness.Proofs.ProcessWorkWrite
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open JobChannel.HTTPS.Agent JobChannel.Harness Harness.Spec.Headline
open ToolsShared (CPU)
open ProcessWorkspace
open ProcessResults (Live Entry Resume)
open JobChannel.HTTPS.Agent.ProcessWorkWrite (Opening openPath callFull)

variable {r : KernelRun} {k n i start : Nat} {s t u : CPU}
  {f : Frame} {a : Tools.Action} {live : Live} {cut : List ProcessWorkspace.Row → Prop}
  {first : ResultIO.Event} {ok : Bool}

private theorem afterOpen (d : Inputs r k n) (travel : Travel r k n i f a live cut)
    (tool : a.tool = .writeFile) (entry : Entry s f a) (op : Opening s t a)
    (lo : start ≤ first.resume) (now : live [first] first.resume u)
    (res : Resume r k n first t u 0x1929)
    (receipt : Noted r k n i first.issue (opening a ok))
    (reported : ProcessToolFiles.Reported r first.issue (k+n) (opening a ok)) :
    Ended r k n i a live cut start s := by
  have event := receipt.event (e := first) d res
  obtain ⟨kept,site,size⟩ := op.after res
  rcases openResult (l := first.resume) reported event.answer with ⟨no,neg⟩ | ⟨yes,fd⟩
  · subst ok
    have model : Workspace.invoke a {opened := false} = [opening a false] := invokeOpen tool false
    obtain ⟨events,covered⟩ := (single receipt event).complete model
    exact .inr ⟨[first],first.resume,u,lo,now,
      ⟨kept.slots entry.space,{opened := false},events,first,
        .inl ⟨rfl,rfl,kept.returned entry site,neg,res.result⟩⟩,covered⟩
  · subst ok
    have reg : gpr u 0 = (r.state first.resume).cpu.GPR[0] := BitVec.toInt_inj.mp res.result
    obtain ⟨b,path,called⟩ := callFull entry kept site (reg.trans fd) size
    have held : Held r k n a first [] := ⟨event,fd,by simp⟩
    have progress := beginWrites receipt event
    rcases travel.route now path with stopped | ⟨j,le,later⟩
    · exact .inl ⟨_,stopped,progress.cut tool⟩
    exact afterCall d travel tool entry called (Nat.le_trans lo le) later held progress

theorem replay (d : Inputs r k n) : Replay r k n := by
  intro i f a live cut j s travel tool now entry
  have empty : CoveredRows r k n i a [] False := ⟨{},.nil False.elim⟩
  obtain ⟨t,path,op⟩ := openPath entry tool
  rcases travel.route now path with stopped | ⟨p,jp,atOpen⟩
  · exact .inl ⟨[],stopped,empty⟩
  have file : ∀ h, p ≤ h → h < k+n → live [] h t →
      Kernel.Spec.Guarantees.ProcessView.Call Spec.Runtime.large r.state 1 h →
      ToolIO.FileNumber (r.state h) 1 := by
    intro h _ hi visit call
    exact fileNumber_of_arguments
      (d.openArgs hi call (travel.accepted visit) (travel.here visit) entry op)
  rcases travel.resume atOpen op.request (.inr (.inl op.nr)) file with
    stopped | ⟨h,ph,hi,visit,call,next⟩
  · exact .inl ⟨[],stopped,empty⟩
  have here := travel.here visit
  have acc := travel.accepted visit
  obtain ⟨ok,reported⟩ := chooseOpen d.two a (travel.past visit).lo hi call (here.rax.trans op.nr)
  have receipt : Noted r k n i h (opening a ok) :=
    note acc tool (d.openArgs hi call acc here entry op) (.inl rfl) (by trivial) reported
  rcases next with pending | ⟨l,u,res,last⟩
  · refine .inl ⟨[(h,1)],pending,{opened := ok},?_⟩
    rw [invokeOpen tool ok,List.map_cons]
    exact .cons receipt (.nil False.elim)
  · have hl : h < l := res.next.order
    exact afterOpen (first := ⟨h,l⟩) (start := j) d travel tool entry op
      (show j ≤ l by omega) last res receipt reported

theorem command (d : Inputs r k n) (visits : DirectVisits r k n)
    (format : ProcessResults.WriteFile.Format) : WriteCommand r k n :=
  Replay.command (@replay r k n d) visits format

theorem resultPath (d : Inputs r k n) : ResultPath r k n :=
  Replay.results (@replay r k n d)

theorem guarded (d : Inputs r k n) (format :
  ∀ {s : CPU} {f : Frame} {a : Tools.Action}, Tools.prepare f = some a → a.tool = .writeFile →
    (ProcessResults.WriteFile.Returned s a 0x192b → (gpr s 0).toInt < 0 →
      ∃ t, ProcessTools.Path ProcessTools.OffGate s t ∧ ProcessResults.Output s t (ResultIO.formatted a (.failed .openFile (gpr s 0).toInt))) ∧
    (ProcessResults.WriteFile.Returned s a 0x1956 →
      ((gpr s 14).toInt < 0 ∨ (gpr s 14).toInt = a.value.length) →
      ∃ t, ProcessTools.Path ProcessTools.OffGate s t ∧ ProcessResults.Output s t (ResultIO.formatted a (ProcessResults.WriteFile.afterClose (gpr s 14).toInt)))) :
    ProcessTools.GuardedBody r k n .writeFile := by
  intro i f a live j s session tool now entry
  rcases replay d (.guarded session tool) tool now entry with
    ⟨_,bad,_⟩ | ⟨es,l,t,le,here,out,_⟩
  · exact bad.elim
  obtain ⟨fail,close⟩ := format entry.prepared tool
  obtain ⟨slots,_,_,_,branches⟩ := out
  rcases branches with ⟨_,_,atOpen,neg,reg⟩ | ⟨_,_,_,_,atClose,_,_,val⟩
  · obtain ⟨u,route,done⟩ := fail atOpen (reg.symm ▸ neg)
    obtain ⟨m,more,last⟩ := session.route here route
    exact ⟨es,m,u,_,Nat.le_trans le more,last,done.earlier slots⟩
  · obtain ⟨u,route,done⟩ := close atClose val
    obtain ⟨m,more,last⟩ := session.route here route
    exact ⟨es,m,u,_,Nat.le_trans le more,last,done.earlier slots⟩

end Harness.Proofs.ProcessWorkWrite
