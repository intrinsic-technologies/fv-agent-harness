import Harness.Proofs.ProcessResultsSlots
import Harness.Proofs.ProcessWorkWriteGuard
import Harness.Proofs.ProcessWorkWriteResult
import Harness.Proofs.ProcessWorkWriteSpec
import Harness.Proofs.ProcessWorkspaceSession

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace Harness.Proofs.ProcessWorkWrite

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open JobChannel.HTTPS.Agent JobChannel.Harness Harness.Spec.Headline Harness.Spec.Runtime
open ToolsShared ProcessWorkspace
open ProcessResults (Live Entry Past Request Route Resume)
open Kernel.Spec.Guarantees.ProcessView (Call)

def WriteTrap (s : CPU) : Prop :=
  gpr s 0 = 1 ∨ gpr s 0 = 4 ∨ (gpr s 0 = 5 ∧ gpr s 7 = 2)

structure Travel (r : KernelRun) (k n i : Nat) (f : Frame) (a : Tools.Action)
    (live : Live) (cut : List ProcessWorkspace.Row → Prop) : Prop where
  past : ∀ {es j s}, live es j s → Past r k j i f es
  accepted : ∀ {es j s}, live es j s → ToolIO.Accepted r k j i f a
  here : ∀ {es j s}, live es j s → ProcessTools.Sample r j 1 s
  route : ∀ {es j s t}, live es j s → ProcessTools.Path ProcessTools.OffGate s t →
    cut (eventRows es) ∨ ∃ l, j ≤ l ∧ live es l t
  resume : ∀ {es j s pc}, live es j s → Request s pc → WriteTrap s →
    (∀ h, j ≤ h → h < k+n → live es h s → Call large r.state 1 h →
      ToolIO.FileNumber (r.state h) 1) →
    cut (eventRows es) ∨
    ∃ h, j ≤ h ∧ h < k+n ∧ live es h s ∧ Call large r.state 1 h ∧
      (cut (eventRows es ++ [(h,1)]) ∨
        ∃ l t, Resume r k n ⟨h,l⟩ s t pc ∧ live (es ++ [⟨h,l⟩]) l t)

def CoveredRows (r : KernelRun) (k n i : Nat) (a : Tools.Action)
    (xs : List ProcessWorkspace.Row) (full : Prop) : Prop :=
  ∃ c, Matches r k (k+n) full xs ((Workspace.invoke a c).map (.direct i))

def Replay (r : KernelRun) (k n : Nat) : Prop :=
  ∀ {i f a live cut j s}, Travel r k n i f a live cut → a.tool = .writeFile →
    live [] j s → Entry s f a →
    (∃ xs, cut xs ∧ CoveredRows r k n i a xs False) ∨
      ∃ es l t, j ≤ l ∧ live es l t ∧ Returned r k n s t a es ∧
        CoveredRows r k n i a (eventRows es) True

variable {r : KernelRun} {k n i : Nat} {f : Frame} {a : Tools.Action} {live : Live}
  {xs : List ProcessWorkspace.Row} {es : List ResultIO.Event} {s t : CPU}

theorem Travel.results (h : ProcessResults.Session r k n i f a live) :
    Travel r k n i f a live (fun _ => False) := by
  refine ⟨h.past,h.accepted,h.here,fun here path => .inr (h.route here (JobChannel.HTTPS.Agent.ProcessWorkWrite.route path)),?_⟩
  intro es j s pc now req _ _
  obtain ⟨e,t,le,here,ret,after⟩ := h.resume now req
  have lt := ret.next.order
  have hi := ret.hi
  exact .inr ⟨e.issue,le,by omega,here,ret.call,.inr ⟨e.resume,t,ret,after⟩⟩

theorem Replay.results (replay : Replay r k n) : ResultPath r k n := by
  intro i f a live j s session tool start entry
  rcases replay (.results session) tool start entry with ⟨_,bad,_⟩ | ⟨es,l,t,le,last,out,_⟩
  · exact bad.elim
  · exact ⟨es,l,t,le,last,out⟩

private theorem weaken {p q : Prop} {qs : List Workspace.Request}
    (h : Matches r k (k+n) p xs qs) (imp : q → p) : Matches r k (k+n) q xs qs := by
  induction h with
  | nil done => exact .nil fun full => done (imp full)
  | cons receipt _ ih => exact .cons receipt ih

theorem atCut (h : Stopped r k n i xs) (m : CoveredRows r k n i a xs False) :
    Invocation r k n i a := by
  obtain ⟨c,proof⟩ := m
  refine ⟨c,?_⟩
  rw [h.1]
  exact weaken proof h.2

theorem Returned.formats (out : Returned r k n s t a es)
    (format : ProcessResults.WriteFile.Format) (entry : Entry s f a) (tool : a.tool = .writeFile) :
    ∃ u result, Route t u ∧ ProcessResults.Output s u result := by
  obtain ⟨fail,close⟩ := format entry.prepared tool
  obtain ⟨slots,_,_,_,branches⟩ := out
  rcases branches with ⟨_,_,atOpen,neg,reg⟩ | ⟨_,_,_,_,atClose,_,_,val⟩
  · obtain ⟨u,route,done⟩ := fail atOpen (reg.symm ▸ neg)
    exact ⟨u,_,route,done.earlier slots⟩
  · obtain ⟨u,route,done⟩ := close atClose val
    exact ⟨u,_,route,done.earlier slots⟩

theorem Replay.command (replay : Replay r k n) (visits : DirectVisits r k n)
    (format : ProcessResults.WriteFile.Format) : WriteCommand r k n := by
  intro i f a received prepared tool
  rcases visits i f a received prepared (by rw [tool]; decide) with cut | ⟨live,j,s,h,start,entry⟩
  · exact atCut cut ⟨{},.nil False.elim⟩
  have travel : Travel r k n i f a live (Stopped r k n i) :=
    ⟨h.past,h.accepted,h.here,fun here path => h.route here (JobChannel.HTTPS.Agent.ProcessWorkWrite.route path),
      fun here req _ => h.resume here req⟩
  rcases replay travel tool start entry with ⟨_,cut,m⟩ | ⟨es,l,t,_,here,out,c,m⟩
  · exact atCut cut m
  obtain ⟨u,_,path,output⟩ := out.formats format entry tool
  rcases h.route here path with cut | ⟨_,_,endVisit⟩
  · exact atCut cut ⟨c,weaken m (fun _ => trivial)⟩
  · refine ⟨c,?_⟩
    rw [h.finish endVisit output]
    exact weaken m (fun _ => trivial)

end Harness.Proofs.ProcessWorkWrite
