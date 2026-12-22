import Harness.Proofs.ProcessWorkWriteReceipts

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1700000

namespace Harness.Proofs.ProcessWorkWrite
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open JobChannel.HTTPS.Agent JobChannel.Harness Harness.Spec.Headline
open ToolsShared (CPU)
open ProcessWorkspace
open ProcessResults (Live Entry)
open JobChannel.HTTPS.Agent.ProcessWorkWrite (Closing CleanPath)

def Ended (r : KernelRun) (k n i : Nat) (a : Tools.Action) (live : Live)
    (cut : List ProcessWorkspace.Row → Prop) (start : Nat) (s : CPU) : Prop :=
  (∃ xs, cut xs ∧ CoveredRows r k n i a xs False) ∨
    ∃ es l t, start ≤ l ∧ live es l t ∧ Returned r k n s t a es ∧
      CoveredRows r k n i a (eventRows es) True

variable {r : KernelRun} {k n i start j : Nat} {s t u : CPU}
  {f : Frame} {a : Tools.Action} {live : Live} {cut : List ProcessWorkspace.Row → Prop}
  {first : ResultIO.Event} {middle : List ResultIO.Event} {value : Int}

theorem closePath (d : Inputs r k n) (travel : Travel r k n i f a live cut)
    (tool : a.tool = .writeFile) (entry : Entry s f a) (lo : start ≤ j)
    (now : live (first :: middle) j t) (path : CleanPath t u) (op : Closing s u value)
    (held : Held r k n a first middle) (endWrites : Completed r k n i a first middle value) :
    Ended r k n i a live cut start s := by
  rcases travel.route now path with stopped | ⟨p,jp,atClose⟩
  · exact .inl ⟨_,stopped,endWrites.cut tool⟩
  have guard : WriteTrap u := .inr (.inr ⟨op.nr,op.fd⟩)
  have file : ∀ h, p ≤ h → h < k+n → live (first :: middle) h u →
      Kernel.Spec.Guarantees.ProcessView.Call Spec.Runtime.large r.state 1 h →
      ToolIO.FileNumber (r.state h) 1 := by
    intro h _ hi visit _
    have here := travel.here visit
    have work := (held.use d hi here (travel.past visit)).1
    exact fileNumber_of_arguments (closeArgs here op work)
  rcases travel.resume atClose op.request guard file with stopped | ⟨h,ph,hi,visit,call,next⟩
  · exact .inl ⟨_,stopped,endWrites.cut tool⟩
  have here := travel.here visit
  obtain ⟨work,used⟩ := held.use d hi here (travel.past visit)
  obtain ⟨ok,reported⟩ := chooseClose (r := r) (j := h) (k := k) (n := n)
  have receipt : Noted r k n i h ⟨.close 2,ok⟩ :=
    note (travel.accepted visit) tool (closeArgs here op work) (.inr (.inr rfl))
      ⟨rfl,_,_,used⟩ reported
  rcases next with pending | ⟨l,v,res,last⟩
  · exact .inl ⟨_,pending,endWrites.pending tool receipt⟩
  have event := receipt.event (e := ⟨h,l⟩) d res
  obtain ⟨kept,site,saved⟩ := op.after res
  obtain ⟨ns,aligned,ret,shape⟩ := endWrites
  obtain ⟨events,covered⟩ := (aligned.push receipt event).complete (invokeWrites tool ns ok)
  have hl : h < l := res.next.order
  exact .inr ⟨_,l,v,by omega,last,
    ⟨kept.slots entry.space,{chunks := ns,closed := ok},events,first,.inr ⟨rfl,middle,⟨h,l⟩,rfl,kept.returned entry site,
      held.code,saved.trans ret,by rw [saved]; exact shape⟩⟩,covered⟩

end Harness.Proofs.ProcessWorkWrite
