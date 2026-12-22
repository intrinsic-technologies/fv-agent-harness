import Harness.Proofs.ProcessWorkWriteClose

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

namespace Harness.Proofs.ProcessWorkWrite
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open JobChannel.HTTPS.Agent JobChannel.Harness Harness.Spec.Headline
open ToolsShared (CPU)
open ProcessWorkspace
open ProcessResults (Live Entry)
open JobChannel.HTTPS.Agent.ProcessWorkWrite (Called Loop)

variable {r : KernelRun} {k n i start : Nat} {s b : CPU}
  {f : Frame} {a : Tools.Action} {live : Live} {cut : List ProcessWorkspace.Row → Prop}
  {first : ResultIO.Event}

theorem writeLoop (d : Inputs r k n) (travel : Travel r k n i f a live cut)
    (tool : a.tool = .writeFile) (entry : Entry s f a) (called : Called s b a)
    (fuel : Nat) : ∀ {j o t middle},
    a.value.length - o ≤ fuel → start ≤ j →
    live (first :: middle) j t → Loop b t a o 0x1060 →
    Held r k n a first middle → Progress r k n i a (first :: middle) o →
    Ended r k n i a live cut start s := by
  induction fuel with
  | zero =>
    intro j o t middle bound _ _ loop _ _
    have more := loop.more
    omega
  | succ fuel ih =>
    intro j o t middle bound lo now loop held progress
    have more := loop.more
    have nz : a.value.drop o ≠ [] :=
      List.length_pos_iff.mp (by rw [List.length_drop]; omega)
    obtain ⟨u,path,op⟩ := loop.offer called entry
    rcases travel.route now path with stopped | ⟨p,jp,atWrite⟩
    · exact .inl ⟨_,stopped,progress.cut tool⟩
    have file : ∀ h, p ≤ h → h < k+n → live (first :: middle) h u →
        Kernel.Spec.Guarantees.ProcessView.Call Spec.Runtime.large r.state 1 h →
        ToolIO.FileNumber (r.state h) 1 := by
      intro h _ hi visit _
      have here := travel.here visit
      have work := (held.use d hi here (travel.past visit)).1
      exact fileNumber_of_arguments (writeArgs here op work 0)
    rcases travel.resume atWrite op.request (.inl op.nr) file with
      stopped | ⟨h,ph,hi,visit,call,next⟩
    · exact .inl ⟨_,stopped,progress.cut tool⟩
    have here := travel.here visit
    have past := travel.past visit
    obtain ⟨work,used⟩ := held.use d hi here past
    obtain ⟨m,le,reported⟩ := chooseChunk d.history past.lo call (writeArgs here op work 0) nz
    have receipt : Noted r k n i h (chunk (a.value.drop o) m) :=
      note (travel.accepted visit) tool (writeArgs here op work m) (writeShape a o m le)
        ⟨rfl,_,_,used⟩ reported
    rcases next with pending | ⟨l,v,res,last⟩
    · exact .inl ⟨_,pending,progress.pending tool nz le receipt⟩
    have event := receipt.event (e := ⟨h,l⟩) d res
    have hl : h < l := res.next.order
    have lower : start ≤ l := by omega
    have keep := held.push (e := ⟨h,l⟩) (show (r.state h).cpu.GPR[0].toNat = 1 by
      rw [here.rax,op.nr]; rfl)
    have resumed := op.resume res
    rcases chunkResult (l := l) reported event.answer with ⟨zero,neg⟩ | ⟨pos,answer,_⟩
    · subst m
      have failed := progress.failure nz receipt event neg
      obtain ⟨w,toClose,closing⟩ := resumed.failed called (d.noRetry event res op.nr)
        (by rw [res.result]; exact neg)
      rw [res.result] at closing
      exact closePath d travel tool entry lower last toClose closing keep failed
    · have total : o + m ≤ a.value.length := by
        have lim := Nat.le_trans le (Nat.min_le_left _ _)
        rw [List.length_drop] at lim
        omega
      have step := progress.step nz pos le receipt event
      rw [List.cons_append] at last step
      obtain ⟨w,after,again⟩ := resumed.success called entry (res.result.trans answer) pos total
      rcases again with short | ⟨done,closing⟩
      · rcases travel.route last after with stopped | ⟨q,lq,continueAt⟩
        · exact .inl ⟨_,stopped,step.cut tool⟩
        exact ih (j := q) (o := o+m) (t := w) (middle := middle ++ [(⟨h,l⟩ : ResultIO.Event)])
          (by omega) (Nat.le_trans lower lq) continueAt short keep step
      · rw [done] at step
        have complete := Progress.success (first := first) (middle := middle ++ [⟨h,l⟩]) step
        exact closePath d travel tool entry lower last after closing keep complete

theorem afterCall {j : Nat} (d : Inputs r k n) (travel : Travel r k n i f a live cut)
    (tool : a.tool = .writeFile) (entry : Entry s f a) (called : Called s b a)
    (lo : start ≤ j) (now : live [first] j b) (held : Held r k n a first [])
    (progress : Progress r k n i a [first] 0) :
    Ended r k n i a live cut start s := by
  by_cases empty : a.value = []
  · obtain ⟨t,path,op⟩ := called.empty empty
    have len : a.value.length = 0 := by rw [empty]; rfl
    have complete : Completed r k n i a first [] a.value.length :=
      Progress.success (by rw [len]; exact progress)
    rw [len,Int.natCast_zero] at complete
    exact closePath d travel tool entry lo now path op held complete
  · obtain ⟨t,path,loop⟩ := called.start entry empty
    rcases travel.route now path with stopped | ⟨l,le,later⟩
    · exact .inl ⟨_,stopped,progress.cut tool⟩
    exact writeLoop d travel tool entry called a.value.length (o := 0)
      (by omega) (Nat.le_trans lo le) later loop held progress

end Harness.Proofs.ProcessWorkWrite
