import Harness.Proofs.ProcessToolsMainSend
import Harness.Proofs.ProcessToolsMainTravel
import Harness.Proofs.ProcessResultsMainSpec
import Harness.Proofs.ProcessWorkVisitsDispatchSpec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Attribution Call User)
open Harness.Spec.Headline Harness.Spec.Runtime
open ToolsShared (CPU)
open _root_.JobChannel.Harness (Frame)

variable {r : KernelRun} {k j l u n i : Nat} {who : Attribution}
    {s main origin : CPU} {f : Frame}

def Replied (r : KernelRun) (k n i u : Nat) (f : Frame) : Prop :=
  (CommandVisit r k u ∧ ToolIO.Current r k u i f ∧
    (u < k+n → Call large r.state 1 u → ParentCall r k u ∧ ProcessView.nr r.state u ∈ [1,25] ∧
      ¬ ToolIO.FileNumber (r.state u) 1)) ∨
  ∃ l b, k ≤ l ∧ l ≤ u ∧ ToolIO.Current r k l i f ∧
    InputFlow r k l (ToolIO.frames r k (l-k)) b

private theorem atRestart (active : Active r j 1 s) (prior : Channels r k j)
    (lo : k ≤ j) (le : j ≤ u) (now : ToolIO.Current r k j i f)
    (after : AfterWrite s) (kernel : Kernel) (first : FirstUser r.state k)
    (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (motion : Follows r k n 1) (owns : CommandIssues r k n who)
    (hi : u ≤ k+n) (target : User r.state u 1) :
    Replied r k n i u f := by
  generalize dist : u-j = fuel
  induction fuel using Nat.strongRecOn generalizing j s with
  | ind d ih =>
    obtain ⟨z,path,stop | write | ⟨frame,site,count⟩⟩ := after
    · obtain ⟨view,q,only⟩ := exitPath kernel cov pv motion owns hi target lo le active path stop
      refine .inl ⟨view,current_later now q.same,?_⟩
      intro before call
      obtain ⟨parent,num,none⟩ := only before call
      exact ⟨parent,by rw [num]; decide,none⟩
    · rcases travel kernel cov motion owns hi target lo le active path with
        ⟨view,q,miss⟩ | ⟨m,upper,q,atWrite⟩
      · exact .inl ⟨view,current_later now q.same,fun h call => (miss h call).elim⟩
      have channels := q.channels prior
      have lower := Nat.le_trans lo q.le
      have current := current_later now q.same
      rcases Nat.eq_or_lt_of_le upper with eq | lt
      · subst m
        refine .inl ⟨.inl ⟨z,atWrite,write.off⟩,current,?_⟩
        intro before call
        obtain ⟨parent,num,none⟩ :=
          (write.issue kernel first cov pv lower before atWrite channels).1 call
        exact ⟨parent,by rw [num]; decide,none⟩
      obtain ⟨l,bound,next⟩ := nextTo kernel cov hi atWrite.user lt target
      obtain ⟨only,more⟩ := write.issue kernel first cov pv lower (Nat.lt_of_lt_of_le lt hi)
        atWrite channels
      have later := next.order
      have top := Nat.le_trans bound hi
      obtain ⟨b,again,go⟩ := more l top next
      have same := taken_same owns next.start next.away (Nat.le_of_lt later) top (by
        intro call _ bad
        have one := (only call).2.1
        omega)
      have kept := channels.next next (by
        intro call
        obtain ⟨parent,one,_⟩ := only call
        exact ⟨parent,by omega⟩)
      have advance := q.le
      exact ih (u-l) (by omega) again kept (by omega) bound (current_later current same) go rfl
    obtain ⟨x,more,read⟩ := restartInput frame.regs frame.buf site count now.2.2
    exact .inr ⟨j,s,lo,le,now,active,prior,x,path.join more,.inr (.inl read)⟩

theorem InvokeSaved.reply {result} (saved : InvokeSaved main origin) (regs : Registers main)
    (header : ProcessResults.GuardedHeader) (out : ProcessResults.Output origin s result)
    (active : Active r j 1 s) (prior : Channels r k j)
    (lo : k ≤ j) (le : j ≤ u) (now : ToolIO.Current r k j i f)
    (kernel : Kernel) (first : FirstUser r.state k) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (motion : Follows r k n 1) (owns : CommandIssues r k n who)
    (hi : u ≤ k+n) (target : User r.state u 1) :
    Replied r k n i u f := by
  obtain ⟨t,path,trap,buf,sp,bp,flag,argv,ret,base,cap⟩ :=
    header out saved.caller saved.sp regs.bp saved.args
  have outer : Outer t :=
    ⟨buf.image,sp.trans regs.sp,bp.trans regs.bp,ret.trans saved.ret,saved.argv.move argv⟩
  have full : Registers t := ⟨outer,cap,base.trans regs.base⟩
  have write : Writing t := ⟨⟨full,buf⟩,.inl ⟨_,trap,flag⟩⟩
  exact atRestart active prior lo le now ⟨t,path,.inr (.inl write)⟩ kernel first cov pv motion
    owns hi target

end JobChannel.HTTPS.Agent.ProcessTools.Main
