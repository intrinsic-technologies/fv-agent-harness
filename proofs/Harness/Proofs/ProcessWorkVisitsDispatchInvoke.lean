import Harness.Proofs.ProcessWorkVisitsDispatchCaller
import Harness.Proofs.ProcessResultsPrologueSpec
import Harness.Proofs.ProcessResultsEntry
import Harness.Proofs.ProcessResultsDispatchTrace
import Harness.Proofs.ProcessResultsDispatchReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Harness.Spec.Runtime ToolsShared
open _root_.JobChannel.Harness
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (User)
open ProcessResults (Prologue BeforeInvoke Past PartialReply rejectMessage selectToolTraced)

variable {r : KernelRun} {k n i j u : Nat} {main : CPU} {f : Frame}

theorem invokeAt (prologue : Prologue) (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (motion : Follows r k n 1) (before : BeforeInvoke main f) (argv : ArgvWords main.external)
    (ret : memLoad main.external 0x103feffb8 64 = pcAt 0x13) (active : Active r j 1 main)
    (past : Past r k j i f []) (le : j ≤ u) (hi : u ≤ k+n) (user : User r.state u 1) :
    InvokeAt r k n i j u f main := by
  obtain ⟨who,hist,_⟩ := pv.pipes
  have w : Invoke.Watch r k n u :=
    ⟨kernel,cov,motion,⟨who,command_issues kernel cov hist⟩,hi,user⟩
  have start : Invoke.Reached r k i j u f j main :=
    ⟨Nat.le_refl _,le,fun _ lo lt => False.elim (Nat.not_lt.mpr lo lt),past,active⟩
  obtain ⟨origin,inv⟩ := prologue before
  rcases start.ordinary w inv.path with cut | ⟨p,_,setup⟩
  · exact .inl cut
  obtain ⟨x,path,choice⟩ := inv.setup.choice
  rcases setup.parser w path choice.toSelected with cut | ⟨q,_,atChoice⟩
  · exact .inl cut
  have saved := InvokeSaved.start argv ret inv.caller inv.sp inv.args inv.changed
  have height : (stackPtr origin).toNat = 0x103fefeb0 := by rw [inv.sp]; rfl
  have buf : PartialReply x [] := inv.buf.emptyMove choice.memory (by
    rw [height]
    unfold ParserArea
    intros; omega)
  cases parsed : Tools.prepare f with
  | none =>
    have ip := choice.ip
    rw [parsed] at ip
    have site : Binary.Site ToolsElf.dispatchCode x 0x199b :=
      ⟨choice.ready,ip,wide,buf.image.code ToolsElf.dispatchFound⟩
    have room : ToolsShared.Room x := by
      rw [ToolsShared.Room,choice.sp,inv.sp]
      decide
    obtain ⟨t,denial,out⟩ := rejectMessage site buf room
    have slots := (saved.parser choice.sp choice.memory).1
    have reply := out.output (slots.room inv.caller.space) (by decide)
    exact atChoice.rejected w parsed denial (reply.earlier slots) saved
  | some a =>
    obtain ⟨site,tag⟩ := choice.input parsed
    obtain ⟨t,cursor,regs,y,go,tail⟩ := selectToolTraced a.tool site tag
    have dest := choice.target parsed cursor regs
    have atEntry := (saved.parser dest.sp dest.memory).2
    have low : 0x103ef0408 ≤ (stackPtr t).toNat := by rw [atEntry.sp]; decide
    have bp : gpr t 5 = stackPtr t + 0xc0 := by
      rw [dest.bp,inv.bp,atEntry.sp] <;> rfl
    have entry := ProcessResults.Entry.ofVerdict dest.verdict parsed cursor.ready cursor.rip
      (buf.same cursor.mem) low atEntry.caller.space bp
    exact atChoice.accepted w choice.toSelected go tail entry atEntry

end JobChannel.HTTPS.Agent.ProcessTools.Main
