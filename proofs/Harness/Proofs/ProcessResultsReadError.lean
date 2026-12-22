import Harness.Proofs.ProcessResultsReadErrorTrace
import Harness.Proofs.ProcessResultsReadEnd
import Harness.Proofs.WorkRead.BodySpec
import Harness.Proofs.ResultErrorGuardSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

namespace JobChannel.HTTPS.Agent.ProcessResults.ReadFile
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness
open ToolsEffects (body1d87 body1d87Found body1e7f body1e7fFound)
open ResultIO (formatted)

variable {s t : CPU} {a : Tools.Action} {ret : Nat} {xs : Bytes}

private theorem stack (h : Path a s) (image : Loaded s.external) :
    DataWritable s (pushAddr s) 8 := by
  have lo := h.room.push
  have bound := h.low
  have hi := h.room.2
  exact image.write (.inr (by omega))

private theorem save (h : Path a s) (err : ErrorReturn s t ret xs) : SavedSlots s t := by
  have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have flag : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have lo := h.low
  refine .ofChange h.space (err.keep 4 (by decide)) err.frame ?_
  unfold errorFootprint resetFields Spills SpanAt
  intros; omega

theorem denied (failed : WorkRead.FailedOpen) (error : GuardedErrorCall)
    (path : Path a s) (pos : Binary.Site body1d87 s 0x1d9c)
    (buf : PartialReply s []) (flag : gpr s 15 = 0) (neg : (gpr s 0).toInt < 0) :
    ∃ t, Guard s t ∧ Output s t (formatted a (.failed .openFile (gpr s 0).toInt)) := by
  have sign : (gpr s 0).msb = true := by
    cases eq : (gpr s 0).msb with
    | true => rfl
    | false => rw [BitVec.toInt_eq_toNat_of_msb eq] at neg; omega
  obtain ⟨p,⟨_,l,r⟩,site,mem,name,arg,zero,sp,_⟩ := failed pos buf.image sign
  have ctx := path.same sp mem
  have empty := buf.same mem
  obtain ⟨u,call⟩ := callOpenError site (stack ctx empty.image)
  obtain ⟨b,out,guard⟩ := error (name := "open") call (by decide) ctx.room
    (Nat.le_trans (by decide) ctx.low) (.fit empty) (by rw [name]; exact .nameopen)
    arg (ctx.string empty.image) (Nat.le_trans ctx.length (by decide))
  have code : Binary.Site body1e7f b 0x1ed1 :=
    ⟨out.ready,out.rip,wide,out.buf.descriptor.image.code body1e7fFound⟩
  obtain ⟨t,route,result⟩ := finishOpenError code out.buf
    ((out.keep 15 (by decide)).trans (zero.trans flag))
  have off : ProcessTools.OffGate p := by rw [ProcessTools.OffGate,site.rip]; decide
  exact ⟨t,(((guardLocal l).join (guardLocal r)).join (.cons off call.trace guard)).join route,
    result.earlier ((SavedSlots.same sp mem).trans (save ctx out))⟩

theorem failed (args : WorkRead.ResetArgs) (failedRead : WorkRead.FailedRead) (error : GuardedErrorCall)
    (path : Path a s) (pos : Binary.Site body1d87 s 0x1dca) (buf : Descriptor s) :
    ∃ t, Guard s t ∧ Output s t (formatted a (.failed .read (gpr s 13).toInt)) := by
  obtain ⟨p,before,ptr,saved,sp,_⟩ := args pos
  have ctx := path.same sp before.mem
  have d : Descriptor p := by
    refine ⟨?_,?_,?_⟩ <;> rw [before.mem]
    exact buf.image
    exact buf.ptr
    exact buf.cap
  obtain ⟨u,call⟩ := callReset before.toSite (stack ctx d.image)
  obtain ⟨b,reset⟩ := d.reset ctx.room ptr call (by decide)
  have bp : stackPtr b = stackPtr p := by change gpr b 4 = _; rw [reset.regs]; rfl
  have ctx' := ctx.reset bp reset.frame
  have keep : SavedSlots p b := by
    have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
    have flag : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
    have lo := ctx.low
    refine .ofChange ctx.space bp reset.frame ?_
    unfold resetFootprint resetFields Spills SpanAt
    intros; omega
  obtain ⟨c,after,name,arg,sp',_⟩ := failedRead
    ⟨reset.ready,reset.rip,wide,reset.buf.image.code body1d87Found⟩
  have value : gpr c 6 = gpr s 13 := by rw [arg,reset.regs,saved]
  have now := ctx'.same sp' after.mem
  have empty := reset.buf.same after.mem
  obtain ⟨v,invoke⟩ := callReadError after.toSite (stack now empty.image)
  obtain ⟨m,out,guard⟩ := error (name := "read") invoke (by decide) now.room
    (Nat.le_trans (by decide) now.low) (.fit empty) (by rw [name]; exact .nameread)
    value (now.string empty.image) (Nat.le_trans now.length (by decide))
  obtain ⟨t,route,result⟩ := finishReadError
    ⟨out.ready,out.rip,wide,out.buf.descriptor.image.code body1d87Found⟩ out.buf
  have pre : ProcessTools.OffGate p := by rw [ProcessTools.OffGate,before.rip]; decide
  have post : ProcessTools.OffGate c := by rw [ProcessTools.OffGate,after.rip]; decide
  have cleared : Guard s b :=
    (guardLocal before.route).join (.cons pre call.trace (guardLocal reset.path))
  have kept := (SavedSlots.same sp before.mem).trans keep
  exact ⟨t,((cleared.join (guardLocal after.route)).join (.cons post invoke.trace guard)).join route,
    result.earlier ((kept.trans (.same sp' after.mem)).trans (save now out))⟩

theorem guardedErrors (badOpen : WorkRead.FailedOpen) (reset : WorkRead.ResetArgs)
    (badRead : WorkRead.FailedRead) (error : GuardedErrorCall) : GuardedErrors :=
  ⟨fun path pos buf flag neg => denied badOpen error path pos buf flag neg,
    fun path pos buf => failed reset badRead error path pos buf⟩

theorem GuardedErrors.replies (h : GuardedErrors) : WorkRead.ErrorReplies := by
  constructor
  · intro a s ctx pos buf flag neg
    obtain ⟨f,prepared⟩ := ctx.prepared
    obtain ⟨t,route,result⟩ := h.denied
      (Path.ofPrepared prepared ctx.first ctx.low ctx.space) pos buf flag neg
    exact ⟨t,_,route,result⟩
  · intro a s xs ctx pos buf _
    obtain ⟨f,prepared⟩ := ctx.prepared
    obtain ⟨t,route,result⟩ := h.failed
      (Path.ofPrepared prepared ctx.first ctx.low ctx.space) pos buf.descriptor
    exact ⟨t,_,route,result⟩

end JobChannel.HTTPS.Agent.ProcessResults.ReadFile
