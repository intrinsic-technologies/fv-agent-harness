import Harness.Proofs.ProcessResultsPut
import Harness.Proofs.ProcessResultsStringAppend
import Harness.Proofs.ProcessResultsStringLength

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsElf (strCode strFound)
open Controller (word natWord)

variable {s t u : CPU} {src : Word} {bs xs : Bytes}

structure StringResult (s t : CPU) (out : Bytes) : Prop where
  path : ToolsTrace.LocalPath strCode s t
  site : Binary.Site strCode t 0x1206
  buf : PartialReply t out
  frame : Changed s.external t.external (putChanges s)
  keep : Keep s t [0,1,2,8,9,10]

theorem putString (site : Binary.Site strCode s 0x11ab)
    (h : StringArgs s src (bump replyBufferAddr xs.length) bs)
    (ptr : gpr s 7 = 0x10000c000) (old : PartialReply s xs)
    (small : xs.length < 16384) (fits : xs.length + bs.length ≤ 16384) :
    ∃ t, StringResult s t (xs ++ bs) := by
  have stack := h.stack
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have start := bump_nat replyBufferAddr xs.length (by omega)
  have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have addr : (0x10000c000 : Word).toNat = 0x10000c000 := rfl
  have cap : (0x10000c010 : Word).toNat = 0x10000c010 := rfl
  have flag : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  obtain ⟨a,copy⟩ := appendString site h ptr old.count old.cap old.pointer small fits
  have before : Resident a.external replyBufferAddr xs :=
    copy.frame.bytes old.data (by omega) (by unfold writtenAt SpanAt; intros; omega)
  have data := before.append copy.data
  have count : memLoad a.external 0x10000c008 64 = word xs.length := by
    rw [copy.frame.load _ _ (by decide) (by unfold writtenAt SpanAt; intros; omega),old.count]
  obtain ⟨t,path,ret,regs,delta,value,size⟩ := stringUpdated copy.site (copy.frame.live h.image)
    ((copy.keep 7 (by decide)).trans ptr) copy.count count fits
  have frame : Changed s.external t.external (putChanges s) := by
    apply Changed.trans (m' := a.external)
    · exact copy.frame.widen (by unfold writtenAt putChanges SpanAt; intros; omega)
    · exact delta.widen (fun _ hit => Or.inr (Or.inr hit))
  refine ⟨t,copy.path.join path,ret,⟨frame.live h.image,?_,?_,?_,?_,?_,?_,?_⟩,frame,?_⟩
  · rw [frame.load _ _ (by decide) (by unfold putChanges SpanAt; intros; omega),old.pointer]
  · rw [List.length_append]; exact value
  · rw [List.length_append]; exact size
  · rw [frame.load _ _ (by decide) (by unfold putChanges SpanAt; intros; omega),old.cap]
  · rw [frame.load _ _ (by decide) (by unfold putChanges SpanAt; intros; omega),old.clear]
  · exact delta.bytes data (by rw [List.length_append]; omega)
      (by unfold SpanAt; rw [List.length_append]; intros; omega)
  · rw [List.length_append]; exact fits
  · intro i ne
    rw [regs,copy.keep i ne]

end JobChannel.HTTPS.Agent.ProcessResults
