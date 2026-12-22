import Harness.Proofs.ProcessResultsLength
import Harness.Proofs.ProcessResultsAppend
import Harness.Proofs.ProcessResultsBody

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
open ToolsElf (putCode putFound)
open Controller (word natWord)

variable {s t u : CPU} {src : Word} {bs xs : Bytes}

structure PartialReply (s : CPU) (xs : Bytes) : Prop where
  image : Loaded s.external
  pointer : memLoad s.external 0x10000c000 64 = replyBufferAddr
  count : memLoad s.external 0x10000c008 64 = word xs.length
  size : Resident s.external 0x10000c008 (le32 xs.length)
  cap : memLoad s.external 0x10000c010 64 = 0x4001
  clear : memLoad s.external 0x10000c018 32 = 0
  data : Resident s.external replyBufferAddr xs
  bound : xs.length ≤ 16384

theorem PartialReply.complete (h : PartialReply s xs) (pos : 0 < xs.length) :
    ReplyBuffer s xs := ⟨h.image,h.pointer,h.size,h.data,pos,h.bound⟩

theorem PartialReply.same (h : PartialReply s xs) (mem : t.external = s.external) :
    PartialReply t xs := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,h.bound⟩ <;> rw [mem]
  exact h.image
  exact h.pointer
  exact h.count
  exact h.size
  exact h.cap
  exact h.clear
  exact h.data

theorem PartialReply.move {P : Nat → Prop} (h : PartialReply s xs) (delta : Changed s.external t.external P)
    (lo : ∀ j, P j → 0x100030200 ≤ j) : PartialReply t xs := by
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have ptr : (0x10000c000 : Word).toNat = 0x10000c000 := rfl
  have cap : (0x10000c010 : Word).toNat = 0x10000c010 := rfl
  have err : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  have sz : (0x10000c008 : Word).toNat + (le32 xs.length).length = 0x10000c00c := rfl
  have lim := h.bound
  refine ⟨delta.live h.image,?_,?_,?_,?_,?_,?_,lim⟩
  · rw [delta.load _ _ (by decide) (by intro j _ _ hit; have := lo j hit; omega),h.pointer]
  · rw [delta.load _ _ (by decide) (by intro j _ _ hit; have := lo j hit; omega),h.count]
  · exact delta.bytes h.size (by omega) (by intro j _ _ hit; have := lo j hit; omega)
  · rw [delta.load _ _ (by decide) (by intro j _ _ hit; have := lo j hit; omega),h.cap]
  · rw [delta.load _ _ (by decide) (by intro j _ _ hit; have := lo j hit; omega),h.clear]
  · exact delta.bytes h.data (by omega) (by intro j _ _ hit; have := lo j hit; omega)

def putChanges (s : CPU) (i : Nat) :=
  SpanAt (pushAddr s) 8 i ∨ SpanAt replyBufferAddr 16384 i ∨ SpanAt 0x10000c008 8 i

structure PutResult (s t : CPU) (out : Bytes) : Prop where
  path : ToolsTrace.LocalPath putCode s t
  site : Binary.Site putCode t 0x1186
  buf : PartialReply t out
  frame : Changed s.external t.external (putChanges s)
  keep : Keep s t [0,1,8,9,10]

theorem putBytes (site : Binary.Site putCode s 0x1130)
    (h : AppendInput s src (bump replyBufferAddr xs.length) bs)
    (ptr : gpr s 7 = 0x10000c000) (old : PartialReply s xs)
    (small : xs.length < 16384) (fits : xs.length + bs.length ≤ 16384) :
    ∃ t, PutResult s t (xs ++ bs) := by
  have stack := h.stack
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have start := bump_nat replyBufferAddr xs.length (by omega)
  have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have addr : (0x10000c000 : Word).toNat = 0x10000c000 := rfl
  have cap : (0x10000c010 : Word).toNat = 0x10000c010 := rfl
  have flag : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  obtain ⟨a,copy⟩ := appendChunk site h ptr old.count old.cap old.pointer small fits
  have before : Resident a.external replyBufferAddr xs :=
    copy.frame.bytes old.data (by omega) (by unfold writtenAt SpanAt; intros; omega)
  have data := before.append copy.data
  have count : memLoad a.external 0x10000c008 64 = word xs.length := by
    rw [copy.frame.load _ _ (by decide) (by unfold writtenAt SpanAt; intros; omega),old.count]
  obtain ⟨t,path,ret,regs,delta,value,size⟩ := updated copy.site (copy.frame.live h.image)
    ((copy.keep 7 (by decide)).trans ptr) ((copy.keep 2 (by decide)).trans h.count) count fits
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
