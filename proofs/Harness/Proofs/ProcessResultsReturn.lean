import Harness.Proofs.ProcessResultsPut
import Harness.Proofs.ToolsSharedLib

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsElf (putCode putFound)
open Controller (word natWord)

variable {s t a b : CPU} {src : Word} {bs xs : Bytes} {ret : Nat}

def putFootprint (s : CPU) (i : Nat) :=
  Spills s 2 i ∨ SpanAt replyBufferAddr 16384 i ∨ SpanAt 0x10000c008 8 i

structure PutCall (s : CPU) (src : Word) (xs bs : Bytes) : Prop where
  buf : PartialReply s xs
  room : ToolsShared.Room s
  srcArea : 0x100003000 ≤ src.toNat ∧ src.toNat + bs.length ≤ 0x100047000
  separate : 0x100030200 ≤ src.toNat ∨ src.toNat + bs.length ≤ 0x10002c200
  data : Resident s.external src bs
  dst : gpr s 7 = 0x10000c000
  read : gpr s 6 = src
  count : gpr s 2 = word bs.length
  small : xs.length < 16384
  fits : xs.length + bs.length ≤ 16384

structure PutReturn (s a t : CPU) (ret : Nat) (out : Bytes) : Prop where
  path : ToolsTrace.LocalPath putCode a t
  ready : ReadyToStep t
  rip : t.RIP = pcAt ret
  buf : PartialReply t out
  frame : Changed s.external t.external (putFootprint s)
  keep : Keep s t [0,1,8,9,10]

theorem PutCall.store (h : PutCall s src xs bs)
    (call : ToolsTrace.Pushed s a 0x1130 (pcAt ret)) :
    ∃ b, PutResult a b (xs ++ bs) := by
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have small := h.small
  have fits := h.fits
  have area := h.srcArea
  have separate := h.separate
  have start := bump_nat replyBufferAddr xs.length (by omega)
  have sp := h.room.push
  have room := h.room
  unfold ToolsShared.Room at room
  have spill : Changed s.external a.external (SpanAt (pushAddr s) 8) := by
    rw [call.mem]; exact change _ _ _ (by omega)
  have buf : PartialReply a xs := h.buf.move spill (by unfold SpanAt; intros; omega)
  have stk : (pushAddr a).toNat = (pushAddr s).toNat - 8 := by
    rw [pushAddr,call.sp,sub_nat (by change 8 ≤ _; omega)]
    rfl
  have input : AppendInput a src (bump replyBufferAddr xs.length) bs :=
    ⟨buf.image,by omega,spill.bytes h.data (by omega) (by unfold SpanAt; intros; omega),
      area,by omega,by omega,(call.keep 6 (by decide)).trans h.read,
      (call.keep 2 (by decide)).trans h.count⟩
  exact putBytes ⟨call.ready,call.rip,wide,buf.image.code putFound⟩ input
    ((call.keep 7 (by decide)).trans h.dst) buf small fits

theorem PutCall.finish (h : PutCall s src xs bs)
    (call : ToolsTrace.Pushed s a 0x1130 (pcAt ret))
    (low : (pcAt ret).toNat < memoryLimit Mem) :
    ∃ t, PutReturn s a t ret (xs ++ bs) := by
  obtain ⟨b,run⟩ := h.store call
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have sp := h.room.push
  have room := h.room
  unfold ToolsShared.Room at room
  have stk : (pushAddr a).toNat = (pushAddr s).toNat - 8 := by
    rw [pushAddr,call.sp,sub_nat (by change 8 ≤ _; omega)]
    rfl
  have ptr : stackPtr b = pushAddr s := (run.keep 4 (by decide)).trans call.sp
  have top : stackTop b = pcAt ret := by
    change memLoad b.external (stackPtr b) 64 = _
    rw [ptr,run.frame.load _ _ (by omega) (by unfold putChanges SpanAt; intros; omega),call.slot]
  obtain ⟨t,out⟩ := ToolsTrace.ret run.site
    (run.buf.image.read (.inr (by rw [ptr]; omega))) (by rw [top]; exact low) rfl rfl
  have site := out.rip.trans top
  have member : Member putCode b := by rw [Member,run.site.rip]; decide
  have step := out.trace (by rw [site]; exact call.resume)
  refine ⟨t,run.path.join (.cons member step (.nil _)),out.ready,site,run.buf.same out.mem,?_,?_⟩
  · rw [out.mem]
    have spill : Changed s.external a.external (SpanAt (pushAddr s) 8) := by
      rw [call.mem]; exact change _ _ _ (by omega)
    exact (spill.widen (Q := putFootprint s) (by unfold putFootprint Spills SpanAt; intros; omega)).trans
      (run.frame.widen (by unfold putFootprint putChanges Spills SpanAt; intros; omega))
  · intro i ne
    by_cases eq : i = 4
    · subst i
      change stackPtr t = stackPtr s
      rw [out.rsp,ptr,pushAddr,BitVec.sub_add_cancel]
    rw [out.keep i (by simp only [List.mem_singleton]; exact eq),run.keep i ne,call.keep i (by simp only [List.mem_singleton]; exact eq)]

end JobChannel.HTTPS.Agent.ProcessResults
