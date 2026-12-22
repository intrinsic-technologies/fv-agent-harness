import Harness.Proofs.ProcessResultsFileChunk
import Harness.Proofs.ProcessResultsStringReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2700000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body1d87 body1d87Found body1e7f)
open Controller (word natWord)
open _root_.JobChannel.Harness (literal)

variable {s t u : CPU} {xs bs : Bytes}

structure Marked (s u t : CPU) (xs bs : Bytes) : Prop where
  path : ∃ p a b c, ToolsTrace.LocalPath body1d87 u p ∧ ToolsTrace.Step p a ∧
    ToolsTrace.LocalPath ToolsElf.strCode a b ∧ ToolsTrace.LocalPath body1d87 b c ∧
    ToolsTrace.LocalPath body1e7f c t
  site : Binary.Site body1e7f t 0x1ee8
  buf : PartialReply t (((xs ++ bs).take 16320) ++ literal "\n[... truncated]")
  frame : Changed s.external t.external (putFootprint s)
  nr : gpr t 0 = 5
  fd : gpr t 7 = gpr s 14
  total : gpr t 8 = word xs.length
  nonzero : gpr t 8 ≠ 0
  saved : gpr t 14 = gpr s 14
  bp : gpr t 5 = gpr s 5
  sp : stackPtr t = stackPtr s

theorem ChunkStored.mark (h : ChunkStored s u xs bs) (chunk : ReadChunk s xs bs)
    (over : 16320 < xs.length + bs.length) : ∃ t, Marked s u t xs bs := by
  have site := h.site
  have regs := h.regs
  rw [ite_eq_right (Nat.not_le.mpr over)] at site regs
  obtain ⟨p,pp,ep⟩ := markerArg site regs.2.1
  have ps : stackPtr p = stackPtr s := by
    change gpr p 4 = _
    rw [ep]
    exact h.sp
  have room : ToolsShared.Room p := by rw [ToolsShared.Room,ps]; exact chunk.room
  have before := h.buf.same pp.mem
  obtain ⟨a,call⟩ := markerCall pp.toSite (before.image.write (.inr (by
    have sp := room.push
    unfold ToolsShared.Room at room
    omega)))
  have marker : (literal "\n[... truncated]").length = 16 := by decide
  obtain ⟨b,out⟩ := Message.truncation.invoke before room (by rw [ep]; rfl) (by rw [ep]; rfl)
    (by rw [List.length_take]; omega) (by rw [List.length_take,marker]; omega) call (by decide)
  have pos : Binary.Site body1d87 b 0x1e5a := ⟨out.ready,out.rip,wide,out.buf.image.code body1d87Found⟩
  have flag : gpr b 15 = 2 := by rw [out.keep 15 (by decide),ep]; exact regs.2.2
  obtain ⟨t,⟨c,l,r⟩,close,mem,nr,fd,num,saved,bp,sp⟩ := closeTruncated pos out.buf.image flag
  have value : gpr t 8 = word xs.length := by rw [num,out.keep 3 (by decide),ep]; exact regs.1
  have keep : gpr b 14 = gpr s 14 := by rw [out.keep 14 (by decide),ep]; exact h.fd
  refine ⟨t,⟨p,a,b,c,pp.route,call.trace,out.path,l,r⟩,close,out.buf.same mem,?_,nr,
    fd.trans keep,value,?_,saved.trans keep,?_,sp.trans ((out.keep 4 (by decide)).trans ps)⟩
  · have frame := out.frame
    unfold putFootprint Spills at frame
    rw [ps,pp.mem] at frame
    rw [mem]
    exact h.frame.trans frame
  · intro zero
    have lt := chunk.limit
    have small := chunk.small
    have n := congrArg BitVec.toNat (value.symm.trans zero)
    rw [natWord (by omega)] at n
    change xs.length = 0 at n
    omega
  · rw [bp,out.keep 5 (by decide),ep]
    exact h.bp

end JobChannel.HTTPS.Agent.ProcessResults
