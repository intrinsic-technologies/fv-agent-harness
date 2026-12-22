import Harness.Proofs.ProcessResultsFileCall
import Harness.Proofs.ProcessResultsReturn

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
open ToolsEffects (body1d87 body1d87Found)
open Controller (word)

variable {s t u : CPU} {xs bs : Bytes}

structure ReadChunk (s : CPU) (xs bs : Bytes) : Prop where
  site : Binary.Site body1d87 s 0x1e09
  room : ToolsShared.Room s
  prior : PartialReply s xs
  off : gpr s 8 = word xs.length
  source : gpr s 12 = inputArray
  count : gpr s 0 = word bs.length
  data : Resident s.external inputArray bs
  positive : 0 < bs.length
  small : bs.length ≤ 4096
  limit : xs.length ≤ 16320

structure ChunkStored (s u : CPU) (xs bs : Bytes) : Prop where
  trace : ∃ t a, ToolsTrace.LocalPath body1d87 s t ∧ ToolsTrace.Step t a ∧
    ToolsTrace.LocalPath ToolsElf.putCode a u
  site : Binary.Site body1d87 u (if xs.length + bs.length ≤ 16320 then 0x1e71 else 0x1e4b)
  buf : PartialReply u ((xs ++ bs).take 16320)
  frame : Changed s.external u.external (putFootprint s)
  sp : stackPtr u = stackPtr s
  bp : gpr u 5 = gpr s 5
  fd : gpr u 14 = gpr s 14
  regs : if xs.length + bs.length ≤ 16320 then
      gpr u 12 = word (xs.length + bs.length) ∧ gpr u 3 = inputArray
    else gpr u 3 = word xs.length ∧ gpr u 13 = 0x10000c000 ∧ gpr u 15 = 2

theorem ReadChunk.put (h : ReadChunk s xs bs) : ∃ u, ChunkStored s u xs bs := by
  obtain ⟨t,copy⟩ := positiveRead h.site h.off h.count h.positive h.small h.limit
  have sp : stackPtr t = stackPtr s := copy.sp
  have room : ToolsShared.Room t := by rw [ToolsShared.Room,sp]; exact h.room
  have buf := h.prior.same copy.path.mem
  have len := h.limit
  have small := h.small
  have num : inputArray.toNat = 0x100040350 := rfl
  have input : PutCall t inputArray xs (bs.take (16320-xs.length)) := by
    refine ⟨buf,room,by rw [List.length_take]; omega,Or.inl (by decide),?_,copy.dst,
      copy.src.trans h.source,?_,by omega,by rw [List.length_take]; omega⟩
    · rw [copy.path.mem]; exact h.data.take _
    · rw [copy.len,List.length_take,Nat.min_comm]
  have low := room.push
  unfold ToolsShared.Room at room
  obtain ⟨a,call⟩ := copy.enter (buf.image.write (.inr (by omega)))
  obtain ⟨u,out⟩ := input.finish call (by split <;> decide)
  have reg := out.keep
  have live := out.buf.image
  have merged : (xs ++ bs).take 16320 = xs ++ bs.take (16320-xs.length) := by
    rw [List.take_append,List.take_of_length_le len]
  refine ⟨u,⟨t,a,copy.path.route,call.trace,out.path⟩,⟨out.ready,out.rip,wide,live.code body1d87Found⟩,
    by rw [merged]; exact out.buf,?_,(reg 4 (by decide)).trans sp,(reg 5 (by decide)).trans copy.bp,
    (reg 14 (by decide)).trans copy.fd,?_⟩
  · have frame := out.frame
    unfold putFootprint Spills at frame ⊢
    rw [sp,copy.path.mem] at frame
    exact frame
  · have save := copy.saved
    split at save
    · rename_i ok
      rw [ite_eq_left ok]
      exact ⟨(reg 12 (by decide)).trans save.1,(reg 3 (by decide)).trans (save.2.trans h.source)⟩
    · rename_i over
      rw [ite_eq_right over]
      exact ⟨(reg 3 (by decide)).trans save.1,(reg 13 (by decide)).trans save.2.1,
        (reg 15 (by decide)).trans save.2.2⟩

theorem ChunkStored.again (h : ChunkStored s u xs bs) (fits : xs.length + bs.length ≤ 16320) :
    ∃ t, ToolsTrace.Cursor body1d87 u t 0x1e07 ∧
      PartialReply t (xs ++ bs) ∧ gpr t 0 = 0 ∧ gpr t 7 = gpr s 14 ∧
      gpr t 6 = inputArray ∧ gpr t 2 = 8192 ∧ gpr t 8 = word (xs ++ bs).length ∧
      gpr t 12 = inputArray ∧ gpr t 14 = gpr s 14 ∧
      gpr t 5 = gpr s 5 ∧ stackPtr t = stackPtr s := by
  have site := h.site
  have regs := h.regs
  rw [ite_eq_left fits] at site regs
  obtain ⟨t,path,sys,fd,src,len,off,addr,saved,bp,sp⟩ := nextRead site
  have buf := h.buf
  rw [List.take_of_length_le (by rw [List.length_append]; exact fits)] at buf
  exact ⟨t,path,buf.same path.mem,sys,fd.trans h.fd,src.trans regs.2,len,
    by rw [off,List.length_append,regs.1],addr.trans regs.2,saved.trans h.fd,
    bp.trans h.bp,sp.trans h.sp⟩

end JobChannel.HTTPS.Agent.ProcessResults
