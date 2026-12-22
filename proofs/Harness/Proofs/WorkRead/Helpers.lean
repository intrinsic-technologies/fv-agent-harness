import Harness.Proofs.WorkRead.Guard
import Harness.Proofs.ProcessResultsSlots

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.WorkRead
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body1d87 body1d87Found body1e7f body1e7fFound)
open ToolsElf (readEntryCode)

open ToolsEffects (body2000Found)
open ProcessResults
open ProcessTools (OffGate)
open _root_.JobChannel.Harness (literal)
open Controller (word natWord)

variable {s u : CPU} {xs bs : Bytes}

theorem put (h : ReadChunk s xs bs) :
    ∃ u, ProcessTools.Path OffGate s u ∧ ChunkStored s u xs bs := by
  obtain ⟨t,copy⟩ := positiveRead h.site h.off h.count h.positive h.small h.limit
  have sp : stackPtr t = stackPtr s := copy.sp
  have room : ToolsShared.Room t := by rw [ToolsShared.Room,sp]; exact h.room
  have prior := h.prior.same copy.path.mem
  have limit := h.limit
  have small := h.small
  have addr : inputArray.toNat = 0x100040350 := rfl
  have arg : PutCall t inputArray xs (bs.take (16320-xs.length)) := by
    refine ⟨prior,room,by rw [List.length_take]; omega,.inl (by decide),?_,copy.dst,
      copy.src.trans h.source,?_,by omega,by rw [List.length_take]; omega⟩
    · rw [copy.path.mem]; exact h.data.take _
    · rw [copy.len,List.length_take,Nat.min_comm]
  have off : OffGate t := by
    unfold OffGate
    rw [copy.path.rip]
    split <;> decide
  have low := room.push
  unfold ToolsShared.Room at room
  obtain ⟨a,call⟩ := copy.enter (prior.image.write (.inr (by omega)))
  obtain ⟨u,out⟩ := arg.finish call (by split <;> decide)
  have path := (outsideBody.path copy.path.route).join
    (.cons off call.trace (outsidePut.path out.path))
  have tail : (xs ++ bs).take 16320 = xs ++ bs.take (16320-xs.length) := by
    rw [List.take_append,List.take_of_length_le limit]
  have keep := out.keep
  refine ⟨u,path,⟨t,a,copy.path.route,call.trace,out.path⟩,
    ⟨out.ready,out.rip,wide,out.buf.image.code body1d87Found⟩,by rw [tail]; exact out.buf,
    ?_,(keep 4 (by decide)).trans sp,(keep 5 (by decide)).trans copy.bp,
    (keep 14 (by decide)).trans copy.fd,?_⟩
  · have frame := out.frame
    unfold putFootprint Spills at frame ⊢
    rw [sp,copy.path.mem] at frame
    exact frame
  · have saved := copy.saved
    split at saved
    · rename_i yes
      rw [ite_eq_left yes]
      exact ⟨(keep 12 (by decide)).trans saved.1,(keep 3 (by decide)).trans (saved.2.trans h.source)⟩
    · rename_i no
      rw [ite_eq_right no]
      exact ⟨(keep 3 (by decide)).trans saved.1,(keep 13 (by decide)).trans saved.2.1,
        (keep 15 (by decide)).trans saved.2.2⟩

theorem mark (h : ChunkStored s u xs bs) (chunk : ReadChunk s xs bs)
    (over : 16320 < xs.length + bs.length) :
    ∃ t, ProcessTools.Path OffGate u t ∧ Marked s u t xs bs := by
  have site := h.site
  have regs := h.regs
  rw [ite_eq_right (Nat.not_le.mpr over)] at site regs
  obtain ⟨p,arg,writes⟩ := markerArg site regs.2.1
  have off : OffGate p := by unfold OffGate; rw [arg.rip]; decide
  have sp : stackPtr p = stackPtr s := by change gpr p 4 = _; rw [writes]; exact h.sp
  have room : ToolsShared.Room p := by rw [ToolsShared.Room,sp]; exact chunk.room
  have prior := h.buf.same arg.mem
  obtain ⟨a,call⟩ := markerCall arg.toSite (prior.image.write (.inr (by
    have push := room.push
    unfold ToolsShared.Room at room
    omega)))
  have len : (literal "\n[... truncated]").length = 16 := by decide
  obtain ⟨b,out⟩ := Message.truncation.invoke prior room (by rw [writes]; rfl)
    (by rw [writes]; rfl) (by rw [List.length_take]; omega)
    (by rw [List.length_take,len]; omega) call (by decide)
  have pos : Binary.Site body1d87 b 0x1e5a :=
    ⟨out.ready,out.rip,wide,out.buf.image.code body1d87Found⟩
  have flag : gpr b 15 = 2 := by rw [out.keep 15 (by decide),writes]; exact regs.2.2
  obtain ⟨t,⟨c,l,r⟩,close,mem,nr,fd,num,saved,bp,stack⟩ :=
    closeTruncated pos out.buf.image flag
  have path := (outsideBody.path arg.route).join (.cons off call.trace
    ((outsideStr.path out.path).join ((outsideBody.path l).join (outsideTail.path r))))
  have total : gpr t 8 = word xs.length := by
    rw [num,out.keep 3 (by decide),writes]; exact regs.1
  have file : gpr b 14 = gpr s 14 := by rw [out.keep 14 (by decide),writes]; exact h.fd
  refine ⟨t,path,⟨p,a,b,c,arg.route,call.trace,out.path,l,r⟩,close,out.buf.same mem,
    ?_,nr,fd.trans file,total,?_,saved.trans file,?_,stack.trans ((out.keep 4 (by decide)).trans sp)⟩
  · have frame := out.frame
    unfold putFootprint Spills at frame
    rw [sp,arg.mem] at frame
    rw [mem]
    exact h.frame.trans frame
  · intro zero
    have bound := chunk.limit
    have small := chunk.small
    have size := congrArg BitVec.toNat (total.symm.trans zero)
    rw [natWord (by omega)] at size
    change xs.length = 0 at size
    omega
  · rw [bp,out.keep 5 (by decide),writes]
    exact h.bp

theorem emptyFile (site : Binary.Site body1e7f s 0x1eea) (buf : PartialReply s [])
    (room : ToolsShared.Room s) (zero : gpr s 8 = 0) :
    ∃ t, ProcessTools.Path OffGate s t ∧ FileComplete s t (literal "(empty file)") := by
  obtain ⟨u,first,flag⟩ := closeBranch site
  rw [ite_eq_left zero] at first
  obtain ⟨p,arg,writes⟩ := emptyArg first.toSite
  have off : OffGate p := by unfold OffGate; rw [arg.rip]; decide
  have sp : stackPtr p = stackPtr s := by change gpr p 4 = gpr s 4; rw [writes,flag]; rfl
  have pr : ToolsShared.Room p := by rw [ToolsShared.Room,sp]; exact room
  have mem := arg.mem.trans first.mem
  have before := buf.same mem
  obtain ⟨a,call⟩ := emptyCall arg.toSite (before.image.write (.inr (by
    have low := pr.push
    unfold ToolsShared.Room at pr
    omega)))
  obtain ⟨b,out⟩ := Message.emptyFile.invoke before pr (by rw [writes]; rfl) (by rw [writes]; rfl)
    (by decide) (by decide) call (by decide)
  obtain ⟨t,pt,et⟩ := emptyDone ⟨out.ready,out.rip,wide,out.buf.image.code body1e7fFound⟩
  have path := (outsideTail.path (first.route.join arg.route)).join
    (.cons off call.trace ((outsideStr.path out.path).join (outsideTail.path pt.route)))
  have reply := out.buf.same pt.mem
  refine ⟨t,path,.empty (first.route.join arg.route) call.trace out.path pt.route,
    ⟨pt.ready,pt.rip,wide,reply.image.code body2000Found⟩,reply,?_,by decide,?_,?_,?_⟩
  · have frame := out.frame
    unfold putFootprint Spills at frame ⊢
    rw [mem,sp] at frame
    rw [pt.mem]; exact frame
  · rw [et,out.keep 15 (by decide),writes,flag]; rfl
  · change gpr t 4 = gpr s 4
    rw [et,out.keep 4 (by decide),writes,flag]; rfl
  · rw [et,out.keep 5 (by decide),writes,flag]; rfl

theorem emptyReply (site : Binary.Site body1e7f s 0x1eea) (buf : PartialReply s [])
    (room : ToolsShared.Room s) (space : StackRoom s) (zero : gpr s 8 = 0) : Reply s := by
  obtain ⟨t,path,out⟩ := WorkRead.emptyFile site buf room zero
  exact ⟨t,_,path,out.output space⟩

end JobChannel.HTTPS.Agent.WorkRead
