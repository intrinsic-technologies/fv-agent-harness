import Harness.Proofs.ProcessWorkWriteAdvance
import Harness.Proofs.ProcessWorkWriteCalls

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ProcessWorkWrite
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsElf (fullCode fullFound)
open _root_.JobChannel.Harness Harness.Spec.Headline
open JobChannel.Controller (word natWord)
open ProcessResults (Entry Request Resume)

variable {s b t u v : CPU} {f : Frame} {a : Tools.Action}
  {r : KernelRun} {k n offset amount pc : Nat} {e : ResultIO.Event}

structure Loop (b t : CPU) (a : Tools.Action) (offset pc : Nat) : Prop where
  site : Binary.Site fullCode t pc
  frame : Full.Frame b t
  fd : gpr t 3 = 2
  base : gpr t 10 = 0x100030210
  total : gpr t 9 = word a.value.length
  index : gpr t 8 = word offset
  more : offset < a.value.length

theorem Called.start (h : Called s b a) (entry : Entry s f a) (nz : a.value ≠ []) :
    ∃ t, CleanPath b t ∧ Loop b t a 0 0x1060 := by
  have pos := List.length_pos_iff.mpr nz
  have small := (valueSafe entry).2
  have nonzero : gpr b 2 ≠ 0 := by
    intro zero
    have len : word a.value.length = 0 := h.len.symm.trans zero
    have size := natWord (i := a.value.length) (by omega)
    rw [len] at size
    exact (Nat.ne_of_gt pos) size.symm
  obtain ⟨t,path,site,frame,desc,base,total,index⟩ := Full.enter h.site h.image h.room nonzero
  exact ⟨t,.early (.ofLocal path),site,frame,desc.trans h.desc,base.trans h.data,total.trans h.len,index,pos⟩

structure Offered (b t : CPU) (a : Tools.Action) (offset : Nat) : Prop
    extends Loop b t a offset 0x1072 where
  request : Request t 0x1072
  nr : gpr t 0 = 1
  desc : gpr t 7 = 2
  size : (gpr t 2).toNat = (a.value.drop offset).length
  data : Resident t.external (gpr t 6) (a.value.drop offset)
  area : Area (gpr t 6) (a.value.drop offset).length

theorem Loop.offer (h : Loop b t a offset 0x1060) (call : Called s b a) (entry : Entry s f a) :
    ∃ u, CleanPath t u ∧ Offered b u a offset := by
  obtain ⟨u,p,reg,nr,desc,buf,len⟩ := Full.offer h.site
  have frame := h.frame.same p.mem reg.sp
  have image := frame.memory.live call.image
  have fd := desc.trans h.fd
  have start : gpr u 6 = bump 0x100030210 offset := by rw [buf,h.base,h.index]; rfl
  have more := h.more
  have small := (valueSafe entry).2
  have base : (0x100030210 : Word).toNat = 0x100030210 := rfl
  have bytes := (show Resident s.external 0x100030210 (a.value ++ [0]) from entry.value).head
  have data : Resident u.external 0x100030210 (a.value.take offset ++ a.value.drop offset) := by
    rw [List.take_append_drop]
    exact (call.changes frame.memory).bytes bytes (by omega)
      (by unfold Scratch; intros; omega)
  have tail := data.tail
  rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt more)] at tail
  refine ⟨u,.early (.ofLocal p.route),⟨p.toSite,frame,reg.fd.trans h.fd,reg.base.trans h.base,
      reg.length.trans h.total,reg.index.trans h.index,more⟩,
    ⟨p.ready,image,p.rip,by decide,by rw [nr]; decide,fun _ => fd,?_⟩,nr,fd,?_,?_,?_⟩
  · intro i hit
    rw [ProcessResults.destinations,nr] at hit
    exact False.elim hit
  · rw [len,h.total,h.index,List.length_drop,sub_nat (by
      rw [natWord (by omega),natWord (by omega)]
      omega),natWord (by omega),natWord (by omega)]
  · rw [start]; exact tail
  · rw [start,List.length_drop]
    exact .inl (by rw [bump_nat _ _ (by omega)]; omega)

theorem Offered.resume (h : Offered b t a offset) (post : Resume r k n e t u 0x1072) :
    Loop b u a offset 0x1074 := by
  have mem := unchanged post (.inl h.nr)
  have image := mem.live h.request.image
  exact ⟨⟨post.ready,post.ip,wide,image.code fullFound⟩,
    h.frame.move mem (post.kept 4 (by decide) (by decide) (by decide) (by decide)),
    (post.kept 3 (by decide) (by decide) (by decide) (by decide)).trans h.fd,
    (post.kept 10 (by decide) (by decide) (by decide) (by decide)).trans h.base,
    (post.kept 9 (by decide) (by decide) (by decide) (by decide)).trans h.total,
    (post.kept 8 (by decide) (by decide) (by decide) (by decide)).trans h.index,h.more⟩

theorem Loop.failed (h : Loop b t a offset 0x1074) (call : Called s b a)
    (retry : gpr t 0 ≠ 0xfffffffffffffff5) (negative : (gpr t 0).toInt < 0) :
    ∃ u, CleanPath t u ∧ Closing s u (gpr t 0).toInt := by
  obtain ⟨v,p,sp,err⟩ := Full.failed h.site retry negative
  obtain ⟨u,path,close⟩ := call.finish p.toSite (h.frame.same p.mem sp)
  rw [err] at close
  exact ⟨u,(ProcessTools.Path.early (.ofLocal p.route)).join path,close⟩

theorem Loop.success (h : Loop b t a offset 0x1074) (call : Called s b a) (entry : Entry s f a)
    (ret : (gpr t 0).toInt = amount) (pos : 0 < amount) (le : offset + amount ≤ a.value.length) :
    ∃ u, CleanPath t u ∧
      (Loop b u a (offset+amount) 0x1060 ∨
        (offset+amount = a.value.length ∧ Closing s u a.value.length)) := by
  obtain ⟨v,p,reg⟩ := Full.afterPositive h.site (by omega)
  have frame := h.frame.same p.mem reg.sp
  have small := (valueSafe entry).2
  have value : (gpr t 0).toNat = amount := by
    have := (gpr t 0).isLt
    rw [BitVec.toInt_eq_toNat_cond] at ret
    split at ret <;> omega
  have count : (gpr t 8 + gpr t 0).toNat = offset + amount := by
    rw [h.index,BitVec.toNat_add_of_lt (by rw [natWord (by omega),value]; omega),
      natWord (by omega),value]
  have acc : gpr v 8 = word (offset+amount) := by
    apply BitVec.eq_of_toNat_eq
    rw [reg.index,count,natWord (by omega)]
  rw [count,h.total,natWord (by omega)] at p
  by_cases more : offset + amount < a.value.length
  · rw [ite_eq_left more] at p
    exact ⟨v,.early (.ofLocal p.route),.inl ⟨p.toSite,frame,reg.fd.trans h.fd,reg.base.trans h.base,
      reg.length.trans h.total,acc,more⟩⟩
  · rw [ite_eq_right more] at p
    have done : offset + amount = a.value.length := by omega
    obtain ⟨u,path,close⟩ := call.finish p.toSite frame
    have length : (gpr v 8).toInt = a.value.length := by
      have bound : 2 * (word a.value.length).toNat < 2^64 := by
        rw [natWord (by omega)]
        omega
      rw [acc,done,BitVec.toInt_eq_toNat_of_lt bound,natWord (by omega)]
    rw [length] at close
    exact ⟨u,(ProcessTools.Path.early (.ofLocal p.route)).join path,.inr ⟨done,close⟩⟩

end JobChannel.HTTPS.Agent.ProcessWorkWrite
