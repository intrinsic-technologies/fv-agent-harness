import Harness.Proofs.ProcessResultsAppend
import Harness.Proofs.ProcessResultsStringCopy
import Harness.Proofs.ProcessResultsStringReady
import Harness.Proofs.ProcessResultsStringCapacity

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsElf (strCode strFound)
open Controller (word natWord)

variable {s t u : CPU} {src dst : Word} {bs : Bytes}

structure StringArgs (s : CPU) (src dst : Word) (bs : Bytes) : Prop where
  image : Loaded s.external
  stack : 0x103ef0000 ≤ (pushAddr s).toNat ∧ (pushAddr s).toNat + 8 ≤ 0x103ff0000
  data : Resident s.external src bs
  srcArea : 0x100003000 ≤ src.toNat ∧ src.toNat + bs.length ≤ 0x100047000
  dstArea : 0x10000c000 ≤ dst.toNat ∧ dst.toNat + bs.length ≤ 0x100047000
  separate : dst.toNat + bs.length ≤ src.toNat ∨ src.toNat + bs.length ≤ dst.toNat
  read : gpr s 6 = src
  count : gpr s 1 = word bs.length

structure StringStored (s t : CPU) (dst : Word) (bs : Bytes) : Prop where
  path : ToolsTrace.LocalPath strCode s t
  site : Binary.Site strCode t 0x1202
  data : Resident t.external dst bs
  frame : Changed s.external t.external (writtenAt s dst bs.length)
  keep : Keep s t [0,1,2,8,9,10]
  count : gpr t 8 = word bs.length

theorem stringNonempty {off : Nat} {base : Word}
    (site : Binary.Site strCode s 0x11e0) (h : StringArgs s src (bump base off) bs)
    (ptr : gpr s 7 = 0x10000c000) (len : gpr s 0 = word off)
    (target : memLoad s.external 0x10000c000 64 = base)
    (positive : 0 < bs.length) (count : gpr s 8 = word bs.length)
    (fits : (gpr s 1).toNat ≤ (gpr s 2).toNat) :
    ∃ t, StringStored s t (bump base off) bs := by
  have stack := h.stack
  have area := h.srcArea
  have out := h.dstArea
  obtain ⟨a,push⟩ := ToolsTrace.pushReg site (h.image.write (.inr stack))
    0x11e1 5 1 (push_r64_effect_step_data 0x1000011e0 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000011e0 0x55 (by decide)) rfl rfl rfl
  have changeA : Changed s.external a.external (SpanAt (pushAddr s) 8) := by
    rw [push.mem]; exact change _ _ _ (by omega)
  have live := changeA.live h.image
  have pointer := (push.keep 7 (by decide)).trans ptr
  have old := (push.keep 0 (by decide)).trans len
  have baseA : memLoad a.external 0x10000c000 64 = base := by
    have addr : (0x10000c000 : Word).toNat = 0x10000c000 := rfl
    rw [changeA.load _ _ (by decide) (by unfold SpanAt; intros; omega),target]
  obtain ⟨b,pb,dest,idx,num,keep⟩ := readyString ⟨push.ready,push.rip,wide,live.code strFound⟩
    live pointer old baseA (by rw [push.keep 1 (by decide),push.keep 2 (by decide)]; exact fits)
  have ca : Changed s.external b.external (SpanAt (pushAddr s) 8) := by
    rw [pb.mem]; exact changeA
  have input : StringInput b src (bump base off) bs :=
    ⟨ca.live h.image,ca.bytes h.data (by omega) (by unfold SpanAt; intros; omega),
      .inl area,.inl (by omega),out.1,h.separate,
      (keep 6 (by decide)).trans ((push.keep 6 (by decide)).trans h.read),dest,
      num.trans ((push.keep 1 (by decide)).trans h.count)⟩
  obtain ⟨u,copy⟩ := input.copy pb.toSite idx positive
  have upper := copy.change.live input.mem
  have sp : stackPtr u = pushAddr s :=
    (copy.keep 4 (by decide) (by decide)).trans ((keep 4 (by decide)).trans push.sp)
  obtain ⟨t,ready,ip,pop⟩ := ToolsTrace.popReg copy.finish
    (upper.read (.inr (by rw [sp]; exact stack))) 0x1202 5 1
    (pop_r64_effect_step_data 0x100001201 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100001201 0x5d (by decide)) rfl rfl rfl
  have bp : stackTop u = gpr s 5 := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [sp,copy.change.load _ _ (by omega) (by unfold SpanAt; intros; omega),pb.mem,push.slot]
  have lt : Loaded t.external := by rw [pop.mem]; exact upper
  have member : Member strCode s := by rw [Member,site.rip]; decide
  have last : Member strCode u := by rw [Member,copy.finish.rip]; decide
  refine ⟨t,.cons member push.trace (pb.route.join (copy.path.join (.cons last pop.trace (.nil _)))),
    ⟨ready,ip,wide,lt.code strFound⟩,by rw [pop.mem]; exact copy.buffer,?_,?_,?_⟩
  · rw [pop.mem]
    exact (ca.widen (fun _ hit => Or.inl hit)).trans
      (copy.change.widen (fun _ hit => Or.inr hit))
  · intro i ne
    by_cases rsp : i = 4
    · subst i
      change stackPtr t = stackPtr s
      rw [pop.rsp,sp,pushAddr]; exact BitVec.sub_add_cancel _ 8
    by_cases rbp : i = 5
    · subst i
      exact pop.set.trans bp
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [pop.keep i (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨rsp,rbp⟩),copy.keep i ne.2.1 ne.2.2.2.2.1,
      keep i (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨ne.1,ne.2.1,ne.2.2.1,rbp⟩),push.keep i (by simp only [List.mem_singleton]; exact rsp)]

  · rw [pop.keep 8 (by decide),copy.keep 8 (by decide) (by decide),
      keep 8 (by decide),push.keep 8 (by decide),count]

theorem appendString {off : Nat} {base : Word}
    (site : Binary.Site strCode s 0x11ab) (h : StringArgs s src (bump base off) bs)
    (ptr : gpr s 7 = 0x10000c000) (len : memLoad s.external 0x10000c008 64 = word off)
    (cap : memLoad s.external 0x10000c010 64 = 0x4001)
    (target : memLoad s.external 0x10000c000 64 = base)
    (small : off < 16384) (fits : off + bs.length ≤ 16384) :
    ∃ t, StringStored s t (bump base off) bs := by
  have size : (gpr s 1).toNat = bs.length := by rw [h.count,natWord (by omega)]
  obtain ⟨a,pa,old,num,remain,same⟩ := stringCapacity site h.image ptr len cap small (by rwa [size])
  have kept : Keep s a [0,1,2,8,9,10] := by
    intro i hi
    apply same
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi ⊢
    exact ⟨hi.1,hi.2.2⟩
  by_cases zero : gpr s 1 = 0
  · rw [ite_eq_left zero] at pa
    have nil : bs = [] := List.length_eq_zero_iff.mp (by rw [← size,zero]; rfl)
    subst bs
    exact ⟨a,pa.route,pa.toSite,Resident.nil,by rw [pa.mem]; exact .refl,kept,num.trans h.count⟩
  rw [ite_eq_right zero] at pa
  have pos : 0 < bs.length := by
    apply Nat.lt_of_not_ge
    intro bad
    exact zero (h.count.trans (by rw [show bs.length = 0 by omega]; rfl))
  have sp : pushAddr a = pushAddr s := by
    have eq : stackPtr a = stackPtr s := same 4 (by decide)
    rw [pushAddr,eq]; rfl
  have input : StringArgs a src (bump base off) bs :=
    ⟨by rw [pa.mem]; exact h.image, by rw [sp]; exact h.stack,by rw [pa.mem]; exact h.data,
      h.srcArea,h.dstArea,h.separate,(same 6 (by decide)).trans h.read,(same 1 (by decide)).trans h.count⟩
  obtain ⟨t,run⟩ := stringNonempty pa.toSite input ((same 7 (by decide)).trans ptr)
    old (by rw [pa.mem]; exact target) pos (num.trans h.count)
    (by rw [same 1 (by decide),size,remain]; omega)
  refine ⟨t,pa.route.join run.path,run.site,run.data,?_,fun i hi => (run.keep i hi).trans (kept i hi),run.count⟩
  have change := run.frame
  unfold writtenAt at change ⊢
  rw [pa.mem,sp] at change
  exact change

end JobChannel.HTTPS.Agent.ProcessResults
