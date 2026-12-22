import Harness.Proofs.ProcessResultsCopy
import Harness.Proofs.ProcessResultsCapacity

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
open ToolsElf (putCode putFound)
open Controller (word natWord)

variable {s t u : CPU} {src dst : Word} {bs : Bytes}

def writtenAt (s : CPU) (dst : Word) (n i : Nat) :=
  SpanAt (pushAddr s) 8 i ∨ SpanAt dst n i

structure AppendInput (s : CPU) (src dst : Word) (bs : Bytes) : Prop where
  image : Loaded s.external
  stack : 0x103ef0000 ≤ (pushAddr s).toNat ∧ (pushAddr s).toNat + 8 ≤ 0x103ff0000
  data : Resident s.external src bs
  srcArea : 0x100003000 ≤ src.toNat ∧ src.toNat + bs.length ≤ 0x100047000
  dstArea : 0x10000c000 ≤ dst.toNat ∧ dst.toNat + bs.length ≤ 0x100047000
  separate : dst.toNat + bs.length ≤ src.toNat ∨ src.toNat + bs.length ≤ dst.toNat
  read : gpr s 6 = src
  count : gpr s 2 = word bs.length

structure Appended (s t : CPU) (dst : Word) (bs : Bytes) : Prop where
  path : ToolsTrace.LocalPath putCode s t
  site : Binary.Site putCode t 0x1182
  data : Resident t.external dst bs
  frame : Changed s.external t.external (writtenAt s dst bs.length)
  keep : Keep s t [0,1,8,9,10]

theorem appendNonempty {off : Nat} {base : Word}
    (site : Binary.Site putCode s 0x1162) (h : AppendInput s src (bump base off) bs)
    (ptr : gpr s 7 = 0x10000c000) (len : gpr s 0 = word off)
    (target : memLoad s.external 0x10000c000 64 = base)
    (positive : 0 < bs.length) :
    ∃ t, Appended s t (bump base off) bs := by
  have stack := h.stack
  have area := h.srcArea
  have out := h.dstArea
  obtain ⟨a,push⟩ := ToolsTrace.pushReg site (h.image.write (.inr stack))
    0x1163 5 1 (push_r64_effect_step_data 0x100001162 0x55 (by decide))
    (push_r64_effect_exact_data 0x100001162 0x55 (by decide)) rfl rfl rfl
  have changeA : Changed s.external a.external (SpanAt (pushAddr s) 8) := by
    rw [push.mem]; exact change _ _ _ (by omega)
  have live := changeA.live h.image
  have pointer := (push.keep 7 (by decide)).trans ptr
  have old := (push.keep 0 (by decide)).trans len
  have baseA : memLoad a.external 0x10000c000 64 = base := by
    have addr : (0x10000c000 : Word).toNat = 0x10000c000 := rfl
    rw [changeA.load _ _ (by decide) (by unfold SpanAt; intros; omega),target]
  obtain ⟨b,pb,dest,idx,keep⟩ := readyToCopy ⟨push.ready,push.rip,wide,live.code putFound⟩
    live pointer old baseA
  have ca : Changed s.external b.external (SpanAt (pushAddr s) 8) := by
    rw [pb.mem]; exact changeA
  have input : CopyInput b src (bump base off) bs :=
    ⟨ca.live h.image,ca.bytes h.data (by omega) (by unfold SpanAt; intros; omega),
      .inl area,.inl (by omega),out.1,h.separate,
      (keep 6 (by decide)).trans ((push.keep 6 (by decide)).trans h.read),dest,
      (keep 2 (by decide)).trans ((push.keep 2 (by decide)).trans h.count)⟩
  obtain ⟨u,copy⟩ := input.copy pb.toSite idx positive
  have upper := copy.change.live input.mem
  have sp : stackPtr u = pushAddr s :=
    (copy.keep 4 (by decide) (by decide)).trans ((keep 4 (by decide)).trans push.sp)
  obtain ⟨t,ready,ip,pop⟩ := ToolsTrace.popReg copy.finish
    (upper.read (.inr (by rw [sp]; exact stack))) 0x1182 5 1
    (pop_r64_effect_step_data 0x100001181 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100001181 0x5d (by decide)) rfl rfl rfl
  have bp : stackTop u = gpr s 5 := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [sp,copy.change.load _ _ (by omega) (by unfold SpanAt; intros; omega),pb.mem,push.slot]
  have lt : Loaded t.external := by rw [pop.mem]; exact upper
  have member : Member putCode s := by rw [Member,site.rip]; decide
  have last : Member putCode u := by rw [Member,copy.finish.rip]; decide
  refine ⟨t,.cons member push.trace (pb.route.join (copy.path.join (.cons last pop.trace (.nil _)))),
    ⟨ready,ip,wide,lt.code putFound⟩,by rw [pop.mem]; exact copy.buffer,?_,?_⟩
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
    rw [pop.keep i (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨rsp,rbp⟩),copy.keep i ne.2.1 ne.2.2.1,
      keep i (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨ne.1,ne.2.1,rbp⟩),push.keep i (by simp only [List.mem_singleton]; exact rsp)]

theorem appendChunk {off : Nat} {base : Word}
    (site : Binary.Site putCode s 0x1130) (h : AppendInput s src (bump base off) bs)
    (ptr : gpr s 7 = 0x10000c000) (len : memLoad s.external 0x10000c008 64 = word off)
    (cap : memLoad s.external 0x10000c010 64 = 0x4001)
    (target : memLoad s.external 0x10000c000 64 = base)
    (small : off < 16384) (fits : off + bs.length ≤ 16384) :
    ∃ t, Appended s t (bump base off) bs := by
  have size : (gpr s 2).toNat = bs.length := by rw [h.count,natWord (by omega)]
  obtain ⟨a,pa,old,same⟩ := appendCapacity site h.image ptr len cap small (by rwa [size])
  by_cases zero : gpr s 2 = 0
  · rw [ite_eq_left zero] at pa
    have nil : bs = [] := List.length_eq_zero_iff.mp (by rw [← size,zero]; rfl)
    subst bs
    exact ⟨a,pa.route,pa.toSite,Resident.nil,by rw [pa.mem]; exact .refl,same⟩
  rw [ite_eq_right zero] at pa
  have pos : 0 < bs.length := by
    apply Nat.lt_of_not_ge
    intro bad
    exact zero (h.count.trans (by rw [show bs.length = 0 by omega]; rfl))
  have sp : pushAddr a = pushAddr s := by
    have eq : stackPtr a = stackPtr s := same 4 (by decide)
    rw [pushAddr,eq]; rfl
  have input : AppendInput a src (bump base off) bs :=
    ⟨by rw [pa.mem]; exact h.image, by rw [sp]; exact h.stack,by rw [pa.mem]; exact h.data,
      h.srcArea,h.dstArea,h.separate,(same 6 (by decide)).trans h.read,(same 2 (by decide)).trans h.count⟩
  obtain ⟨t,run⟩ := appendNonempty pa.toSite input ((same 7 (by decide)).trans ptr)
    old (by rw [pa.mem]; exact target) pos
  refine ⟨t,pa.route.join run.path,run.site,run.data,?_,fun i hi => (run.keep i hi).trans (same i hi)⟩
  have change := run.frame
  unfold writtenAt at change ⊢
  rw [pa.mem,sp] at change
  exact change

end JobChannel.HTTPS.Agent.ProcessResults
