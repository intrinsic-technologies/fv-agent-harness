import Harness.Proofs.ProcessResultsOverflowCharLimit
import Harness.Proofs.ProcessResultsOverflowCharOps
import Harness.Proofs.ProcessResultsOverflowFlag

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Overflow
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsElf (charPutCode charPutFound)
open Controller (word natWord)
variable {s a t u origin : CPU} {bs xs : Bytes} {off : Nat}

private theorem writeChar {b : UInt8} (p : Binary.Site charPutCode s 0x1247)
    (buf : PartialReply s xs) (room : stack s) (ptr : gpr s 7 = 0x10000c000)
    (src : octet s 6 = b.toBitVec) (old : gpr s 0 = word xs.length) (one : gpr s 1 = 1)
    (small : xs.length < 16384) :
    ∃ t, ToolsTrace.LocalPath charPutCode s t ∧ Binary.Site charPutCode t 0x125d ∧
      Resident t.external replyBufferAddr (xs ++ [b]) ∧
      Changed s.external t.external (writtenAt s (bump replyBufferAddr xs.length) 1) ∧
      Keep s t [0,2] := by
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have start := bump_nat replyBufferAddr xs.length (by omega)
  have area : Area (bump replyBufferAddr xs.length) 1 := .inl (by omega)
  unfold stack at room
  obtain ⟨a,push⟩ := ToolsTrace.pushReg p (buf.image.write (.inr room))
    0x1248 5 1 (push_r64_effect_step_data 0x100001247 0x55 (by decide))
    (push_r64_effect_exact_data 0x100001247 0x55 (by decide)) rfl rfl rfl
  have spill : Changed s.external a.external (SpanAt (pushAddr s) 8) := by
    rw [push.mem]; exact change _ _ _ (by omega)
  have after : PartialReply a xs := buf.move spill (by unfold SpanAt; intros; omega)
  obtain ⟨u,pu,dst,zero,keep⟩ := addressChar ⟨push.ready,push.rip,wide,after.image.code charPutFound⟩
    after.image ((push.keep 7 (by decide)).trans ptr) ((push.keep 0 (by decide)).trans old) after.pointer
  have atU : PartialReply u xs := after.same pu.mem
  have addr : gpr u 0 + (gpr u 2 <<< 0) + 0 = bump replyBufferAddr xs.length := by
    rw [dst,zero]
    simp
  have data : octet u 6 = b.toBitVec := by
    rw [octet,keep 6 (by decide),push.keep 6 (by decide)]; exact src
  obtain ⟨v,store⟩ := store1250 pu.toSite (atU.image.write (by rw [addr]; exact area))
  rw [addr,data] at store
  have delta : Changed u.external v.external (SpanAt (bump replyBufferAddr xs.length) 1) := by
    rw [store.mem]; exact change _ _ _ (by omega)
  have bytes : Resident v.external replyBufferAddr (xs ++ [b]) := by
    rw [store.mem]
    exact atU.image.snoc atU.data (.inl (by omega)) (by omega)
  have live := delta.live atU.image
  obtain ⟨w,pw,kw⟩ := endChar ⟨store.ready,store.rip,wide,live.code charPutFound⟩
    (by rw [store.regs,keep 1 (by decide),push.keep 1 (by decide),one])
    (by rw [store.regs,zero])
  have slot : stackPtr w = pushAddr s :=
    (kw 4 (by decide)).trans ((congrFun store.regs 4).trans ((keep 4 (by decide)).trans push.sp))
  have saved : stackTop w = gpr s 5 := by
    change memLoad w.external (stackPtr w) 64 = _
    rw [slot,pw.mem,delta.load _ _ (by omega) (by unfold SpanAt; intros; omega),pu.mem,push.slot]
  have lw : Loaded w.external := by rw [pw.mem]; exact live
  obtain ⟨t,ready,rip,pop⟩ := ToolsTrace.popReg pw.toSite (lw.read (.inr (by rw [slot]; exact room)))
    0x125d 5 1 (pop_r64_effect_step_data 0x10000125c 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000125c 0x5d (by decide)) rfl rfl rfl
  have lt : Loaded t.external := by rw [pop.mem]; exact lw
  have first : Member charPutCode s := by rw [Member,p.rip]; decide
  have last : Member charPutCode w := by rw [Member,pw.rip]; decide
  refine ⟨t,.cons first push.trace ((store.path pu).join (pw.route.join (.cons last pop.trace (.nil _)))),
    ⟨ready,rip,wide,lt.code charPutFound⟩,by rw [pop.mem,pw.mem]; exact bytes,?_,?_⟩
  · rw [pop.mem,pw.mem]
    rw [pu.mem] at delta
    exact (spill.widen (fun _ h => Or.inl h)).trans (delta.widen (fun _ h => Or.inr h))
  · intro i ne
    by_cases rsp : i = 4
    · subst i
      change stackPtr t = stackPtr s
      rw [pop.rsp,slot,pushAddr]
      exact BitVec.sub_add_cancel _ 8
    by_cases rbp : i = 5
    · subst i
      exact pop.set.trans saved
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [pop.keep i (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨rsp,rbp⟩),
      kw i (by simp only [List.mem_singleton]; exact ne.2),store.regs,
      keep i (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨ne.1,ne.2,rbp⟩),
      push.keep i (by simp only [List.mem_singleton]; exact rsp)]

private theorem fitChar {b : UInt8} (p : Binary.Site charPutCode s 0x1242)
    (buf : PartialReply s xs) (room : stack s) (ptr : gpr s 7 = 0x10000c000)
    (src : octet s 6 = b.toBitVec) (old : gpr s 0 = word xs.length) (one : gpr s 1 = 1)
    (small : xs.length < 16384) :
    ∃ t, Stored charPutCode 0x1261 s t (xs ++ [b]) := by
  obtain ⟨a,pa,ea⟩ := branchChar p
  rw [one,ite_eq_right (by decide)] at pa
  have sp : stackPtr a = stackPtr s := congrFun ea 4
  have stackEq : pushAddr a = pushAddr s := by rw [pushAddr,sp]; rfl
  obtain ⟨u,path,pu,bytes,delta,keep⟩ := writeChar pa.toSite (buf.same pa.mem)
    (by unfold stack; rw [stackEq]; exact room) (by rw [ea,ptr])
    (b := b) (by rw [octet,ea]; exact src) (by rw [ea,old]) (by rw [ea,one]) small
  unfold writtenAt at delta
  rw [pa.mem,stackEq] at delta
  unfold stack at room
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have start := bump_nat replyBufferAddr xs.length (by omega)
  have addr : (0x10000c000 : Word).toNat = 0x10000c000 := rfl
  have n : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have cap : (0x10000c010 : Word).toNat = 0x10000c010 := rfl
  have f : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  have len : memLoad u.external 0x10000c008 64 = word xs.length := by
    rw [delta.load _ _ (by decide) (by unfold SpanAt; intros; omega),buf.count]
  obtain ⟨t,update,site,regs,inc,value,size⟩ := charUpdated (count := 1) pu (delta.live buf.image)
    (by rw [keep 7 (by decide),ea,ptr]) (by rw [keep 1 (by decide),ea]; exact one) len small
  have frame : Changed s.external t.external (putChanges s) :=
    (delta.widen (Q := putChanges s) (by unfold putChanges SpanAt; intros; omega)).trans
      (inc.widen (fun _ h => Or.inr (Or.inr h)))
  refine ⟨t,(pa.route.join path).join update,site,
    .fit ⟨frame.live buf.image,?_,?_,?_,?_,?_,?_,?_⟩,frame.widen (fun _ h => Or.inl h),?_⟩
  · rw [frame.load _ _ (by decide) (by unfold putChanges SpanAt; intros; omega),buf.pointer]
  · rw [List.length_append]; exact value
  · rw [List.length_append]; exact size
  · rw [frame.load _ _ (by decide) (by unfold putChanges SpanAt; intros; omega),buf.cap]
  · rw [frame.load _ _ (by decide) (by unfold putChanges SpanAt; intros; omega),buf.clear]
  · exact inc.bytes bytes (by rw [List.length_append,List.length_singleton]; omega)
      (by unfold SpanAt; rw [List.length_append,List.length_singleton]; intros; omega)
  · rw [List.length_append]; exact small
  · intro i ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [regs,keep i (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨ne.1,ne.2.2.1⟩),ea]

private theorem fullChar {ys : Bytes} (p : Binary.Site charPutCode s 0x1238)
    (buf : Descriptor s) (room : stack s) (ptr : gpr s 7 = 0x10000c000)
    (len : memLoad s.external 0x10000c008 64 = word 16384)
    (zero : gpr s 2 = 0) (over : 16384 < ys.length) :
    ∃ t, Stored charPutCode 0x1261 s t ys := by
  obtain ⟨a,pa,mark⟩ := charPutFlag p buf len ptr
  obtain ⟨u,pu,num,keep⟩ := skipChar pa (by rw [mark.regs,zero])
  have size : memLoad u.external 0x10000c008 64 = word 16384 := by rw [pu.mem]; exact mark.len
  have live : Loaded u.external := by rw [pu.mem]; exact mark.desc.image
  obtain ⟨t,update,site,regs,delta,value,_⟩ := charUpdated (count := 0) pu.toSite live
    (by rw [keep 7 (by decide),mark.regs,ptr]) num size (by decide)
  rw [pu.mem] at delta
  have frame : Changed a.external t.external (putChanges a) :=
    delta.widen (fun _ h => Or.inr (Or.inr h))
  have stk : stack a := by
    have sp : stackPtr a = stackPtr s := congrFun mark.regs 4
    unfold stack pushAddr
    rw [sp]; exact room
  refine ⟨t,(mark.path.join pu.route).join update,site,
    capped mark.desc mark.flag over stk frame value,
    (mark.frame.widen (Q := changes s) (fun _ h => Or.inr h)).trans (delta.widen (fun _ h => Or.inl (Or.inr (Or.inr h)))),?_⟩
  intro i ne
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
  rw [regs,keep i (by simp only [List.mem_singleton]; exact ne.2.1),mark.regs]

theorem charLocal :
    ∀ {s a : CPU} {xs : Bytes} {b : UInt8} {ret : Nat}, Accum s xs → ToolsShared.Room s →
      gpr s 7 = 0x10000c000 → octet s 6 = b.toBitVec →
      ToolsTrace.Pushed s a 0x1210 (pcAt ret) → (pcAt ret).toNat < memoryLimit Mem →
      ∃ t, LibraryReturn s t ret (xs ++ [b]) ∧ ToolsTrace.LocalPath charPutCode a t := by
  intro s a xs b ret h room dst src call low
  obtain ⟨stk,spill⟩ := pushed room call
  have sp := room.push
  unfold ToolsShared.Room at room
  have buf : Accum a xs := move h spill (by unfold SpanAt; intros; omega)
  have ptr := (call.keep 7 (by decide)).trans dst
  have site : Binary.Site charPutCode a 0x1210 :=
    ⟨call.ready,call.rip,wide,buf.descriptor.image.code charPutFound⟩
  obtain ⟨u,pu,old,one,rem,keep⟩ :=
    charLimit site buf.descriptor.image ptr (count buf) buf.descriptor.cap (by omega)
  have here : Accum u xs := buf.same pu.mem
  have slot : stackPtr u = stackPtr a := keep 4 (by decide)
  have space : stack u := by unfold stack pushAddr; rw [slot]; exact stk
  have ptrU := (keep 7 (by decide)).trans ptr
  have finish : ReturnAt charPutCode 0x1261 := by
    intro q p read target
    exact ⟨by rw [Member,p.rip]; decide,ToolsTrace.ret p read target rfl rfl⟩
  by_cases small : xs.length < 16384
  · rw [Nat.min_eq_left (Nat.le_of_lt small),ite_eq_left small] at pu
    rw [Nat.min_eq_left (Nat.le_of_lt small)] at old
    have byte : octet u 6 = b.toBitVec := by
      rw [octet,keep 6 (by decide),call.keep 6 (by decide)]; exact src
    obtain ⟨t,out⟩ := fitChar pu.toSite (here.partial (Nat.le_of_lt small)) space ptrU byte old one small
    exact (out.prepend pu keep).finish finish room call low
  have sat : 16384 ≤ xs.length := by omega
  rw [Nat.min_eq_right sat,ite_eq_right (by decide)] at pu
  rw [Nat.min_eq_right sat] at rem
  have len := count here
  rw [Nat.min_eq_right sat] at len
  obtain ⟨t,out⟩ := fullChar (ys := xs ++ [b]) pu.toSite here.descriptor space ptrU len rem
    (by rw [List.length_append,List.length_singleton]; omega)
  exact (out.prepend pu keep).finish finish room call low

theorem appendChar : AppendChar := by
  intro s a xs b ret h room dst src call low
  obtain ⟨t,out,_⟩ := charLocal h room dst src call low
  exact ⟨t,out⟩

end JobChannel.HTTPS.Agent.ProcessResults.Overflow
