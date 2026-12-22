import Kernel.Proofs.FamilyVectorsPollNicEntry

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {t : Addr} {k : Nat} {y : View}

theorem sub352 (t : Addr) : t - 344 - 8 = t - 352 := by
  simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem sub360 (t : Addr) : t - 352 - 8 = t - 360 := by
  simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem callerAt (st : Stack t) (ret : Addr) (low : ret.toNat < 2^30) {m : Ram} {r : Regs}
    {pc f : Addr} (sp : r[4] = t - 352) :
    NetRun.Ready.Caller (t-352) ret ⟨pc,r,f,memStore m (t-352) ret⟩ := by
  refine ⟨sp,?_,?_,word64_at _ _ _,low⟩
  · rw [sub360]; exact st.inside 360 8 (by decide) (by decide)
  · exact (st.inside 352 8 (by decide) (by decide)).mono fun _ hp => hp.input

theorem netCallK (h : Head t k y) (st : Stack t) (hk : k < 32)
    (proc : y.regs[14] = Schedule.procAddr 0) (isnet : fdWord t k y.ram = 0x400)
    (on : canNet y.ram ≠ 0) (sp : y.regs[4] = t - 344) :
    SCert (((4+3)+(3+2))+1) y (fun z => z.pc = 0x209690 ∧
      NetRun.Ready.Caller (t-352) 0x2087b9 z ∧ KeepsRegs [0,1,2,3,4] y.regs z.regs ∧
      z.regs[4] = t - 352 ∧ z.ram = memStore y.ram (t-352) (0x2087b9 : Addr)) := by
  refine (Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Head.toNic h st hk proc isnet on).bind
    (m := 1) fun z1 q => ?_
  have sp1 : z1.regs[4] = t - 344 := (q.2.1 4 (by decide) (by decide)).trans sp
  have dest : z1.sp - 8 = t - 352 := by change z1.regs[4] - 8 = _; rw [sp1,sub352]
  have n352 := st.shift352
  have := st.lo
  have := st.hi
  refine Rules.callAt ip2087b4 0x209690 0x2087b9 (by decide +kernel) rfl (by decide) q.1
    (by rw [dest]; exact st.callee) (by rw [dest,n352]; omega) (by rw [dest,n352]; omega) ?_
  rw [dest,q.2.2]
  apply SCert.done
  have r4 : (z1.put 4 (t - 352))[4] = t - 352 := by simp [View.put]
  refine ⟨rfl,callerAt st _ (by decide) r4,?_,r4,rfl⟩
  intro j hj kj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kj
  have k4 : j ≠ 4 := fun e => kj (.inr (.inr (.inr (.inr e))))
  simp [View.put,Ne.symm k4]
  exact q.2.1 j hj (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)

theorem rxDoneCallK (st : Stack t) (pc : y.pc = 0x2087b9) (sp : y.regs[4] = t - 344) :
    SCert (4+1) y (fun z => z.pc = 0x209490 ∧
      NetRun.Ready.Caller (t-352) 0x2087ca z ∧ z.regs[13] = y.regs[14] ∧
      KeepsRegs [4,13,14] y.regs z.regs ∧ z.regs[4] = t - 352 ∧
      z.ram = memStore y.ram (t-352) (0x2087ca : Addr)) := by
  refine (Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.afterRx pc).bind (m := 1) fun z1 q => ?_
  have sp1 : z1.regs[4] = t - 344 := (q.2.2.1 4 (by decide) (by decide)).trans sp
  have dest : z1.sp - 8 = t - 352 := by change z1.regs[4] - 8 = _; rw [sp1,sub352]
  have n352 := st.shift352
  have := st.lo
  have := st.hi
  refine Rules.callAt ip2087c5 0x209490 0x2087ca (by decide +kernel) rfl (by decide) q.1
    (by rw [dest]; exact st.callee) (by rw [dest,n352]; omega) (by rw [dest,n352]; omega) ?_
  rw [dest,q.2.2.2]
  apply SCert.done
  have r4 : (z1.put 4 (t - 352))[4] = t - 352 := by simp [View.put]
  refine ⟨rfl,callerAt st _ (by decide) r4,?_,?_,r4,rfl⟩
  · simp [View.put]; exact q.2.1
  · intro j hj kj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at kj
    have k4 : j ≠ 4 := fun e => kj (.inl e)
    simp [View.put,Ne.symm k4]
    exact q.2.2.1 j hj (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)

theorem txDoneK (st : Stack t) (hk : k < 32) (pc : y.pc = 0x2087ca) (bp : y.regs[5] = t - 8)
    (idx : y.regs[12] = bump k) :
    SCert (7+(1+5)) y (fun z =>
      z.pc = (if memLoad y.ram (t-80) 64 = bump k + 1 then 0x20886a else 0x20877c) ∧
      z.regs[12] = bump k + 1 ∧ z.regs[13] = memLoad y.ram (t-80) 64 ∧
      z.regs[14] = y.regs[13] ∧ KeepsRegs [0,1,2,3,12,13,14,15] y.regs z.regs ∧
      ∃ v : BitVec 16, z.ram = memStore y.ram (t - 344#64 + bump (8*k + 6)) v) := by
  refine (Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.afterTx st pc bp).bind fun z1 q => ?_
  obtain ⟨pc1,r14,r13,keep1,ram1⟩ := q
  have bp1 : z1.regs[5] = t - 8 := (keep1 5 (by decide) (by decide)).trans bp
  have idx1 : z1.regs[12] = bump k := (keep1 12 (by decide) (by decide)).trans idx
  refine (Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.store st hk pc1 bp1 idx1).bind fun z2 r => ?_
  obtain ⟨pc2,regs2,v,ram2⟩ := r
  refine (Local.Kernel.Proofs.Direct.SlotModel.Borrow.poll_step pc2).weaken fun z3 a => ⟨?_,?_,?_,?_,?_,v,?_⟩
  · rw [a.pc,regs2,idx1,r13]
  · rw [a.index,regs2,idx1]
  · rw [a.keep 13 (by decide) (by decide),regs2,r13]
  · rw [a.keep 14 (by decide) (by decide),regs2,r14]
  · intro j hj kj
    rw [a.keep j hj (fun m => kj (by simp only [List.mem_cons,List.not_mem_nil,or_false] at m ⊢; omega)),
      regs2]
    exact keep1 j hj (fun m => kj (by simp only [List.mem_cons,List.not_mem_nil,or_false] at m ⊢; omega))
  · rw [a.ram,ram2,ram1]

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
