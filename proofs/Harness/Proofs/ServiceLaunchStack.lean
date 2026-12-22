import Harness.Proofs.ServiceLaunchMemory
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

open Kernel.Spec.Elf

variable [DataModel σ] [StackModel σ] {ra bp : Word}

theorem saveFrame [Separate σ] (h : Frame s 0x1984 2 [ra])
    (high : srcEnd + 16 ≤ (stackPtr s).toNat) :
    ∃ t, StartupPath s t ∧ Frame t 0x198d 1 [gpr s 5,ra] ∧
      Binary.Change s t ((stackPtr s).toNat-8) (stackPtr s).toNat ∧
      stackPtr t + 8 = stackPtr s ∧ (stackPtr t).toNat + 8 = (stackPtr s).toNat ∧
      Keep s t [0,4,5] ∧ gpr t 0 = 36 ∧ CodeIn (codeRange (pcAt 0x198d) [0x0f,0x05]) t := by
  obtain ⟨a,sa⟩ := (h.site consumePin).pushReg h.bank.room 0x1985 5 1
    (push_r64_effect_step_data 0x100001984 0x55 (by decide))
    (push_r64_effect_exact_data 0x100001984 0x55 (by decide)) rfl rfl rfl
  obtain ⟨pa,da⟩ := pushFrameStep h sa.step sa.ready sa.rip sa.keep sa.sp sa.slot sa.mem
  obtain ⟨b,hb,gb⟩ := at1985 (beginCursor (pa.site consumePin))
  obtain ⟨t,ht,gt⟩ := at1988 hb
  have sp : stackPtr t = stackPtr a := by change gpr t 4 = _; rw [gt,gb]; rfl
  have size : (stackPtr a).toNat + 8 = (stackPtr s).toNat := da.rsp
  have ma := Binary.store sa.mem (Nat.le_trans h.bank.room.low MemoryLayout.limit_le)
  rw [← sa.sp] at ma
  have checked := recordStep (h.site consumePin)
    (push_r64_effect_step_data 0x100001984 0x55 (by decide))
    (push_r64_effect_exact_data 0x100001984 0x55 (by decide))
    ⟨h.rip,h.bank.room⟩ sa.step pa.rip
  refine ⟨t,.cons (by rw [Member,h.rip]; decide) checked (.above ma (by unfold srcEnd at high; omega)) ht.route,pa.advance ht sp,
    (ma.expand (by omega) (by change (stackPtr a).toNat + 8 ≤ _; omega)).then (.still ht.mem),
    by rw [sp]; exact da.one,by rw [sp]; exact size,?_,by rw [gt]; rfl,
    ht.toSite.part [0x0f,0x05] rfl rfl⟩
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
  have same := sa.keep j (by simpa using hj.2.1)
  rw [gt,gb]
  simp only [setReg,hj.1,hj.2.2,ite_false,same]

/-- The pop between the comparison and conditional jump must preserve CF. -/
theorem popLength (h : Frame s 0x199d 1 [bp,ra]) :
    ∃ t, Frame t 0x199e 0 [ra] ∧ Restored s t 5 bp ∧ cond t 2 = cond s 2 := by
  have code := (h.site consumePin).part [0x5d] rfl rfl
  have pre : DataPopPre (pcAt 0x199d) s := ⟨h.rip,h.bank.used.1⟩
  obtain ⟨t,step,r,e⟩ := pop_r64_effect_step_data 0x10000199d 0x5d
    (by unfold PopOpcode; decide) (by decide) s h.ready code pre
  have m : t.external = s.external := pop_r64_effect_exact_data 0x10000199d 0x5d
    (by unfold PopOpcode; decide) s h.ready code pre t step
  have same : CoreTransfer.status t = CoreTransfer.status s :=
    e.agrees.agree .flags (by change _ ∉ [Component.reg 5,.reg 4,.rip]; decide) rfl
  have val : gpr t 5 = stackTop s := e.writes.1
  have sp : stackPtr t = stackPtr s + 8 := e.writes.2
  refine ⟨t,h.pop r e.rip m sp,⟨⟨walk_one step,m,sp⟩,step,val.trans h.bank.top,?_⟩,
    by rw [CoreTransfer.cond,CoreTransfer.cond,same]⟩
  intro j hj
  exact e.agrees.agree (.reg j) (by
    change _ ∉ [Component.reg 5,.reg 4,.rip]
    simp at hj ⊢; exact ⟨hj.2,hj.1⟩) rfl

omit [Bindings] [DataModel σ] [StackModel σ] in
theorem lengthGuard (x : Word) :
    decide ((x + (-0x401#64)).toNat < 0xfffffffffffffc00) =
      !decide (1 ≤ x.toNat ∧ x.toNat ≤ 1024) := by
  rw [Bool.eq_iff_iff,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,
    BitVec.toNat_add]
  change (x.toNat + 18446744073709550591) % 18446744073709551616 < _ ↔ _
  have := x.isLt
  omega

theorem restoreFrame (h : Frame s 0x198f 1 [bp,ra]) :
    ∃ t, StartupPath s t ∧
      Frame t (if 1 ≤ (gpr s 0).toNat ∧ (gpr s 0).toNat ≤ 1024 then 0x19a0 else 0x1a08) 0 [ra] ∧
      t.external = s.external ∧ stackPtr t = stackPtr s + 8 ∧
      Keep s t [1,4,5] ∧ gpr t 5 = bp := by
  obtain ⟨a,ha,ga⟩ := at198f (beginCursor (h.site consumePin))
  obtain ⟨b,hb,gb,f⟩ := at1996 ha
  have sp : stackPtr b = stackPtr s := by change gpr b 4 = _; rw [gb,ga]; rfl
  obtain ⟨c,pc,sc,fc⟩ := popLength (h.advance hb sp)
  obtain ⟨t,ht,gt⟩ := at199e (beginCursor (pc.site consumePin))
  have value : gpr a 1 = gpr s 0 + (-0x401#64) := by rw [ga]; rfl
  rw [fc,f,value,lengthGuard] at ht
  have next := pc.advance ht (congrFun gt 4)
  have checked := recordStep hb.toSite
    (pop_r64_effect_step_data 0x10000199d 0x5d (by unfold PopOpcode; decide) (by decide))
    (pop_r64_effect_exact_data 0x10000199d 0x5d (by unfold PopOpcode; decide))
    ⟨hb.rip,(h.advance hb sp).bank.used.1⟩ sc.step pc.rip
  refine ⟨t,hb.route.join (.cons (by rw [Member,hb.rip]; decide) checked (.still sc.mem) ht.route),
    ?_,ht.mem.trans (sc.mem.trans hb.mem),
    by rw [show stackPtr t = stackPtr c from congrFun gt 4,sc.rsp,sp]; rfl,?_,
    by rw [gt,sc.set]⟩
  · simpa only [Bool.not_eq_true',decide_eq_false_iff_not,ite_not] using next
  · intro j hj
    rw [gt,sc.keep j (by simp at hj ⊢; exact hj.2),gb,ga,setReg,
      ite_eq_right (by simp at hj; exact hj.1)]

end JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
