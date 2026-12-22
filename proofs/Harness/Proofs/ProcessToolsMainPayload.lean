import Harness.Proofs.ProcessToolsMainDecode

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Controller (word word32 natWord natWord32 widen32 shrink32 ReplyHead)
open ToolsShared ToolsArgs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s origin : CPU} {r : ReplyHead} {off : Nat}

private theorem at125 (h : ToolsTrace.Cursor ToolsElf.inputCode origin s 0x125) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode origin t 0x12b ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((dword s 2).toNat < 0x1000) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x12b
    (cmp_r32_imm32_effect_step 0x100000125 0xfa 0x1000 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x100000125 0xfa 0x1000 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 2) 0x1000 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]
    rfl

private theorem at12b (h : ToolsTrace.Cursor ToolsElf.inputCode origin s 0x12b) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode origin t 0x12f ∧
      gpr t = setReg (gpr s) 2 ((if cond s 3 then dword s 13 else dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x12f
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x10000012b 3 0x41 (by decide) 0xd5 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x10000012b 3 0x41 (by decide) 0xd5 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem at12f (h : ToolsTrace.Cursor ToolsElf.inputCode origin s 0x12f) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode origin t 0x132 ∧
      gpr t = setReg (gpr s) 6 ((dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x132
    (mov_r32_r32_rex_effect_step 0x10000012f 0x44 0xc6 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000012f 0x44 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at132 (h : ToolsTrace.Cursor ToolsElf.inputCode origin s 0x132) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode origin t 0x135 ∧
      gpr t = setReg (gpr s) 6 (gpr s 6 + gpr s 12) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x135
    (add_r64_r64_effect_step 0x100000132 0x4c 0xe6 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100000132 0x4c 0xe6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

private theorem at135 (h : ToolsTrace.Cursor ToolsElf.inputCode origin s 0x135) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode origin t 0x137 ∧
      gpr t = setReg (gpr s) 7 ((dword s 7 ^^^ dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x137
    (xor_r32_r32_effect_step 0x100000135 0xff (by decide))
    (xor_r32_r32_effect_exact 0x100000135 0xff (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

private theorem at137 (h : ToolsTrace.Cursor ToolsElf.inputCode origin s 0x137) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode origin t 0x139 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x139
    (xor_r32_r32_effect_step 0x100000137 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000137 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem payloadClip (v : BitVec 32) :
    ((if !decide (v.toNat < 4096) then 4096#32 else v).setWidth 64) =
      word (min v.toNat 4096) := by
  apply BitVec.eq_of_toNat_eq
  have h := v.isLt
  rw [natWord (by omega),BitVec.toNat_setWidth]
  split
  · rename_i large
    simp only [Bool.not_eq_true',decide_eq_false_iff_not] at large
    change 4096 = _
    omega
  · rename_i small
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,Decidable.not_not] at small
    omega

theorem payloadOffer (p : Binary.Site ToolsElf.inputCode s 0x125) (cap : gpr s 13 = 4096) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode s t 0x139 ∧
      ToolsElf.Issued t 0 ((dword s 8).setWidth 64 + gpr s 12) (dword s 2).toNat ∧
      Keep s t [0,2,6,7] := by
  obtain ⟨a,pa,ea,test⟩ := at125 p.tracked
  obtain ⟨b,pb,eb⟩ := at12b pa
  obtain ⟨c,pc,ec⟩ := at12f pb
  obtain ⟨d,pd,ed⟩ := at132 pc
  obtain ⟨e,pe,ee⟩ := at135 pd
  obtain ⟨f,pf,ef⟩ := at137 pe
  have limit : gpr b 2 = word (min (dword s 2).toNat 4096) := by
    rw [eb,test]
    simp only [dword,ea,cap]
    exact payloadClip (dword s 2)
  refine ⟨f,pf,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rw [ef,BitVec.xor_self]; rfl
  · rw [ef,ee,BitVec.xor_self]; rfl
  · simp only [dword,ef,ee,ed,ec,eb,ea,setReg]
    rfl
  · rw [ef,ee,ed,ec]
    exact limit
  · rw [pf.rip]
    exact pf.toSite.part [0x0f,0x05] rfl rfl
  · intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    simp only [ef,ee,ed,ec,eb,ea,setReg,ite_eq_right ne.1,ite_eq_right ne.2.1,
      ite_eq_right ne.2.2.1,ite_eq_right ne.2.2.2]

private theorem payloadCheck (site : Binary.Site ToolsElf.inputCode s 0x117) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode s t
      (if (dword s 15).toNat ≤ (dword s 8).toNat then 0x196 else 0x125) ∧
      gpr t = setReg (setReg (gpr s) 14 1) 2 ((dword s 15 - dword s 8).setWidth 64) := by
  obtain ⟨a,p,e⟩ := ToolsTrace.exec site.tracked 0x11d
    (mov_r32_imm32_rex_effect_step 0x100000117 0x41 0xbe (by decide) (by decide) 1)
    (mov_r32_imm32_rex_effect_exact 0x100000117 0x41 0xbe (by decide) (by decide) 1)
    site.rip rfl rfl rfl rfl
  have ga : gpr a = setReg (gpr s) 14 1 := by
    refine written (t := a) (s := s) (d := 14) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl
  obtain ⟨b,q,f⟩ := ToolsTrace.exec p 0x120
    (mov_r32_r32_rex_effect_step 0x10000011d 0x44 0xfa (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000011d 0x44 0xfa (by decide) (by decide))
    p.rip rfl rfl rfl rfl
  have gb : gpr b = setReg (gpr a) 2 ((dword a 15).setWidth 64) := by
    refine written (t := b) (s := a) (d := 2) f.writes ?_
    intro j ne
    exact f.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl
  have lhs : dword b 2 = dword s 15 := by
    rw [dword,gb,dword,ga]
    exact ToolsArgs.narrow32 _
  have rhs : dword b 8 = dword s 8 := by rw [dword,gb,ga]; rfl
  obtain ⟨c,k,g⟩ := ToolsTrace.exec q 0x123
    (sub_r32_r32_rex_effect_step 0x100000120 0x44 0xc2 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x100000120 0x44 0xc2 (by decide) (by decide))
    q.rip rfl rfl rfl rfl
  have gc : gpr c = setReg (gpr b) 2 ((dword b 2 - dword b 8).setWidth 64) := by
    refine written (t := c) (s := b) (d := 2) g.writes ?_
    intro j ne
    exact g.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl
  have test : cond c 6 = decide ((dword s 15).toNat ≤ (dword s 8).toNat) := by
    have flags : CoreTransfer.status c = cmpSpec (dword b 2) (dword b 8) := sameFlags g.flags
    rw [CoreTransfer.cond,condHolds_6,flags,Refine.cmpSpec_CF,cmpSpec_ZF,
      Refine.toNat_lt_or_beq,lhs,rhs]
  obtain ⟨t,z,h⟩ := ToolsTrace.exec k (if cond c 6 then 0x196 else 0x125)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000123)
      (jcc_rel8_effect_step 0x100000123 6 0x71)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) k.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000123)
      (jcc_rel8_effect_exact 0x100000123 6 0x71)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) k.wide⟩))
    k.rip rfl rfl rfl (by
      change (if cond c 6 then pcAt 0x196 else pcAt 0x125) = _
      cases cond c 6 <;> rfl)
  have gt : gpr t = gpr c :=
    funext fun j => h.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  simp only [test,decide_eq_true_eq] at z
  refine ⟨t,z,?_⟩
  rw [gt,gc,lhs,rhs,gb,ga]
  funext j
  by_cases eq : j = 2
  · subst j
    rfl
  simp only [setReg,ite_eq_right eq]

structure PayloadTrap (s : CPU) (r : ReplyHead) (off : Nat) : Prop extends Registers s where
  site : Binary.Site ToolsElf.inputCode s 0x139
  count : gpr s 8 = word off
  more : off < r.size
  size : gpr s 15 = word r.size
  accepted : ToolsElf.afterHeader r = 0x10a
  header : Resident s.external 0x103feff83 r.bytes
  flag : gpr s 14 = 1
  call : ToolsElf.Issued s 0 (word off + 0x10001c0d0) (r.size-off)

private theorem PayloadLoop.check (loop : PayloadLoop s r off) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode s t (if r.size ≤ off then 0x196 else 0x125) ∧
      Registers t ∧ gpr t 14 = 1 ∧ gpr t 15 = word r.size ∧ gpr t 8 = word off ∧
      (dword t 2).toNat = r.size-off := by
  obtain ⟨t,p,g⟩ := payloadCheck loop.site
  have le := loop.remaining
  have small := r.small
  have lhs : dword s 15 = word32 r.size := by rw [dword,loop.size,shrink32 small]
  have rhs : dword s 8 = word32 off := by rw [dword,loop.count,shrink32 (by omega)]
  rw [lhs,rhs,natWord32 small,natWord32 (by omega)] at p
  have regs := loop.toRegisters.same p.mem (congrFun g 4) (congrFun g 5)
    (congrFun g 13) (congrFun g 12)
  refine ⟨t,p,regs,congrFun g 14,(congrFun g 15).trans loop.size,
    (congrFun g 8).trans loop.count,?_⟩
  have value : dword t 2 = word32 r.size - word32 off := by
    rw [dword,g,lhs,rhs]
    exact ToolsArgs.narrow32 _
  have order : word32 off ≤ word32 r.size :=
    BitVec.le_def.mpr (by rw [natWord32 (by omega),natWord32 small]; exact le)
  rw [value,BitVec.toNat_sub_of_le order,natWord32 small,natWord32 (by omega)]

theorem PayloadLoop.offer (loop : PayloadLoop s r off) (more : off < r.size) :
    ∃ t, Path OffGate s t ∧ t.external = s.external ∧ PayloadTrap t r off := by
  obtain ⟨a,p,regs,flag,size,count,left⟩ := loop.check
  rw [ite_eq_right (Nat.not_le_of_lt more)] at p
  obtain ⟨t,q,call,kept⟩ := payloadOffer p.toSite regs.cap
  have small := r.small
  have addr : (dword a 8).setWidth 64 + gpr a 12 = word off + 0x10001c0d0 := by
    rw [dword,count,shrink32 (by omega),widen32 (by omega),regs.base]
  rw [addr,left] at call
  have frame := regs.same q.mem (kept 4 (by decide)) (kept 5 (by decide))
    (kept 13 (by decide)) (kept 12 (by decide))
  have mem := q.mem.trans p.mem
  exact ⟨t,.early (.ofLocal (p.join q).route),mem,frame,q.toSite,
    (kept 8 (by decide)).trans count,more,(kept 15 (by decide)).trans size,loop.accepted,
    by rw [mem]; exact loop.header,(kept 14 (by decide)).trans flag,call⟩

theorem payloadDone (loop : PayloadLoop s r r.size) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode s t 0x196 ∧ Registers t ∧
      gpr t 14 = 1 ∧ gpr t 15 = word r.size := by
  obtain ⟨t,p,regs,flag,size,_,_⟩ := loop.check
  rw [ite_eq_left (Nat.le_refl _)] at p
  exact ⟨t,p,regs,flag,size⟩

end JobChannel.HTTPS.Agent.ProcessTools.Main
