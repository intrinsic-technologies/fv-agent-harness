import Harness.Proofs.ProcessToolsMainStart
import Harness.Proofs.ToolsElfMain

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Controller (word natWord)
open ToolsShared ToolsArgs
open ToolsElf (preludeCode preludeFound)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {origin s t u : CPU}

private theorem at87 (h : ToolsTrace.Cursor preludeCode origin s 0x87) :
    ∃ t, ToolsTrace.Cursor preludeCode origin t 0x8c ∧
      gpr t = setReg (gpr s) 2 (0x5) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x8c
    (mov_r32_imm32_effect_step 0x100000087 0xba (by decide) 0x5)
    (mov_r32_imm32_effect_exact 0x100000087 0xba (by decide) 0x5)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem at8c (h : ToolsTrace.Cursor preludeCode origin s 0x8c) :
    ∃ t, ToolsTrace.Cursor preludeCode origin t 0x8f ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 - dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x8f
    (sub_r32_r32_rex_effect_step 0x10000008c 0x44 0xc2 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x10000008c 0x44 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem at8f (h : ToolsTrace.Cursor preludeCode origin s 0x8f) :
    ∃ t, ToolsTrace.Cursor preludeCode origin t 0x95 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((dword s 2).toNat < 0x1000) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x95
    (cmp_r32_imm32_effect_step 0x10000008f 0xfa 0x1000 (by decide) (by decide))
    (cmp_r32_imm32_effect_exact 0x10000008f 0xfa 0x1000 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 2) 0x1000 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]
    rfl

private theorem at95 (h : ToolsTrace.Cursor preludeCode origin s 0x95) :
    ∃ t, ToolsTrace.Cursor preludeCode origin t 0x99 ∧
      gpr t = setReg (gpr s) 2 ((if cond s 3 then dword s 13 else dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x99
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x100000095 3 0x41 (by decide) 0xd5 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x100000095 3 0x41 (by decide) 0xd5 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem at99 (h : ToolsTrace.Cursor preludeCode origin s 0x99) :
    ∃ t, ToolsTrace.Cursor preludeCode origin t 0x9c ∧
      gpr t = setReg (gpr s) 0 ((dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x9c
    (mov_r32_r32_rex_effect_step 0x100000099 0x44 0xc0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100000099 0x44 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem at9c (h : ToolsTrace.Cursor preludeCode origin s 0x9c) :
    ∃ t, ToolsTrace.Cursor preludeCode origin t 0xa0 ∧
      gpr t = setReg (gpr s) 6 ((gpr s 0 + (gpr s 5 <<< 0) + 0x0)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa0
    (lea_r64_effect_step 0x10000009c 0x48 (by decide) 6 (.sib 0 (some 5) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000009c 0x48 (by decide) 6 (.sib 0 (some 5) 0 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem ata0 (h : ToolsTrace.Cursor preludeCode origin s 0xa0) :
    ∃ t, ToolsTrace.Cursor preludeCode origin t 0xa4 ∧
      gpr t = setReg (gpr s) 6 (gpr s 6 + (-0x2d#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa4
    (add_r64_imm8_effect_step 0x1000000a0 0x48 0xc6 0xd3 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x1000000a0 0x48 0xc6 0xd3 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

private theorem ata4 (h : ToolsTrace.Cursor preludeCode origin s 0xa4) :
    ∃ t, ToolsTrace.Cursor preludeCode origin t 0xa6 ∧
      gpr t = setReg (gpr s) 7 ((dword s 7 ^^^ dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa6
    (xor_r32_r32_effect_step 0x1000000a4 0xff (by decide))
    (xor_r32_r32_effect_exact 0x1000000a4 0xff (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

private theorem ata6 (h : ToolsTrace.Cursor preludeCode origin s 0xa6) :
    ∃ t, ToolsTrace.Cursor preludeCode origin t 0xa8 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0xa8
    (xor_r32_r32_effect_step 0x1000000a6 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000000a6 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem clip (v : BitVec 32) :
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

theorem reset (site : Binary.Site preludeCode s 0x60) :
    ∃ t, ToolsTrace.Cursor preludeCode s t 0x77 ∧
      gpr t = setReg (gpr s) 8 0 := by
  obtain ⟨a,p,e⟩ := ToolsTrace.exec site.tracked 0x63
    (xor_r32_r32_rex_effect_step 0x100000060 0x45 0xc0 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000060 0x45 0xc0 (by decide) (by decide))
    site.rip rfl rfl rfl rfl
  have ga : gpr a = setReg (gpr s) 8 ((dword s 8 ^^^ dword s 8).setWidth 64) := by
    refine written (t := a) (s := s) (d := 8) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl
  obtain ⟨t,q,f⟩ := ToolsTrace.exec p 0x77
    (jmp_rel8_effect_step_data 0x100000063 0x12 (Nat.lt_of_lt_of_le (by decide) p.wide))
    (jmp_rel8_effect_exact_data 0x100000063 0x12 (Nat.lt_of_lt_of_le (by decide) p.wide))
    p.rip rfl rfl rfl rfl
  have gt : gpr t = gpr a :=
    funext fun j => f.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  rw [BitVec.xor_self] at ga
  exact ⟨t,q,gt.trans ga⟩

theorem headerCheck (site : Binary.Site preludeCode s 0x77) :
    ∃ t, ToolsTrace.Cursor preludeCode s t (if (dword s 8).toNat ≤ 4 then 0x87 else 0x180) ∧
      gpr t = setReg (gpr s) 14 1 := by
  obtain ⟨a,p,e⟩ := ToolsTrace.exec site.tracked 0x7d
    (mov_r32_imm32_rex_effect_step 0x100000077 0x41 0xbe (by decide) (by decide) 1)
    (mov_r32_imm32_rex_effect_exact 0x100000077 0x41 0xbe (by decide) (by decide) 1)
    site.rip rfl rfl rfl rfl
  have ga : gpr a = setReg (gpr s) 14 1 := by
    refine written (t := a) (s := s) (d := 14) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl
  obtain ⟨b,q,f⟩ := ToolsTrace.exec p 0x81
    (cmp_r32_imm8_rex_effect_step 0x10000007d 0x41 0xf8 4 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x10000007d 0x41 0xf8 4 (by decide) (by decide) (by decide))
    p.rip rfl rfl rfl rfl
  have gb : gpr b = gpr a :=
    funext fun j => f.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  have test : cond b 7 = !decide ((dword s 8).toNat ≤ 4) := by
    have z : CoreTransfer.status b = cmpSpec (dword a 8) 4 := sameFlags f.flags
    have low : dword a 8 = dword s 8 := by rw [dword,ga]; rfl
    rw [CoreTransfer.cond,condHolds_7,z,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq,low]
    rfl
  obtain ⟨t,k,g⟩ := ToolsTrace.exec q (if cond b 7 then 0x180 else 0x87)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000081)
      (jcc_rel32_effect_step 0x100000081 7 0xf9) (fun _ ip =>
        ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) q.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000081)
      (jcc_rel32_effect_exact 0x100000081 7 0xf9) (fun _ ip =>
        ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) q.wide⟩))
    q.rip rfl rfl rfl (by
      change (if cond b 7 then pcAt 0x180 else pcAt 0x87) = _
      cases cond b 7 <;> rfl)
  have gt : gpr t = gpr b :=
    funext fun j => g.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  simp only [test,Bool.not_eq_true',decide_eq_false_iff_not,ite_not] at k
  exact ⟨t,k,gt.trans (gb.trans ga)⟩

private theorem offer (site : Binary.Site preludeCode s 0x8f) (cap : gpr s 13 = 4096) :
    ∃ t, ToolsTrace.Cursor preludeCode s t 0xa8 ∧
      ToolsElf.Issued t 0 ((dword s 8).setWidth 64 + ToolsElf.headerAddr s) (dword s 2).toNat ∧
      Keep s t [0,2,6,7] := by
  obtain ⟨a,pa,ea,test⟩ := at8f site.tracked
  obtain ⟨b,pb,eb⟩ := at95 pa
  obtain ⟨c,pc,ec⟩ := at99 pb
  obtain ⟨d,pd,ed⟩ := at9c pc
  obtain ⟨e,pe,ee⟩ := ata0 pd
  obtain ⟨f,pf,ef⟩ := ata4 pe
  obtain ⟨g,pg,eg⟩ := ata6 pf
  have limit : gpr b 2 = word (min (dword s 2).toNat 4096) := by
    rw [eb,test]
    simp only [dword,ea,cap]
    exact clip (dword s 2)
  refine ⟨g,pg,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rw [eg,BitVec.xor_self]; rfl
  · rw [eg,ef,BitVec.xor_self]; rfl
  · simp only [dword,eg,ef,ee,ed,ec,eb,ea,setReg]
    change (dword s 8).setWidth 64 + (gpr s 5 <<< 0) + 0 + (-0x2d#64) = _
    rw [BitVec.shiftLeft_zero,Controller.plus_zero,BitVec.add_assoc]
    rfl
  · rw [eg,ef,ee,ed,ec]
    exact limit
  · rw [pg.rip]
    exact pg.toSite.part [0x0f,0x05] rfl rfl
  · intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    simp only [eg,ef,ee,ed,ec,eb,ea,setReg,ite_eq_right ne.1,ite_eq_right ne.2.1,
      ite_eq_right ne.2.2.1,ite_eq_right ne.2.2.2]

structure HeaderTrap (s : CPU) (n : Nat) : Prop extends Registers s where
  site : Binary.Site preludeCode s 0xa8
  count : gpr s 8 = word n
  size : n < 5
  flag : gpr s 14 = 1
  call : ToolsElf.Issued s 0 (word n + 0x103feff83) (5-n)

theorem header {n : Nat} (site : Binary.Site preludeCode s 0x77) (reg : Registers s)
    (count : gpr s 8 = word n) (size : n < 5) :
    ∃ t, Path OffGate s t ∧ t.external = s.external ∧ HeaderTrap t n := by
  obtain ⟨u,q,gu⟩ := headerCheck site
  have low : (dword s 8).toNat = n := by
    rw [dword,count,Controller.shrink32 (by omega),Controller.natWord32 (by omega)]
  rw [low,ite_eq_left (show n ≤ 4 by omega)] at q
  obtain ⟨a,p,ga⟩ := at87 q
  obtain ⟨b,k,gb⟩ := at8c p
  rw [ga,gu] at gb
  have regs : Registers b := reg.same k.mem (congrFun gb 4) (congrFun gb 5)
    (congrFun gb 13) (congrFun gb 12)
  have idx : gpr b 8 = word n := (congrFun gb 8).trans count
  have remain : (dword b 2).toNat = 5-n := by
    have lhs : gpr b 2 = (5#32 - (gpr s 8).setWidth 32).setWidth 64 := by
      rw [gb,dword,dword,ga,gu]
      rfl
    rw [dword,lhs,count]
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with
      rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨t,r,call,keep⟩ := offer k.toSite regs.cap
  have buf : (dword b 8).setWidth 64 + ToolsElf.headerAddr b = word n + 0x103feff83 := by
    rw [ToolsElf.headerAddr,regs.bp,dword,idx,Controller.shrink32 (by omega),
      Controller.widen32 (by omega)]
    rfl
  rw [remain,buf] at call
  have same : Registers t := regs.same r.mem (keep 4 (by decide)) (keep 5 (by decide))
    (keep 13 (by decide)) (keep 12 (by decide))
  have flag : gpr b 14 = 1 := congrFun gb 14
  exact ⟨t,.early (.ofLocal (k.join r).route),r.mem.trans k.mem,
    same,r.toSite,(keep 8 (by decide)).trans idx,size,(keep 14 (by decide)).trans flag,call⟩

theorem firstHeader (site : Binary.Site preludeCode s 0x60) (reg : Registers s) :
    ∃ t, Path OffGate s t ∧ t.external = s.external ∧ HeaderTrap t 0 := by
  obtain ⟨u,q,gu⟩ := reset site
  have regs : Registers u := reg.same q.mem (congrFun gu 4) (congrFun gu 5)
    (congrFun gu 13) (congrFun gu 12)
  obtain ⟨t,path,mem,trap⟩ := header (n := 0) q.toSite regs (congrFun gu 8) (by decide)
  exact ⟨t,(Path.early (.ofLocal q.route)).join path,mem.trans q.mem,trap⟩

end JobChannel.HTTPS.Agent.ProcessTools.Main
