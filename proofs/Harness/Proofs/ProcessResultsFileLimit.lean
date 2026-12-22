import Harness.Proofs.ProcessResultsFileLoop

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body1d87 body1d87Found body1e7f body1e7fFound)
open ToolsElf (readEntryCode)
open Controller (word word32 natWord natWord32 octet_wide)
variable {s t u origin : CPU} {addr : Word} {bs xs : Bytes} {pc : Nat}

private theorem pc1e19 (h : ToolsTrace.Cursor body1d87 origin s 0x1e19) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1e1c ∧
      gpr t = setReg (gpr s) 3 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e1c
    (mov_r64_r64_effect_step 0x100001e19 0x4c 0xe3 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001e19 0x4c 0xe3 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 3) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)⟩

private theorem pc1e1c (h : ToolsTrace.Cursor body1d87 origin s 0x1e1c) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1e1f ∧
      gpr t = setReg (gpr s) 12 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e1f
    (mov_r64_r64_effect_step 0x100001e1c 0x4d 0xec (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001e1c 0x4d 0xec (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 12) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl)⟩

private theorem pc1e1f (h : ToolsTrace.Cursor body1d87 origin s 0x1e1f) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1e22 ∧
      gpr t = setReg (gpr s) 12 (gpr s 12 + gpr s 8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e22
    (add_r64_r64_effect_step 0x100001e1f 0x4d 0xc4 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100001e1f 0x4d 0xc4 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 12) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc1e5f (h : ToolsTrace.Cursor body1d87 origin s 0x1e5f) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1e66 ∧
      gpr t = setReg (gpr s) 7 (0x10000c000) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e66
    (lea_r64_effect_step 0x100001e5f 0x48 (by decide) 7 (.rip 0xa19a) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001e5f 0x48 (by decide) 7 (.rip 0xa19a) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 7) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)⟩

private theorem pc1e66 (h : ToolsTrace.Cursor body1d87 origin s 0x1e66) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1e69 ∧
      gpr t = setReg (gpr s) 6 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e69
    (mov_r64_r64_effect_step 0x100001e66 0x48 0xde (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001e66 0x48 0xde (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)⟩

private theorem pc1e69 (h : ToolsTrace.Cursor body1d87 origin s 0x1e69) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1e6c ∧
      gpr t = setReg (gpr s) 2 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e6c
    (mov_r64_r64_effect_step 0x100001e69 0x4c 0xea (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001e69 0x4c 0xea (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)⟩

private theorem at1e22 (h : ToolsTrace.Cursor body1d87 origin s 0x1e22) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1e29 ∧
      gpr t = gpr s ∧
      cond t 12 = decide ((gpr s 12).toInt < (0x3fc1#64).toInt) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e29
    (cmp_r64_imm32_effect_step 0x100001e22 0x49 0xfc 0x3fc1 (by decide) (by decide) (by decide))
    (cmp_r64_imm32_effect_exact 0x100001e22 0x49 0xfc 0x3fc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 12) (0x3fc1#64) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_12,f,Refine.cmpSpec_lt]

private theorem at1e29 (h : ToolsTrace.Cursor body1d87 origin s 0x1e29) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t (if cond s 12 then 0x1e5f else 0x1e2b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 12 then 0x1e5f else 0x1e2b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001e29) (jcc_rel8_effect_step 0x100001e29 12 0x34) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001e29) (jcc_rel8_effect_exact 0x100001e29 12 0x34) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 12 then pcAt 0x1e5f else pcAt 0x1e2b) = _; cases cond s 12 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem readCutoff (h : Binary.Site body1d87 s 0x1e22) :
    ∃ t, ToolsTrace.Cursor body1d87 s t (if decide ((gpr s 12).toInt < (0x3fc1#64).toInt) then 0x1e5f else 0x1e2b) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,f⟩ := at1e22 h.tracked
  obtain ⟨t,pt,et⟩ := at1e29 pa
  rw [f] at pt
  exact ⟨t,pt,et.trans ea⟩

private theorem at1e2b (h : ToolsTrace.Cursor body1d87 origin s 0x1e2b) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1e30 ∧
      gpr t = setReg (gpr s) 2 (0x3fc0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e30
    (mov_r32_imm32_effect_step 0x100001e2b 0xba (by decide) 0x3fc0)
    (mov_r32_imm32_effect_exact 0x100001e2b 0xba (by decide) 0x3fc0)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem at1e30 (h : ToolsTrace.Cursor body1d87 origin s 0x1e30) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1e33 ∧
      gpr t = setReg (gpr s) 2 (gpr s 2 - gpr s 8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e33
    (sub_r64_r64_effect_step 0x100001e30 0x4c 0xc2 (by decide) (by decide))
    (sub_r64_r64_effect_exact 0x100001e30 0x4c 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem at1e33 (h : ToolsTrace.Cursor body1d87 origin s 0x1e33) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1e3a ∧
      gpr t = setReg (gpr s) 13 (0x10000c000) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e3a
    (lea_r64_effect_step 0x100001e33 0x4c (by decide) 5 (.rip 0xa1c6) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001e33 0x4c (by decide) 5 (.rip 0xa1c6) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

private theorem at1e3a (h : ToolsTrace.Cursor body1d87 origin s 0x1e3a) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1e3d ∧
      gpr t = setReg (gpr s) 7 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e3d
    (mov_r64_r64_effect_step 0x100001e3a 0x4c 0xef (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001e3a 0x4c 0xef (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1e3d (h : ToolsTrace.Cursor body1d87 origin s 0x1e3d) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1e40 ∧
      gpr t = setReg (gpr s) 12 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e40
    (mov_r64_r64_effect_step 0x100001e3d 0x49 0xdc (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001e3d 0x49 0xdc (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

private theorem at1e40 (h : ToolsTrace.Cursor body1d87 origin s 0x1e40) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1e43 ∧
      gpr t = setReg (gpr s) 6 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e43
    (mov_r64_r64_effect_step 0x100001e40 0x48 0xde (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001e40 0x48 0xde (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at1e43 (h : ToolsTrace.Cursor body1d87 origin s 0x1e43) :
    ∃ t, ToolsTrace.Cursor body1d87 origin t 0x1e46 ∧
      gpr t = setReg (gpr s) 3 (gpr s 8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1e46
    (mov_r64_r64_effect_step 0x100001e43 0x4c 0xc3 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001e43 0x4c 0xc3 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem truncatedPut (h : Binary.Site body1d87 s 0x1e2b) :
    ∃ t, ToolsTrace.Cursor body1d87 s t 0x1e46 ∧
      gpr t 7 = 0x10000c000 ∧
      gpr t 6 = gpr s 3 ∧
      gpr t 2 = 16320 - gpr s 8 ∧ gpr t 3 = gpr s 8 ∧ gpr t 14 = gpr s 14 ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 ∧
      gpr t 13 = 0x10000c000 ∧ gpr t 15 = gpr s 15 := by
  obtain ⟨a0,p0,e0⟩ := at1e2b h.tracked
  obtain ⟨a1,p1,e1⟩ := at1e30 p0
  obtain ⟨a2,p2,e2⟩ := at1e33 p1
  obtain ⟨a3,p3,e3⟩ := at1e3a p2
  obtain ⟨a4,p4,e4⟩ := at1e3d p3
  obtain ⟨a5,p5,e5⟩ := at1e40 p4
  obtain ⟨a6,p6,e6⟩ := at1e43 p5
  refine ⟨a6,p6,?_⟩
  simp only [e6,e5,e4,e3,e2,e1,e0,setReg]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

structure CopyFromRead (s t : CPU) (off count : Nat) : Prop where
  path : ToolsTrace.Cursor body1d87 s t (if off+count ≤ 16320 then 0x1e6c else 0x1e46)
  dst : gpr t 7 = 0x10000c000
  src : gpr t 6 = gpr s 12
  len : gpr t 2 = word (min count (16320-off))
  fd : gpr t 14 = gpr s 14
  sp : gpr t 4 = gpr s 4
  bp : gpr t 5 = gpr s 5
  saved : if off+count ≤ 16320 then
      gpr t 12 = word (off+count) ∧ gpr t 3 = gpr s 12
    else gpr t 3 = word off ∧ gpr t 13 = 0x10000c000 ∧ gpr t 15 = 2

theorem positiveRead {off count : Nat} (h : Binary.Site body1d87 s 0x1e09)
    (offset : gpr s 8 = word off) (bytes : gpr s 0 = word count)
    (pos : 0 < count) (small : count ≤ 4096) (fits : off ≤ 16320) :
    ∃ t, CopyFromRead s t off count := by
  have sign : (gpr s 0).msb = false := by
    rw [bytes]
    exact BitVec.msb_eq_false_iff_two_mul_lt.mpr (by rw [natWord (by omega)]; omega)
  have nz : gpr s 0 ≠ 0 := by
    intro eq
    have got : (gpr s 0).toNat = count := by rw [bytes,natWord (by omega)]
    rw [eq] at got
    exact (Nat.ne_of_gt pos) got.symm
  obtain ⟨a,pa,ea⟩ := readBranch h sign
  rw [ite_eq_right nz] at pa
  obtain ⟨b,pb,eb⟩ := pc1e19 pa
  obtain ⟨c,pc,ec⟩ := pc1e1c pb
  obtain ⟨d,pd,ed⟩ := pc1e1f pc
  have sum : gpr d 12 = word (off+count) := by
    rw [ed,ec,eb,ea]
    change gpr s 0 + gpr s 8 = _
    rw [offset,bytes,BitVec.add_comm]
    exact (BitVec.ofNat_add ..).symm
  obtain ⟨e,pe,ee⟩ := readCutoff pd.toSite
  have nonneg : (word (off+count)).msb = false :=
    BitVec.msb_eq_false_iff_two_mul_lt.mpr (by rw [natWord (by omega)]; omega)
  have value : (gpr d 12).toInt = ↑(off+count : Nat) := by
    rw [sum,BitVec.toInt_eq_toNat_of_msb nonneg,natWord (by omega)]
  rw [value,show (0x3fc1#64).toInt = 16321 by rfl] at pe
  by_cases within : off+count ≤ 16320
  · rw [decide_eq_true (by omega),ite_eq_left rfl] at pe
    obtain ⟨f,pf,ef⟩ := pc1e5f pe
    obtain ⟨g,pg,eg⟩ := pc1e66 pf
    obtain ⟨t,pt,et⟩ := pc1e69 pg
    refine ⟨t,by rw [ite_eq_left within]; exact pd.join pt,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [et,eg,ef]; rfl
    · rw [et,eg,ef,ee,ed,ec,eb,ea]; rfl
    · rw [et,eg,ef,ee,ed,ec,eb,ea,Nat.min_eq_left (by omega)]; exact bytes
    · rw [et,eg,ef,ee,ed,ec,eb,ea]; rfl
    · rw [et,eg,ef,ee,ed,ec,eb,ea]; rfl
    · rw [et,eg,ef,ee,ed,ec,eb,ea]; rfl
    · rw [ite_eq_left within]
      exact ⟨by rw [et,eg,ef,ee]; exact sum,by rw [et,eg,ef,ee,ed,ec,eb,ea]; rfl⟩
  · rw [decide_eq_false (by omega),ite_eq_right (by decide : false ≠ true)] at pe
    obtain ⟨t,pt,dst,src,len,save,fd,sp,bp,ptr,flag⟩ := truncatedPut pe.toSite
    have old : gpr e 8 = word off := by rw [ee,ed,ec,eb,ea]; exact offset
    refine ⟨t,by rw [ite_eq_right within]; exact (pd.join pe).join pt,dst,?_,?_,?_,?_,?_,?_⟩
    · rw [src,ee,ed,ec,eb,ea]; rfl
    · rw [len,old,Nat.min_eq_right (by omega)]
      change BitVec.ofNat 64 16320 - BitVec.ofNat 64 off = _
      rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
      rfl
    · rw [fd,ee,ed,ec,eb,ea]; rfl
    · rw [sp,ee,ed,ec,eb,ea]; rfl
    · rw [bp,ee,ed,ec,eb,ea]; rfl
    · rw [ite_eq_right within,save,old]
      exact ⟨rfl,ptr,by rw [flag,ee,ed,ec,eb,ea]; rfl⟩

end JobChannel.HTTPS.Agent.ProcessResults
