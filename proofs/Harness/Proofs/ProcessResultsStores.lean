import Harness.Proofs.ProcessResultsBody

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsElf (outputCode outputFound headerAddr)
open Controller (word word32 natWord natWord32 octet_wide)
variable {s t u origin : CPU} {addr : Word} {bs xs : Bytes} {pc : Nat}

open ToolsElf (HeaderSpace resultTag sizePC SizeState site remap)

private theorem byteStore {x : Word} {v : BitVec 8} {j : Nat}
    (w : ToolsTrace.PutBlock s t j x v) : PutByte s t j x v :=
  ⟨w.next,w.ready,w.rip,w.regs,w.mem,w.access⟩

private theorem at1eb (h : ToolsTrace.Cursor outputCode origin s 0x1eb) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x1ed ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1ed
    (test_r32_r32_effect_step 0x1000001eb 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000001eb 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem at1ed (h : ToolsTrace.Cursor outputCode origin s 0x1ed) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x1f0 ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (if cond s 4 then 1 else 0) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1f0
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step 0x1000001ed 4 0xc0 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact 0x1000001ed 4 0xc0 (by decide) (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem at1f0 (h : ToolsTrace.Cursor outputCode origin s 0x1f0) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x1f2 ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (octet s 0 ||| 0x80) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1f2
    (or_al_imm8_effect_step 0x1000001f0 0x80)
    (or_al_imm8_effect_exact 0x1000001f0 0x80)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem at1f5 (h : ToolsTrace.Cursor outputCode origin s 0x1f5)
    (read : DataReadable s 0x10000c008 4) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x1fb ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external 0x10000c008 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1fb
    (mov_r32_m32_low_effect_step_data 0x1000001f5 0 (.rip 0xbe0d) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x1000001f5 0 (.rip 0xbe0d) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem at1fb (h : ToolsTrace.Cursor outputCode origin s 0x1fb) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x1ff ∧
      gpr t = setReg (gpr s) 2 ((gpr s 5 + (-0x2c#64))) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1ff
    (lea_r64_effect_step 0x1000001fb 0x48 (by decide) 2 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000001fb 0x48 (by decide) 2 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem at1ff (h : ToolsTrace.Cursor outputCode origin s 0x1ff) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x201 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x201
    (xor_r32_r32_effect_step 0x1000001ff 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x1000001ff 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem at201 (h : ToolsTrace.Cursor outputCode origin s 0x201) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x204 ∧
      gpr t = setReg (gpr s) 9 ((dword s 9 ^^^ dword s 9).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x204
    (xor_r32_r32_rex_effect_step 0x100000201 0x45 0xc9 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100000201 0x45 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl

private theorem at210 (h : ToolsTrace.Cursor outputCode origin s 0x210) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x212 ∧
      gpr t = setReg (gpr s) 6 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x212
    (mov_r32_r32_effect_step 0x100000210 0xc6 (by decide))
    (mov_r32_r32_effect_exact 0x100000210 0xc6 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at212 (h : ToolsTrace.Cursor outputCode origin s 0x212) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x214 ∧
      gpr t = setReg (gpr s) 6 ((dword s 6 >>> shiftCount 32 (octet s 1)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x214
    (shr_r32_cl_effect_step 0x100000212 0xee (by decide) (by decide))
    (shr_r32_cl_effect_exact 0x100000212 0xee (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

private theorem at217 (h : ToolsTrace.Cursor outputCode origin s 0x217) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x21b ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 0x8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x21b
    (add_r64_imm8_effect_step 0x100000217 0x48 0xc1 0x8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100000217 0x48 0xc1 0x8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem at21b (h : ToolsTrace.Cursor outputCode origin s 0x21b) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x21e ∧
      gpr t = setReg (gpr s) 2 (gpr s 2 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x21e
    (inc_r64_effect_step 0x10000021b 0x48 0xc2 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000021b 0x48 0xc2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem at21e (h : ToolsTrace.Cursor outputCode origin s 0x21e) :
    ∃ t, ToolsTrace.Cursor outputCode origin t 0x222 ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 1 == 0x20) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x222
    (cmp_r64_imm8_effect_step 0x10000021e 0x48 0xf9 0x20 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x10000021e 0x48 0xf9 0x20 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 1) 0x20 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem at222 (h : ToolsTrace.Cursor outputCode origin s 0x222) :
    ∃ t, ToolsTrace.Cursor outputCode origin t (if cond s 5 then 0x210 else 0x224) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x210 else 0x224)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000222) (jcc_rel8_effect_step 0x100000222 5 0xec) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000222) (jcc_rel8_effect_exact 0x100000222 5 0xec) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x210 else pcAt 0x224) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem store1f2 (h : Binary.Site outputCode s 0x1f2)
    (w : DataWritable s (gpr s 5 + (-0x2d#64)) 1) :
    ∃ t, ToolsTrace.PutBlock s t 0x1f5 (gpr s 5 + (-0x2d#64)) (octet s 0) := by
  refine ToolsTrace.putBlock h 0x1f5 w (octet s 0)
    (mov_m8_r8_effect_step_data 0x1000001f2 0 (by decide) (.base 5 (.d8 0xd3)) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x1000001f2 0 (by decide) (.base 5 (.d8 0xd3)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

theorem store214 (h : Binary.Site outputCode s 0x214)
    (w : DataWritable s (gpr s 2 + 0x0) 1) :
    ∃ t, ToolsTrace.PutBlock s t 0x217 (gpr s 2 + 0x0) (octet s 6) := by
  refine ToolsTrace.putBlock h 0x217 w (octet s 6)
    (mov_m8_r8_rex_effect_step_data 0x100000214 0x40 (by decide) 6 (.base 2 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100000214 0x40 (by decide) 6 (.base 2 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

theorem storeTag (p : Binary.Site outputCode s 0x1eb)
    (space : DataWritable s (headerAddr s) 1) :
    ∃ t, ToolsTrace.LocalPath outputCode s t ∧ t.RIP = pcAt 0x1f5 ∧ ReadyToStep t ∧
      gpr t 5 = gpr s 5 ∧ gpr t 13 = gpr s 13 ∧ gpr t 4 = gpr s 4 ∧ gpr t 14 = gpr s 14 ∧ gpr t 12 = gpr s 12 ∧
      Binary.Change s t (headerAddr s).toNat ((headerAddr s).toNat + 1) ∧
      Resident t.external (headerAddr s) [resultTag (dword s 0 != 0)] := by
  obtain ⟨a,pa,ea,test⟩ := at1eb p.tracked
  obtain ⟨b,pb,eb⟩ := at1ed pa
  obtain ⟨c,pc,ec⟩ := at1f0 pb
  have addr : gpr c 5 = gpr s 5 := by rw [ec,eb,ea]; rfl
  have mid : octet b 0 = if dword s 0 == 0 then 1 else 0 := by
    rw [octet,eb,test]
    exact narrow _ _
  have out : UInt8.ofBitVec (octet c 0) = resultTag (dword s 0 != 0) := by
    have x : octet c 0 = octet b 0 ||| 0x80 := by rw [octet,ec]; exact narrow _ _
    rw [x,mid,resultTag,bne]
    cases (dword s 0 == 0) <;> rfl
  obtain ⟨t,w⟩ := store1f2 pc.toSite (by rw [addr]; exact space.of_external_eq pc.mem)
  rw [addr] at w
  refine ⟨t,w.path pc,w.rip,w.ready,by rw [w.regs,addr],by rw [w.regs,ec,eb,ea]; rfl,
    by rw [w.regs,ec,eb,ea]; rfl,by rw [w.regs,ec,eb,ea]; rfl,
    by rw [w.regs,ec,eb,ea]; rfl,(Binary.Change.still pc.mem).then (byteStore w).change,?_⟩
  rw [← out]
  exact one_byte (byteStore w).read

theorem sizeDigit {x : Word} {v : BitVec 32} {i : Nat}
    (st : SizeState x v i s) (space : WritableRange s x 4) (lt : i < 4) :
    ∃ t, ByteStep outputCode s t (bump x i) (ofLength v i) ∧ SizeState x v (i+1) t ∧
      gpr t 5 = gpr s 5 ∧ gpr t 13 = gpr s 13 ∧
      gpr t 4 = gpr s 4 ∧ gpr t 14 = gpr s 14 ∧ gpr t 12 = gpr s 12 ∧ ToolsTrace.LocalPath outputCode s t := by
  have p := st.pos
  rw [sizePC,ite_eq_left lt] at p
  obtain ⟨a,pa,ea⟩ := at210 p.tracked
  obtain ⟨b,pb,eb⟩ := at212 pa
  have dst : gpr b 2 + 0 = bump x i := by
    rw [eb,ea]; exact (Controller.plus_zero _).trans st.ptr
  have count' : shiftCount 32 (octet a 1) = i*8 := by
    have old : gpr a 1 = shiftWord i := by rw [ea]; exact st.shift
    rw [octet,old,shift_count lt]
  have val : dword a 6 = v := by rw [dword,ea]; exact (low32 _).trans st.size
  have digit : UInt8.ofBitVec (octet b 6) = ofLength v i := by
    rw [octet,eb,count',val]; exact length_byte _ _
  obtain ⟨c,w⟩ := store214 pb.toSite (by rw [dst]; exact (space.bytes i lt).of_external_eq pb.mem)
  rw [dst] at w
  have map := remap st.mapped ((Binary.Change.still pb.mem).then (byteStore w).change)
    (by rw [space.address lt]; exact Nat.le_trans space.start (Nat.le_add_right ..))
    (Nat.le_of_lt (bump x i).isLt)
  obtain ⟨d,pd,ed⟩ := at217 (site outputFound map w.ready w.rip p.wide).tracked
  obtain ⟨e,pe,ee⟩ := at21b pd
  obtain ⟨f,pf,ef,test⟩ := at21e pe
  obtain ⟨t,pt,et⟩ := at222 pf
  have shift : gpr e 1 = shiftWord (i+1) := by
    have prev : gpr c 1 = shiftWord i := by rw [w.regs,eb,ea]; exact st.shift
    rw [ee,ed,prev]; exact next_shift _
  simp only [test,shift,back_edge lt,decide_eq_true_eq] at pt
  refine ⟨t,(byteStore w).between pb.forget pt.forget digit,⟨pt.toSite,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,(w.path pb).join pt.route⟩
  · exact remap map (Binary.Change.still (lo := endText) (hi := endText) pt.mem) (Nat.le_refl _) (by decide)
  · have ptr : gpr d 2 = bump x i := by rw [ed,w.regs,eb,ea]; exact st.ptr
    rw [et,ef,ee,ptr,bump_add]; rfl
  · rw [et,ef,shift]
  · rw [dword,et,ef,ee,ed,w.regs,eb,ea]; exact st.size
  all_goals rw [et,ef,ee,ed,w.regs,eb,ea]; rfl

theorem encodeSize {x : Word} {v : BitVec 32}
    (st : SizeState x v 0 s) (space : WritableRange s x 4) :
    ∃ t, ToolsTrace.LocalPath outputCode s t ∧ Binary.Site outputCode t 0x224 ∧
      Binary.Change s t x.toNat (x.toNat+4) ∧ Resident t.external x (le32 v.toNat) ∧
      gpr t 5 = gpr s 5 ∧ gpr t 13 = gpr s 13 ∧ gpr t 4 = gpr s 4 ∧ gpr t 14 = gpr s 14 ∧ gpr t 12 = gpr s 12 := by
  obtain ⟨t,_,last,ch,mem⟩ := fillAt outputCode (le32 v.toNat)
    (fun i q => SizeState x v i q ∧ ToolsTrace.LocalPath outputCode s q ∧
      gpr q 5 = gpr s 5 ∧ gpr q 13 = gpr s 13 ∧ gpr q 4 = gpr s 4 ∧ gpr q 14 = gpr s 14 ∧ gpr q 12 = gpr s 12)
    space.bound ⟨st,.nil _,rfl,rfl,rfl,rfl,rfl⟩ (by
      rintro i lt b ⟨pos,path,bp,cap,sp,flag,args⟩ delta
      rw [← digitValue _ lt]
      obtain ⟨u,step,pos',bp',cap',sp',flag',args',trace⟩ := sizeDigit pos (space.move delta) lt
      exact ⟨u,step,pos',path.join trace,bp'.trans bp,cap'.trans cap,sp'.trans sp,flag'.trans flag,args'.trans args⟩)
  exact ⟨t,last.2.1,last.1.pos,ch,mem,last.2.2⟩

theorem buildHeaderFrame {n : Nat} (h : HeaderSpace s n) :
    ∃ t, ToolsTrace.LocalPath outputCode s t ∧ Binary.Site outputCode t 0x224 ∧
      Resident t.external (headerAddr s) (resultTag (dword s 0 != 0) :: le32 n) ∧
      Binary.Change s t (headerAddr s).toNat ((headerAddr s).toNat + 5) ∧
      gpr t 5 = gpr s 5 ∧ gpr t 13 = gpr s 13 ∧ gpr t 4 = gpr s 4 ∧ gpr t 14 = gpr s 14 ∧ gpr t 12 = gpr s 12 := by
  have bound := h.space.bound
  obtain ⟨a,path,ip,ready,bp,cap,sp,flag,args,ch,tag⟩ := storeTag h.pc
    (by simpa only [bump_zero] using h.space.bytes 0 (by decide))
  have map := remap h.mapped ch h.space.start (by omega)
  have data := ch.resident h.bytes
    (by rw [show (le32 n).length = 4 by rfl]; exact Nat.le_trans (by decide) h.above) (by omega)
  have len := resident32 (x := n.toUInt8) (y := (n/256).toUInt8)
    (z := (n/65536).toUInt8) (w := (n/16777216).toUInt8) (xs := []) data
  rw [le32_exact h.fits] at len
  obtain ⟨b,pb,eb⟩ := at1f5 (site outputFound map ready ip h.pc.wide).tracked (ch.read h.readable)
  obtain ⟨c,pc,ec⟩ := at1fb pb
  obtain ⟨d,pd,ed⟩ := at1ff pc
  obtain ⟨e,pe,ee⟩ := at201 pd
  obtain ⟨f,pf,ef⟩ := ToolsTrace.exec pe 0x210
    (nop_m_effect_step 0x100000204 [0x66,0x66,0x66,0x2e] (by decide) (by decide)
      (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100000204 [0x66,0x66,0x66,0x2e] (by decide) (by decide)
      (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide))
    pe.rip rfl rfl rfl rfl
  have regs : gpr f = gpr e :=
    funext fun j => ef.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  have same := Binary.Change.still (lo := endText) (hi := endText) pf.mem
  have st : SizeState (bump (headerAddr s) 1) (memLoad a.external 0x10000c008 32) 0 f := by
    refine ⟨pf.toSite,remap map same (Nat.le_refl _) (by decide),?_,?_,?_⟩
    · have fp : gpr b 5 = gpr s 5 := by rw [eb]; exact bp
      rw [regs,ee,ed,ec,fp,bump_zero,bump,headerAddr,BitVec.add_assoc]
      rfl
    · rw [regs,ee,ed,BitVec.xor_self]; rfl
    · rw [dword,regs,ee,ed,ec,eb]; exact low32 _
  have space : WritableRange f (bump (headerAddr s) 1) 4 :=
    ((h.space.slice (by decide) (by omega)).move ch).move same
  obtain ⟨t,tail,pc',delta,body,fp,limit,stk,exitFlag,argEnd⟩ := encodeSize st space
  rw [len] at body
  have next : (bump (headerAddr s) 1).toNat = (headerAddr s).toNat + 1 :=
    h.space.address (by decide)
  have old := delta.resident (show Resident f.external _ _ from by rw [pf.mem]; exact tag)
    (by rw [next]; exact Nat.le_refl _) (by omega)
  refine ⟨t,(path.join pf.route).join tail,pc',old.append body,?_,?_,?_,?_,?_,?_⟩
  · exact ((ch.expand (Nat.le_refl _) (by omega)).then (Binary.Change.still pf.mem)).then
      (delta.expand (by omega) (by omega))
  · rw [fp,regs,ee,ed,ec,eb]; exact bp
  · rw [limit,regs,ee,ed,ec,eb]; exact cap

  · rw [stk,regs,ee,ed,ec,eb]; exact sp
  · rw [exitFlag,regs,ee,ed,ec,eb]; exact flag
  · rw [argEnd,regs,ee,ed,ec,eb]; exact args

end JobChannel.HTTPS.Agent.ProcessResults
