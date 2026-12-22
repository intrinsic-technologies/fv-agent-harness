import Harness.Proofs.ProcessWorkRunDiagSigned
import Harness.Proofs.ProcessResultsDecimalDigits

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace Harness.Proofs.ProcessWorkRun.Diagnostic
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open JobChannel.HTTPS.Agent ToolsShared
open JobChannel.Controller (word natWord)
open ProcessResults.Decimal (minusCode shifted)
open ServiceElf.Buffer.Decimal (amount)

variable {s t origin : CPU} {sp : Word} {n : Nat}

private theorem x148a (h : ToolsTrace.Cursor minusCode origin s 0x148a) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x148e ∧ gpr t = setReg (gpr s) 10 ((gpr s 10).sshiftRight 32) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x148e
    (sar_r64_imm8_effect_step 0x10000148a 0x49 0xfa 0x20 (by decide) (by decide) (by decide))
    (sar_r64_imm8_effect_exact 0x10000148a 0x49 0xfa 0x20 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl)

private theorem x148e (h : ToolsTrace.Cursor minusCode origin s 0x148e)
    (read : DataReadable s (gpr s 7 + 16) 8) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1492 ∧ gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 7 + 16) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1492
    (mov_r64_m64_effect_step_data 0x10000148e 0x48 (by decide) 1 (.base 7 (.d8 16)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000148e 0x48 (by decide) 1 (.base 7 (.d8 16)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)

private theorem x1492 (h : ToolsTrace.Cursor minusCode origin s 0x1492) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1496 ∧ gpr t = setReg (gpr s) 2 (gpr s 8 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1496
    (lea_r64_effect_step 0x100001492 0x49 (by decide) 2 (.base 8 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001492 0x49 (by decide) 2 (.base 8 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)

private theorem x1496 (h : ToolsTrace.Cursor minusCode origin s 0x1496) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1499 ∧ gpr t = setReg (gpr s) 6 (gpr s 8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1499
    (mov_r64_r64_effect_step 0x100001496 0x4c 0xc6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001496 0x4c 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)

private theorem x1499 (h : ToolsTrace.Cursor minusCode origin s 0x1499) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x149c ∧ gpr t = setReg (gpr s) 6 (~~~(gpr s 6)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x149c
    (not_r64_effect_step 0x100001499 0x48 0xd6 (by decide) (by decide) (by decide))
    (not_r64_effect_exact 0x100001499 0x48 0xd6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)

private theorem x149c (h : ToolsTrace.Cursor minusCode origin s 0x149c) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x149f ∧ gpr t = setReg (gpr s) 6 (gpr s 6 + gpr s 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x149f
    (add_r64_r64_effect_step 0x10000149c 0x48 0xce (by decide) (by decide))
    (add_r64_r64_effect_exact 0x10000149c 0x48 0xce (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)

private theorem x149f (h : ToolsTrace.Cursor minusCode origin s 0x149f) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x14a1 ∧ gpr t = setReg (gpr s) 0 (((dword s 0) ^^^ (dword s 0)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14a1
    (xor_r32_r32_effect_step 0x10000149f 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x10000149f 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)

private theorem x14a1 (h : ToolsTrace.Cursor minusCode origin s 0x14a1) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x14a4 ∧ gpr t = gpr s ∧
      cond t 7 = !decide ((gpr s 1).toNat ≤ (gpr s 2).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14a4
    (cmp_r64_r64_effect_step 0x1000014a1 0x48 0xd1 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000014a1 0x48 0xd1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : JobChannel.CoreTransfer.status t = cmpSpec (gpr s 1) (gpr s 2) := sameFlags e.flags
  rw [JobChannel.CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

private theorem x14a4 (h : ToolsTrace.Cursor minusCode origin s 0x14a4) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x14a8 ∧ gpr t = setReg (gpr s) 0 (if cond s 7 then gpr s 6 else gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14a8
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x1000014a4 7 0x48 (by decide) 0xc6 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x1000014a4 7 0x48 (by decide) 0xc6 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)

private theorem x14a8 (h : ToolsTrace.Cursor minusCode origin s 0x14a8) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x14ab ∧ gpr t = gpr s ∧
      cond t 3 = !decide ((gpr s 0).toNat < (gpr s 10).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14ab
    (cmp_r64_r64_effect_step 0x1000014a8 0x4c 0xd0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000014a8 0x4c 0xd0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : JobChannel.CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 10) := sameFlags e.flags
  rw [JobChannel.CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

private theorem x14ab (h : ToolsTrace.Cursor minusCode origin s 0x14ab) :
    ∃ t, ToolsTrace.Cursor minusCode origin t (if cond s 3 then 0x14b7 else 0x14ad) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 3 then 0x14b7 else 0x14ad)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000014ab)
      (jcc_rel8_effect_step 0x1000014ab 3 0xa) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000014ab)
      (jcc_rel8_effect_exact 0x1000014ab 3 0xa) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x14b7 else pcAt 0x14ad) = _
                          cases cond s 3 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem x14b7 (h : ToolsTrace.Cursor minusCode origin s 0x14b7) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x14ba ∧ gpr t = gpr s ∧ cond t 4 = (gpr s 10 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14ba
    (test_r64_r64_effect_step 0x1000014b7 0x4d 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000014b7 0x4d 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (JobChannel.CoreTransfer.status t).ZF = ((gpr s 10 &&& gpr s 10) == 0) := e.flags.2.2.2.1
  rw [JobChannel.CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem x14ba (h : ToolsTrace.Cursor minusCode origin s 0x14ba) :
    ∃ t, ToolsTrace.Cursor minusCode origin t (if cond s 4 then 0x14e1 else 0x14bc) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x14e1 else 0x14bc)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000014ba)
      (jcc_rel8_effect_step 0x1000014ba 4 0x25) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000014ba)
      (jcc_rel8_effect_exact 0x1000014ba 4 0x25) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x14e1 else pcAt 0x14bc) = _
                          cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem x14bc (h : ToolsTrace.Cursor minusCode origin s 0x14bc)
    (read : DataReadable s (gpr s 7 + 0) 8) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x14bf ∧ gpr t = setReg (gpr s) 8 (gpr s 8 + memLoad s.external (gpr s 7 + 0) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14bf
    (add_r64_m64_effect_step_data 0x1000014bc 0x4c (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    (add_r64_m64_effect_exact_data 0x1000014bc 0x4c (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl)

private theorem x14bf (h : ToolsTrace.Cursor minusCode origin s 0x14bf) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x14c1 ∧ gpr t = setReg (gpr s) 0 (((dword s 0) ^^^ (dword s 0)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14c1
    (xor_r32_r32_effect_step 0x1000014bf 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000014bf 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)

private theorem x14c1 (h : ToolsTrace.Cursor minusCode origin s 0x14c1) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x14d0 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14d0
    (nop_m_effect_step 0x1000014c1 [0x66,0x66,0x66,0x66,0x66,0x66,0x2e] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x1000014c1 [0x66,0x66,0x66,0x66,0x66,0x66,0x2e] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem incrementDigits (room : Stack sp) (h : Binary.Site minusCode s 0x14e1) (mem : Loaded s.external)
    (ptr : gpr s 7 = descriptor sp) :
    ∃ t, ToolsTrace.PutBlock s t 0x14e5 (descriptor sp + 8)
      (memLoad s.external (descriptor sp + 8) 64 + gpr s 10) := by
  let am := AddrMode.base 7 (.d8 8)
  have area : Area (gpr s 7 + 8) 8 := by rw [ptr]; exact room.areas.2.1
  have pre : DataRmwPre (pcAt 0x14e1) (fun s => am.addr s (pcAt 0x14e1 + 4)) 8 s :=
    ⟨h.rip,mem.write area,mem.area _ _ area⟩
  have code := h.part (0x4c :: 0x01 :: am.modrm 2 :: am.tail) rfl (by unfold am; decide +kernel)
  obtain ⟨t,step,ready,e⟩ :=
    add_m64_r64_effect_step_data 0x1000014e1 0x4c (by decide) 2 am
      (by decide) (by decide) (by decide) s h.ready code pre
  have m := add_m64_r64_effect_exact_data 0x1000014e1 0x4c (by decide) 2 am
    (by decide) (by decide) (by decide) s h.ready code pre t step
  have ip : t.RIP = pcAt 0x14e5 := e.rip
  have path := ToolsTrace.record h
    (add_m64_r64_effect_step_data 0x1000014e1 0x4c (by decide) 2 am
      (by decide) (by decide) (by decide))
    (add_m64_r64_effect_exact_data 0x1000014e1 0x4c (by decide) 2 am
      (by decide) (by decide) (by decide)) pre rfl (by unfold am; decide +kernel)
    step (by unfold ToolsTrace.EncodingAt am; kernel_rfl)
    (ToolsTrace.writeAccess (mem.write area))
    (by rw [ip]; unfold ToolsTrace.Enough; kernel_rfl)
  dsimp only [am] at m e
  have regs : gpr t = gpr s := funext fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.mem _ _,.flags,.rip]; simp) rfl
  simp only [applyWrites,addMREffect,List.foldl_cons,List.foldl_nil,Write.apply] at m
  have addrEq : (AddrMode.base 7 (.d8 8)).addr s (0x1000014e1 +
      BitVec.ofNat 64 (3 + (AddrMode.base 7 (.d8 8)).tail.length)) = gpr s 7 + 8 := rfl
  rw [addrEq] at m
  change t.external = memStore s.external (gpr s 7 + 8)
    (memLoad s.external (gpr s 7 + 8) 64 + gpr s 10) at m
  rw [ptr] at m
  exact ⟨t,⟨step,ready,ip,regs,m,mem.write room.areas.2.1⟩,path⟩

private theorem digitSpace (h : Binary.Site minusCode s 0x148e) (buf : Buffer sp s 16)
    (arg : gpr s 7 = descriptor sp) (off : gpr s 8 = 16) :
    ∃ t, ToolsTrace.Cursor minusCode s t 0x14a8 ∧ gpr t 0 = 47 ∧
      gpr t 8 = 16 ∧ gpr t 10 = gpr s 10 ∧ gpr t 9 = gpr s 9 ∧
      gpr t 7 = descriptor sp ∧ gpr t 4 = gpr s 4 ∧ gpr t 14 = gpr s 14 := by
  obtain ⟨b,pb,eb⟩ := x148e h.tracked (buf.image.read (by rw [arg]; exact buf.stack.areas.2.2.1))
  have cap : gpr b 1 = 64 := by rw [eb,arg]; exact buf.capacity
  have start : gpr b 8 = 16 := by rw [eb]; exact off
  obtain ⟨c,pc,ec⟩ := x1492 pb
  obtain ⟨u,pu,ed⟩ := x1496 pc
  obtain ⟨e,pe,ee⟩ := x1499 pu
  obtain ⟨f,pf,ef⟩ := x149c pe
  obtain ⟨g,pg,eg⟩ := x149f pf
  obtain ⟨i,pi,ei,big⟩ := x14a1 pg
  obtain ⟨t,pt,et⟩ := x14a4 pi
  have gc : gpr g 1 = 64 := by rw [eg,ef,ee,ed,ec]; exact cap
  have plus : gpr g 2 = 17 := by rw [eg,ef,ee,ed,ec,start]; rfl
  have space : gpr g 6 = 47 := by
    rw [eg,ef,ee,ed,ec]
    change ~~~(gpr b 8) + gpr b 1 = _
    rw [start,cap]; rfl
  have none : gpr g 0 = 0 := by rw [eg,BitVec.xor_self]; rfl
  refine ⟨t,pt,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [et,ei,big,gc,plus,space,none]; rfl
  · rw [et,ei,eg,ef,ee,ed,ec]; exact start
  · rw [et,ei,eg,ef,ee,ed,ec,eb]; rfl
  · rw [et,ei,eg,ef,ee,ed,ec,eb]; rfl
  · rw [et,ei,eg,ef,ee,ed,ec,eb]; exact arg
  · rw [et,ei,eg,ef,ee,ed,ec,eb]; rfl
  · rw [et,ei,eg,ef,ee,ed,ec,eb]; rfl

theorem digitSetup (h : Binary.Site minusCode s 0x148a) (buf : Buffer sp s 16)
    (arg : gpr s 7 = descriptor sp) (off : gpr s 8 = 16)
    (count : gpr s 10 = amount n) (pos : 0 < n) (size : n ≤ 20) :
    ∃ t, ToolsTrace.Cursor minusCode s t 0x14d0 ∧
      gpr t 9 = gpr s 9 ∧ gpr t 8 = storage sp + word 16 ∧ gpr t 0 = 0 ∧
      gpr t 10 = word n ∧ gpr t 7 = descriptor sp ∧
      gpr t 4 = gpr s 4 ∧ gpr t 14 = gpr s 14 := by
  obtain ⟨a,pa,ga⟩ := x148a h.tracked
  have q : gpr a 10 = word n := by
    rw [ga]
    change (gpr s 10).sshiftRight 32 = _
    rw [count,shifted _ size]; rfl
  obtain ⟨b,pb,space,base,len,src,ptr,rsp,temp⟩ := digitSpace pa.toSite (buf.same pa.mem)
    (by rw [ga]; exact arg) (by rw [ga]; exact off)
  obtain ⟨c,pc,gc,test⟩ := x14a8 pb
  obtain ⟨d,pd,gd⟩ := x14ab pc
  have fit : (47 : Word).toNat ≥ (word n).toNat := by
    rw [natWord (by omega)]
    change n ≤ 47
    omega
  rw [test,space,len,q,decide_eq_false (Nat.not_lt_of_ge fit)] at pd
  have select : ToolsTrace.Cursor minusCode s d 0x14b7 := pa.join pd
  obtain ⟨e,pe,ge,z⟩ := x14b7 select
  obtain ⟨u,pu,gu⟩ := x14ba pe
  have nz : word n ≠ 0 := by
    intro eq
    have v := congrArg BitVec.toNat eq
    rw [natWord (by omega)] at v
    exact (Nat.ne_of_gt pos) v
  rw [z,gd,gc,len,q,ite_eq_right (fun eq => nz (beq_iff_eq.mp eq))] at pu
  have up : gpr u 7 = descriptor sp := by rw [gu,ge,gd,gc,ptr]
  have bu : Buffer sp u 16 := buf.same pu.mem
  have zeroAddr : descriptor sp + 0 = descriptor sp := BitVec.add_zero _
  obtain ⟨v,pv,gv⟩ := x14bc pu (bu.image.read (by rw [up,zeroAddr]; exact buf.stack.areas.1))
  obtain ⟨w,pw,gw⟩ := x14bf pv
  obtain ⟨t,pt,gt⟩ := x14c1 pw
  refine ⟨t,pt,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [gt,gw,gv,gu,ge,gd,gc]
    change gpr b 9 = _
    rw [src,ga]; rfl
  · rw [gt,gw,gv,up,pu.mem,gu,ge,gd,gc,zeroAddr]
    change gpr b 8 + memLoad s.external (descriptor sp) 64 = _
    rw [base,buf.pointer,BitVec.add_comm]; rfl
  · rw [gt,gw,BitVec.xor_self]; rfl
  · rw [gt,gw,gv,gu,ge,gd,gc]; exact len.trans q
  · rw [gt,gw,gv]; exact up
  · rw [gt,gw,gv,gu,ge,gd,gc]
    change gpr b 4 = _
    rw [rsp,ga]; rfl
  · rw [gt,gw,gv,gu,ge,gd,gc]
    change gpr b 14 = _
    rw [temp,ga]; rfl

end Harness.Proofs.ProcessWorkRun.Diagnostic
