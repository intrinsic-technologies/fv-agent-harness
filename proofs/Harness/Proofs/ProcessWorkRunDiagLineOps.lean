import Harness.Proofs.ProcessWorkRunDiagBuffer
import X86Proofs.Instructions.Not.Generated.R.Triple

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace Harness.Proofs.ProcessWorkRun.Diagnostic
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open JobChannel.HTTPS.Agent ToolsShared
open ToolsElf (charPutCode charPutFound)
open JobChannel.Controller (word natWord)
variable {s t origin : CPU} {sp : Word} {off : Nat}

private theorem pc1210 (h : ToolsTrace.Cursor charPutCode origin s 0x1210)
    (read : DataReadable s (gpr s 7 + 8) 8) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x1214 ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 7 + 8) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1214
    (mov_r64_m64_effect_step_data 0x100001210 0x48 (by decide) 0 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100001210 0x48 (by decide) 0 (.base 7 (.d8 8)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)⟩

private theorem pc1214 (h : ToolsTrace.Cursor charPutCode origin s 0x1214)
    (read : DataReadable s (gpr s 7 + 16) 8) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x1218 ∧
      gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 7 + 16) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1218
    (mov_r64_m64_effect_step_data 0x100001214 0x48 (by decide) 1 (.base 7 (.d8 16)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100001214 0x48 (by decide) 1 (.base 7 (.d8 16)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)⟩

private theorem pc1218 (h : ToolsTrace.Cursor charPutCode origin s 0x1218) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x121c ∧
      gpr t = setReg (gpr s) 8 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x121c
    (lea_r64_effect_step 0x100001218 0x4c (by decide) 0 (.base 0 (.d8 1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001218 0x4c (by decide) 0 (.base 0 (.d8 1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)⟩

private theorem pc121c (h : ToolsTrace.Cursor charPutCode origin s 0x121c) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x121f ∧
      gpr t = setReg (gpr s) 9 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x121f
    (mov_r64_r64_effect_step 0x10000121c 0x49 0xc1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000121c 0x49 0xc1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)⟩

private theorem pc121f (h : ToolsTrace.Cursor charPutCode origin s 0x121f) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x1222 ∧
      gpr t = setReg (gpr s) 9 (~~~(gpr s 9)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1222
    (not_r64_effect_step 0x10000121f 0x49 0xd1 (by decide) (by decide) (by decide))
    (not_r64_effect_exact 0x10000121f 0x49 0xd1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)⟩

private theorem pc1222 (h : ToolsTrace.Cursor charPutCode origin s 0x1222) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x1225 ∧
      gpr t = setReg (gpr s) 9 (gpr s 9 + gpr s 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1225
    (add_r64_r64_effect_step 0x100001222 0x49 0xc9 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100001222 0x49 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc1225 (h : ToolsTrace.Cursor charPutCode origin s 0x1225) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x1227 ∧
      gpr t = setReg (gpr s) 2 (((dword s 2) ^^^ (dword s 2)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1227
    (xor_r32_r32_effect_step 0x100001225 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x100001225 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc1227 (h : ToolsTrace.Cursor charPutCode origin s 0x1227) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x122a ∧
      gpr t = gpr s ∧ cond t 7 = !decide ((gpr s 1).toNat ≤ (gpr s 8).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x122a
    (cmp_r64_r64_effect_step 0x100001227 0x4c 0xc1 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100001227 0x4c 0xc1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : JobChannel.CoreTransfer.status t = cmpSpec (gpr s 1) (gpr s 8) := sameFlags e.flags
  rw [JobChannel.CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

private theorem pc122a (h : ToolsTrace.Cursor charPutCode origin s 0x122a) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x122e ∧
      gpr t = setReg (gpr s) 2 (if cond s 7 then gpr s 9 else gpr s 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x122e
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x10000122a 7 0x49 (by decide) 0xd1 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x10000122a 7 0x49 (by decide) 0xd1 (by decide) c))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)⟩

private theorem pc122e (h : ToolsTrace.Cursor charPutCode origin s 0x122e) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x1233 ∧
      gpr t = setReg (gpr s) 1 (1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1233
    (mov_r32_imm32_effect_step 0x10000122e 0xb9 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x10000122e 0xb9 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,Component.rip]; simp; exact ne) rfl)⟩

private theorem pc1233 (h : ToolsTrace.Cursor charPutCode origin s 0x1233) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x1236 ∧
      gpr t = gpr s ∧ cond t 5 = !(gpr s 2 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1236
    (test_r64_r64_effect_step 0x100001233 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001233 0x48 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (JobChannel.CoreTransfer.status t).ZF = ((gpr s 2 &&& gpr s 2) == 0) := e.flags.2.2.2.1
  rw [JobChannel.CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

private theorem pc1236 (h : ToolsTrace.Cursor charPutCode origin s 0x1236) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t (if cond s 5 then 0x1242 else 0x1238) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x1242 else 0x1238)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001236) (jcc_rel8_effect_step 0x100001236 5 0xa) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001236) (jcc_rel8_effect_exact 0x100001236 5 0xa) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x1242 else pcAt 0x1238) = _
                          cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem lineLimit (h : Binary.Site charPutCode s 0x1210) (buf : Buffer sp s off)
    (ptr : gpr s 7 = descriptor sp) (small : off ≤ 36) :
    ∃ t, ToolsTrace.Cursor charPutCode s t 0x1242 ∧
      gpr t 0 = word off ∧ gpr t 1 = 1 ∧ Keep s t [0,1,2,8,9,10] := by
  have live := buf.image
  obtain ⟨a,pa,ea⟩ := pc1210 h.tracked (live.read (by rw [ptr]; exact buf.stack.areas.2.1))
  have pa7 : gpr a 7 = descriptor sp := by rw [ea]; exact ptr
  have la : Loaded a.external := pa.mem.symm ▸ live
  obtain ⟨b,pb,eb⟩ := pc1214 pa (la.read (by rw [pa7]; exact buf.stack.areas.2.2.1))
  have zero : gpr a 0 = word off := by rw [ea,ptr]; exact buf.count
  have cap : gpr b 1 = 64 := by rw [eb,pa.mem,pa7]; exact buf.capacity
  obtain ⟨c,pc,ec⟩ := pc1218 pb
  obtain ⟨d,pd,ed⟩ := pc121c pc
  obtain ⟨e,pe,ee⟩ := pc121f pd
  obtain ⟨f,pf,ef⟩ := pc1222 pe
  obtain ⟨g,pg,eg⟩ := pc1225 pf
  obtain ⟨i,pi,ei,big⟩ := pc1227 pg
  have g8 : gpr g 1 = 64 := by rw [eg,ef,ee,ed,ec]; exact cap
  have b0 : gpr b 0 = word off := by rw [eb]; exact zero
  have g9 : gpr g 8 = word (off+1) := by
    rw [eg,ef,ee,ed,ec,b0]; exact JobChannel.Controller.successor _
  have g10 : (gpr g 9).toNat = 63 - off := by
    rw [eg,ef,ee,ed,ec]
    change (~~~(gpr b 0) + gpr b 1).toNat = _
    rw [cap,b0,BitVec.toNat_add,BitVec.toNat_not,natWord (by omega),
      show (64 : Word).toNat = 64 by rfl]
    omega
  obtain ⟨l,pl,el⟩ := pc122a pi

  have fits : cond i 7 = true := by
    rw [big,g8,g9,natWord (by omega),show (64 : Word).toNat = 64 by rfl,
      decide_eq_false (by omega)] <;> rfl
  have room : (gpr l 2).toNat = 63 - off := by
    rw [el,ei,fits]
    exact g10
  obtain ⟨v,pv,ev⟩ := pc122e pl
  obtain ⟨m,pm,em,ne⟩ := pc1233 pv
  obtain ⟨t,pt,et⟩ := pc1236 pm
  have v2 : gpr v 2 = gpr l 2 := by rw [ev]; rfl
  have nz : gpr l 2 ≠ 0 := by
    intro eq
    rw [eq] at room
    change 0 = _ at room
    omega
  have yes : cond m 5 = true := by rw [ne,v2]; simpa using nz
  rw [yes] at pt
  refine ⟨t,pt,?_,?_,?_⟩
  · rw [et,em,ev,el,ei,eg,ef,ee,ed,ec]; exact b0
  · rw [et,em,ev]; rfl
  · intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [et,em,ev,el,ei,eg,ef,ee,ed,ec,eb,ea]
    simp only [setReg,ite_eq_right ne.1,ite_eq_right ne.2.1,ite_eq_right ne.2.2.1,
      ite_eq_right ne.2.2.2.1,ite_eq_right ne.2.2.2.2.1]

private theorem pc1248 (h : ToolsTrace.Cursor charPutCode origin s 0x1248) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x124b ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x124b
    (mov_r64_r64_effect_step 0x100001248 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001248 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 5) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)⟩

private theorem pc124b (h : ToolsTrace.Cursor charPutCode origin s 0x124b)
    (read : DataReadable s (gpr s 7 + 0) 8) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x124e ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + memLoad s.external (gpr s 7 + 0) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x124e
    (add_r64_m64_effect_step_data 0x10000124b 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    (add_r64_m64_effect_exact_data 0x10000124b 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc124e (h : ToolsTrace.Cursor charPutCode origin s 0x124e) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x1250 ∧
      gpr t = setReg (gpr s) 2 (((dword s 2) ^^^ (dword s 2)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1250
    (xor_r32_r32_effect_step 0x10000124e 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x10000124e 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)⟩

theorem lineAddress (h : Binary.Site charPutCode s 0x1248) (buf : Buffer sp s off)
    (ptr : gpr s 7 = descriptor sp) (len : gpr s 0 = word off) :
    ∃ t, ToolsTrace.Cursor charPutCode s t 0x1250 ∧ gpr t 0 = storage sp + word off ∧
      gpr t 2 = 0 ∧ Keep s t [0,2,5] := by
  have live := buf.image
  obtain ⟨a,pa,ea⟩ := pc1248 h.tracked
  have la : Loaded a.external := pa.mem.symm ▸ live
  have a7 : gpr a 7 = (descriptor sp) := by rw [ea]; exact ptr
  have a0 : gpr a 0 = word off := by rw [ea]; exact len
  obtain ⟨b,pb,eb⟩ := pc124b pa (la.read (by rw [a7,show descriptor sp + 0 = descriptor sp from BitVec.add_zero _]; exact buf.stack.areas.1))
  obtain ⟨t,pt,et⟩ := pc124e pb
  refine ⟨t,pt,?_,?_,?_⟩
  · rw [et,eb,pa.mem,a0,a7,show descriptor sp + 0 = descriptor sp from BitVec.add_zero _]
    change word off + memLoad s.external (descriptor sp) 64 = _
    rw [buf.pointer,BitVec.add_comm]
  · rw [et,BitVec.xor_self]; rfl
  · intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [et,eb,ea]
    simp only [setReg,ite_eq_right ne.1,ite_eq_right ne.2.1,ite_eq_right ne.2.2]

theorem incrementLine (room : Stack sp) (h : Binary.Site charPutCode s 0x125d) (mem : Loaded s.external)
    (ptr : gpr s 7 = descriptor sp) :
    ∃ t, ToolsTrace.PutBlock s t 0x1261 (descriptor sp + 8)
      (memLoad s.external (descriptor sp + 8) 64 + gpr s 1) := by
  let am := AddrMode.base 7 (.d8 8)
  have area : Area (gpr s 7 + 8) 8 := by rw [ptr]; exact room.areas.2.1
  have pre : DataRmwPre (pcAt 0x125d) (fun s => am.addr s (pcAt 0x125d + 4)) 8 s :=
    ⟨h.rip,mem.write area,mem.area _ _ area⟩
  have code := h.part (0x48 :: 0x01 :: am.modrm 1 :: am.tail) rfl (by unfold am; decide +kernel)
  obtain ⟨t,step,ready,e⟩ :=
    add_m64_r64_effect_step_data 0x10000125d 0x48 (by decide) 1 am
      (by decide) (by decide) (by decide) s h.ready code pre
  have m := add_m64_r64_effect_exact_data 0x10000125d 0x48 (by decide) 1 am
    (by decide) (by decide) (by decide) s h.ready code pre t step
  have ip : t.RIP = pcAt 0x1261 := e.rip
  have path := ToolsTrace.record h
    (add_m64_r64_effect_step_data 0x10000125d 0x48 (by decide) 1 am
      (by decide) (by decide) (by decide))
    (add_m64_r64_effect_exact_data 0x10000125d 0x48 (by decide) 1 am
      (by decide) (by decide) (by decide)) pre rfl (by unfold am; decide +kernel)
    step (by unfold ToolsTrace.EncodingAt am; kernel_rfl)
    (ToolsTrace.writeAccess (mem.write area))
    (by rw [ip]; unfold ToolsTrace.Enough; kernel_rfl)
  dsimp only [am] at m e
  have regs : gpr t = gpr s := funext fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.mem _ _,.flags,.rip]; simp) rfl
  simp only [applyWrites,addMREffect,List.foldl_cons,List.foldl_nil,Write.apply] at m
  have addrEq : (AddrMode.base 7 (.d8 8)).addr s (0x10000125d +
      BitVec.ofNat 64 (3 + (AddrMode.base 7 (.d8 8)).tail.length)) = gpr s 7 + 8 := rfl
  rw [addrEq] at m
  change t.external = memStore s.external (gpr s 7 + 8)
    (memLoad s.external (gpr s 7 + 8) 64 + gpr s 1) at m
  rw [ptr] at m
  exact ⟨t,⟨step,ready,ip,regs,m,mem.write room.areas.2.1⟩,path⟩

end Harness.Proofs.ProcessWorkRun.Diagnostic
