import Harness.Proofs.ProcessResultsDecimalDigits

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Decimal
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open Controller (word natWord)
open ServiceElf.Buffer.Decimal (num amount byte quotient digit ten amount_inc)

variable {s t origin : CPU}

private theorem x1460 (h : ToolsTrace.Cursor minusCode origin s 0x1460) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1463 ∧ gpr t = setReg (gpr s) 0 (gpr s 6) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1463
    (mov_r64_r64_effect_step 0x100001460 0x48 0xf0 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001460 0x48 0xf0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)

private theorem x1463 (h : ToolsTrace.Cursor minusCode origin s 0x1463) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1466 ∧ gpr t 2 = (mulResult (gpr s 0) (gpr s 11)).2 ∧
      Keep s t [0,2] := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1466
    (mul_r64_effect_step 0x100001463 0x49 0xe3 (by decide) (by decide) (by decide))
    (mul_r64_effect_exact 0x100001463 0x49 0xe3 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have p : gpr t 0 = (mulResult (gpr s 0) (gpr s 11)).1 ∧
      gpr t 2 = (mulResult (gpr s 0) (gpr s 11)).2 := e.writes
  refine ⟨t,go,p.2,?_⟩
  intro j hj
  exact e.agrees.agree (.reg j) (by
    change _ ∉ [Component.reg 0,.reg 2,.flags,.rip]; simpa using hj) rfl

private theorem x1466 (h : ToolsTrace.Cursor minusCode origin s 0x1466) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x146a ∧ gpr t = setReg (gpr s) 2 (gpr s 2 >>> 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x146a
    (shr_r64_imm8_effect_step 0x100001466 0x48 0xea 3 (by decide) (by decide) (by decide))
    (shr_r64_imm8_effect_exact 0x100001466 0x48 0xea 3 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)

private theorem x146a (h : ToolsTrace.Cursor minusCode origin s 0x146a) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x146d ∧ gpr t = setReg (gpr s) 0 ((leaSpec 32 (gpr s 2 + (gpr s 2 <<< 0) + 0)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x146d
    (lea_r32_effect_step 0x10000146a 0 (.sib 2 (some 2) 0 .none) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x10000146a 0 (.sib 2 (some 2) 0 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)

private theorem x146d (h : ToolsTrace.Cursor minusCode origin s 0x146d) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1470 ∧ gpr t = setReg (gpr s) 0 ((leaSpec 32 (gpr s 0 + (gpr s 0 <<< 2) + 0)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1470
    (lea_r32_effect_step 0x10000146d 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x10000146d 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)

private theorem x1470 (h : ToolsTrace.Cursor minusCode origin s 0x1470) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1472 ∧ gpr t = setReg (gpr s) 3 ((dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1472
    (mov_r32_r32_effect_step 0x100001470 0xf3 (by decide))
    (mov_r32_r32_effect_exact 0x100001470 0xf3 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 3) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)

private theorem x1472 (h : ToolsTrace.Cursor minusCode origin s 0x1472) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1474 ∧ gpr t = setReg (gpr s) 3 ((dword s 3 - dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1474
    (sub_r32_r32_effect_step 0x100001472 0xc3 (by decide))
    (sub_r32_r32_effect_exact 0x100001472 0xc3 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 3) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl)

private theorem x1474 (h : ToolsTrace.Cursor minusCode origin s 0x1474) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1477 ∧ gpr t = setReg (gpr s) 3 (mergeGPR 8 (octet s 3 ||| 48) (gpr s 3)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1477
    (or_r8_imm8_effect_step 0x100001474 0xcb 48 (by decide) (by decide) (by decide))
    (or_r8_imm8_effect_exact 0x100001474 0xcb 48 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 3) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl)

private theorem x1477 (h : Binary.Site minusCode s 0x1477)
    (w : DataWritable s (gpr s 9 + (-1#64)) 1) :
    ∃ t, ToolsTrace.PutBlock s t 0x147b (gpr s 9 + (-1#64)) (octet s 3) := by
  refine ToolsTrace.putBlock (n := 8) h 0x147b w (octet s 3)
    (mov_m8_r8_rex_effect_step_data 0x100001477 0x41 (by decide) 3 (.base 9 (.d8 0xff)) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100001477 0x41 (by decide) 3 (.base 9 (.d8 0xff)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

private theorem x147b (h : ToolsTrace.Cursor minusCode origin s 0x147b) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x147e ∧ gpr t = setReg (gpr s) 9 (gpr s 9 - 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x147e
    (dec_r64_effect_step 0x10000147b 0x49 0xc9 (by decide) (by decide) (by decide))
    (dec_r64_effect_exact 0x10000147b 0x49 0xc9 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl)

private theorem x147e (h : ToolsTrace.Cursor minusCode origin s 0x147e) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1481 ∧ gpr t = setReg (gpr s) 10 (gpr s 10 + gpr s 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1481
    (add_r64_r64_effect_step 0x10000147e 0x49 0xca (by decide) (by decide))
    (add_r64_r64_effect_exact 0x10000147e 0x49 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 10) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl)

private theorem x1481 (h : ToolsTrace.Cursor minusCode origin s 0x1481) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1485 ∧ gpr t = gpr s ∧
      cond t 7 = !decide ((gpr s 6).toNat ≤ 9) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1485
    (cmp_r64_imm8_effect_step 0x100001481 0x48 0xfe 9 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100001481 0x48 0xfe 9 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (gpr s 6) 9 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
  rfl

private theorem x1485 (h : ToolsTrace.Cursor minusCode origin s 0x1485) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x1488 ∧ gpr t = setReg (gpr s) 6 (gpr s 2) ∧
      CoreTransfer.status t = CoreTransfer.status s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1488
    (mov_r64_r64_effect_step 0x100001485 0x48 0xd6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001485 0x48 0xd6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
  · exact e.agrees.agree .flags (by change _ ∉ [Component.reg 6,.rip]; decide) rfl

private theorem x1488 (h : ToolsTrace.Cursor minusCode origin s 0x1488) :
    ∃ t, ToolsTrace.Cursor minusCode origin t (if cond s 7 then 0x1460 else 0x148a) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 7 then 0x1460 else 0x148a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001488)
      (jcc_rel8_effect_step 0x100001488 7 0xd6) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001488)
      (jcc_rel8_effect_exact 0x100001488 7 0xd6) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x1460 else pcAt 0x148a) = _
                          cases cond s 7 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem encode {n : Nat} (h : Binary.Site minusCode s 0x146a)
    (value : gpr s 6 = num n) (q : gpr s 2 = num (n/10)) :
    ∃ t, ToolsTrace.Cursor minusCode s t 0x1477 ∧ octet t 3 = (byte n).toBitVec ∧
      Keep s t [0,3] := by
  obtain ⟨a,pa,ga⟩ := x146a h.tracked
  obtain ⟨b,pb,gb⟩ := x146d pa
  obtain ⟨c,pc,gc⟩ := x1470 pb
  obtain ⟨e,pe,ge⟩ := x1472 pc
  obtain ⟨t,pt,gt⟩ := x1474 pe
  have ax : gpr c 0 = ten (num (n/10)) := by rw [gc,gb,ga,q]; rfl
  have orig : dword c 3 = (num n).setWidth 32 := by
    rw [dword,gc]
    change ((dword b 6).setWidth 64).setWidth 32 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq,dword,gb,ga]
    exact congrArg (BitVec.setWidth 32) value
  refine ⟨t,pt,?_,?_⟩
  · rw [octet,gt]
    change (mergeGPR 8 _ _).setWidth 8 = _
    rw [narrow,octet,ge]
    change (((dword c 3 - dword c 0).setWidth 64).setWidth 8 ||| 48) = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),orig,dword,ax,digit n]
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    rw [gt,ge,gc,gb,ga]; simp only [setReg,hj.1,hj.2,ite_false]

theorem minusIteration : Iteration minusLoop := by
  intro s n i h mem small value factor inc count lo hi
  change Binary.Site minusCode s 0x1460 at h
  change gpr s 11 = _ at factor
  change gpr s 1 = _ at inc
  change gpr s 10 = _ at count
  change _ < (gpr s 9).toNat at lo
  change (gpr s 9).toNat ≤ _ at hi
  obtain ⟨a,pa,ga⟩ := x1460 h.tracked
  obtain ⟨b,pb,q,kb⟩ := x1463 pa
  obtain ⟨v,pv,gv⟩ := x1466 pb
  have divided : gpr v 2 = num (n/10) := by
    rw [gv]
    change gpr b 2 >>> 3 = _
    rw [q,ga]
    change (mulResult (gpr s 6) (gpr s 11)).2 >>> 3 = _
    have val : (gpr s 6).toNat = n := by
      rw [value,num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    rw [factor,quotient,val]
  have number : gpr v 6 = num n := by
    rw [gv]
    change gpr b 6 = _
    rw [kb 6 (by decide),ga]
    exact value
  obtain ⟨u,pu,vu,ku⟩ := encode pv.toSite number divided
  have same : Keep s u [0,2,3] := by
    intro j hj
    have free : ∀ j, j ∉ ([0,2,3] : List Reg) →
        j ∉ ([0,3] : List Reg) ∧ j ∉ ([0,2] : List Reg) := by decide
    obtain ⟨hu,hb⟩ := free j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    rw [ku j hu,gv,setReg,ite_eq_right hj.2.1,
      kb j hb,ga,setReg,ite_eq_right hj.1]
  have path := pv.join pu
  have addr : gpr u 9 + (-1#64) = gpr s 9 - 1 := by
    rw [same 9 (by decide),BitVec.sub_eq_add_neg]; rfl
  have sub : (gpr s 9 - 1).toNat + 1 = (gpr s 9).toNat := by
    rw [BitVec.toNat_sub_of_le (by change 1 ≤ (gpr s 9).toNat; omega)]
    change (gpr s 9).toNat - 1 + 1 = _
    omega
  obtain ⟨w,store⟩ := x1477 pu.toSite
    (by rw [addr]; exact (mem.write (.inr (by omega))).of_external_eq path.mem)
  have wm := store.mem
  rw [path.mem,addr,vu] at wm
  have live : Loaded w.external := by
    rw [wm]
    exact (change _ _ _ (by omega)).live mem
  have site : Binary.Site minusCode w 0x147b :=
    ⟨store.ready,store.rip,wide,live.code minusFound⟩
  obtain ⟨z,pz,gz⟩ := x147b site.tracked
  obtain ⟨e,pe,ge⟩ := x147e pz
  obtain ⟨l,pl,gl,test⟩ := x1481 pe
  obtain ⟨m,pm,gm,fm⟩ := x1485 pl
  obtain ⟨t,pt,gt⟩ := x1488 pm
  have flags : cond m 7 = cond l 7 := by unfold CoreTransfer.cond; rw [fm]
  have original : gpr e 6 = num n := by
    rw [ge,gz,store.regs]
    exact (same 6 (by decide)).trans value
  rw [flags,test,original,num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at pt
  have ptr : gpr t 9 = gpr s 9 - 1 := by
    rw [gt,gm,gl,ge,gz,store.regs]
    exact congrArg (fun x : Word => x - 1) (same 9 (by decide))
  refine ⟨t,(store.path path).join pt.route,?_,?_,ptr,?_,?_,?_⟩
  · change Binary.Site minusCode t (if n < 10 then 0x148a else 0x1460)
    by_cases lt : n < 10
    · rw [ite_eq_left lt]
      rw [decide_eq_true (by omega)] at pt
      exact pt.toSite
    · rw [ite_eq_right lt]
      rw [decide_eq_false (by omega)] at pt
      exact pt.toSite
  · intro j hj
    have free : ∀ j, j ∉ minusLoop.scratch →
        j ≠ 6 ∧ j ≠ 9 ∧ j ≠ 10 ∧ j ∉ ([0,2,3] : List Reg) := by decide
    obtain ⟨h6,hp,hc,hu⟩ := free j hj
    rw [gt,gm,gl,ge,gz,store.regs,setReg,ite_eq_right h6,
      setReg,ite_eq_right hc,setReg,ite_eq_right hp,same j hu]
  · rw [gt,gm,gl,ge,gz,store.regs]
    exact (ku 2 (by decide)).trans divided
  · rw [gt,gm,gl,ge,gz,store.regs]
    change gpr u 10 + gpr u 1 = _
    rw [same 10 (by decide),same 1 (by decide)]
    change gpr s 10 + gpr s 1 = _
    rw [count,inc,amount_inc]
  · change t.external = memStore s.external (gpr t 9) (byte n).toBitVec
    rw [pt.mem,wm,ptr]

end JobChannel.HTTPS.Agent.ProcessResults.Decimal
