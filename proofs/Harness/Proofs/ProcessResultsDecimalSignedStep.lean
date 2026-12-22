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

private theorem x1360 (h : ToolsTrace.Cursor signedCode origin s 0x1360) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x1363 ∧ gpr t = setReg (gpr s) 0 (gpr s 6) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1363
    (mov_r64_r64_effect_step 0x100001360 0x48 0xf0 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001360 0x48 0xf0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)

private theorem x1363 (h : ToolsTrace.Cursor signedCode origin s 0x1363) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x1366 ∧ gpr t 2 = (mulResult (gpr s 0) (gpr s 10)).2 ∧
      Keep s t [0,2] := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1366
    (mul_r64_effect_step 0x100001363 0x49 0xe2 (by decide) (by decide) (by decide))
    (mul_r64_effect_exact 0x100001363 0x49 0xe2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have p : gpr t 0 = (mulResult (gpr s 0) (gpr s 10)).1 ∧
      gpr t 2 = (mulResult (gpr s 0) (gpr s 10)).2 := e.writes
  refine ⟨t,go,p.2,?_⟩
  intro j hj
  exact e.agrees.agree (.reg j) (by
    change _ ∉ [Component.reg 0,.reg 2,.flags,.rip]; simpa using hj) rfl

private theorem x1366 (h : ToolsTrace.Cursor signedCode origin s 0x1366) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x136a ∧ gpr t = setReg (gpr s) 2 (gpr s 2 >>> 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x136a
    (shr_r64_imm8_effect_step 0x100001366 0x48 0xea 3 (by decide) (by decide) (by decide))
    (shr_r64_imm8_effect_exact 0x100001366 0x48 0xea 3 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)

private theorem x136a (h : ToolsTrace.Cursor signedCode origin s 0x136a) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x136d ∧ gpr t = setReg (gpr s) 0 ((leaSpec 32 (gpr s 2 + (gpr s 2 <<< 0) + 0)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x136d
    (lea_r32_effect_step 0x10000136a 0 (.sib 2 (some 2) 0 .none) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x10000136a 0 (.sib 2 (some 2) 0 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)

private theorem x136d (h : ToolsTrace.Cursor signedCode origin s 0x136d) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x1370 ∧ gpr t = setReg (gpr s) 0 ((leaSpec 32 (gpr s 0 + (gpr s 0 <<< 2) + 0)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1370
    (lea_r32_effect_step 0x10000136d 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    (lea_r32_effect_exact 0x10000136d 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)

private theorem x1370 (h : ToolsTrace.Cursor signedCode origin s 0x1370) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x1373 ∧ gpr t = setReg (gpr s) 11 ((dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1373
    (mov_r32_r32_rex_effect_step 0x100001370 0x41 0xf3 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100001370 0x41 0xf3 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 11) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl)

private theorem x1373 (h : ToolsTrace.Cursor signedCode origin s 0x1373) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x1376 ∧ gpr t = setReg (gpr s) 11 ((dword s 11 - dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1376
    (sub_r32_r32_rex_effect_step 0x100001373 0x41 0xc3 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x100001373 0x41 0xc3 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 11) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.flags,.rip]; simp; exact ne) rfl)

private theorem x1376 (h : ToolsTrace.Cursor signedCode origin s 0x1376) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x137a ∧ gpr t = setReg (gpr s) 11 (mergeGPR 8 (octet s 11 ||| 48) (gpr s 11)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x137a
    (or_r8_imm8_rex_effect_step 0x100001376 0x41 0xcb 48 (by decide) (by decide) (by decide))
    (or_r8_imm8_rex_effect_exact 0x100001376 0x41 0xcb 48 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 11) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 11,.flags,.rip]; simp; exact ne) rfl)

private theorem x137a (h : Binary.Site signedCode s 0x137a)
    (w : DataWritable s (gpr s 8 + (-1#64)) 1) :
    ∃ t, ToolsTrace.PutBlock s t 0x137e (gpr s 8 + (-1#64)) (octet s 11) := by
  refine ToolsTrace.putBlock (n := 8) h 0x137e w (octet s 11)
    (mov_m8_r8_rex_effect_step_data 0x10000137a 0x45 (by decide) 3 (.base 8 (.d8 0xff)) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x10000137a 0x45 (by decide) 3 (.base 8 (.d8 0xff)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

private theorem x137e (h : ToolsTrace.Cursor signedCode origin s 0x137e) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x1381 ∧ gpr t = setReg (gpr s) 8 (gpr s 8 - 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1381
    (dec_r64_effect_step 0x10000137e 0x49 0xc8 (by decide) (by decide) (by decide))
    (dec_r64_effect_exact 0x10000137e 0x49 0xc8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl)

private theorem x1381 (h : ToolsTrace.Cursor signedCode origin s 0x1381) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x1384 ∧ gpr t = setReg (gpr s) 9 (gpr s 9 + gpr s 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1384
    (add_r64_r64_effect_step 0x100001381 0x49 0xc9 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100001381 0x49 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl)

private theorem x1384 (h : ToolsTrace.Cursor signedCode origin s 0x1384) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x1388 ∧ gpr t = gpr s ∧
      cond t 7 = !decide ((gpr s 6).toNat ≤ 9) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1388
    (cmp_r64_imm8_effect_step 0x100001384 0x48 0xfe 9 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100001384 0x48 0xfe 9 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (gpr s 6) 9 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
  rfl

private theorem x1388 (h : ToolsTrace.Cursor signedCode origin s 0x1388) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x138b ∧ gpr t = setReg (gpr s) 6 (gpr s 2) ∧
      CoreTransfer.status t = CoreTransfer.status s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x138b
    (mov_r64_r64_effect_step 0x100001388 0x48 0xd6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001388 0x48 0xd6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
  · exact e.agrees.agree .flags (by change _ ∉ [Component.reg 6,.rip]; decide) rfl

private theorem x138b (h : ToolsTrace.Cursor signedCode origin s 0x138b) :
    ∃ t, ToolsTrace.Cursor signedCode origin t (if cond s 7 then 0x1360 else 0x138d) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 7 then 0x1360 else 0x138d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000138b)
      (jcc_rel8_effect_step 0x10000138b 7 0xd3) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000138b)
      (jcc_rel8_effect_exact 0x10000138b 7 0xd3) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 7 then pcAt 0x1360 else pcAt 0x138d) = _
                          cases cond s 7 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem encode {n : Nat} (h : Binary.Site signedCode s 0x136a)
    (value : gpr s 6 = num n) (q : gpr s 2 = num (n/10)) :
    ∃ t, ToolsTrace.Cursor signedCode s t 0x137a ∧ octet t 11 = (byte n).toBitVec ∧
      Keep s t [0,11] := by
  obtain ⟨a,pa,ga⟩ := x136a h.tracked
  obtain ⟨b,pb,gb⟩ := x136d pa
  obtain ⟨c,pc,gc⟩ := x1370 pb
  obtain ⟨e,pe,ge⟩ := x1373 pc
  obtain ⟨t,pt,gt⟩ := x1376 pe
  have ax : gpr c 0 = ten (num (n/10)) := by rw [gc,gb,ga,q]; rfl
  have orig : dword c 11 = (num n).setWidth 32 := by
    rw [dword,gc]
    change ((dword b 6).setWidth 64).setWidth 32 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq,dword,gb,ga]
    exact congrArg (BitVec.setWidth 32) value
  refine ⟨t,pt,?_,?_⟩
  · rw [octet,gt]
    change (mergeGPR 8 _ _).setWidth 8 = _
    rw [narrow,octet,ge]
    change (((dword c 11 - dword c 0).setWidth 64).setWidth 8 ||| 48) = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),orig,dword,ax,digit n]
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    rw [gt,ge,gc,gb,ga]; simp only [setReg,hj.1,hj.2,ite_false]

theorem signedIteration : Iteration signedLoop := by
  intro s n i h mem small value factor inc count lo hi
  change Binary.Site signedCode s 0x1360 at h
  change gpr s 10 = _ at factor
  change gpr s 1 = _ at inc
  change gpr s 9 = _ at count
  change _ < (gpr s 8).toNat at lo
  change (gpr s 8).toNat ≤ _ at hi
  obtain ⟨a,pa,ga⟩ := x1360 h.tracked
  obtain ⟨b,pb,q,kb⟩ := x1363 pa
  obtain ⟨v,pv,gv⟩ := x1366 pb
  have divided : gpr v 2 = num (n/10) := by
    rw [gv]
    change gpr b 2 >>> 3 = _
    rw [q,ga]
    change (mulResult (gpr s 6) (gpr s 10)).2 >>> 3 = _
    have val : (gpr s 6).toNat = n := by
      rw [value,num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    rw [factor,quotient,val]
  have number : gpr v 6 = num n := by
    rw [gv]
    change gpr b 6 = _
    rw [kb 6 (by decide),ga]
    exact value
  obtain ⟨u,pu,vu,ku⟩ := encode pv.toSite number divided
  have same : Keep s u [0,2,11] := by
    intro j hj
    have free : ∀ j, j ∉ ([0,2,11] : List Reg) →
        j ∉ ([0,11] : List Reg) ∧ j ∉ ([0,2] : List Reg) := by decide
    obtain ⟨hu,hb⟩ := free j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    rw [ku j hu,gv,setReg,ite_eq_right hj.2.1,
      kb j hb,ga,setReg,ite_eq_right hj.1]
  have path := pv.join pu
  have addr : gpr u 8 + (-1#64) = gpr s 8 - 1 := by
    rw [same 8 (by decide),BitVec.sub_eq_add_neg]; rfl
  have sub : (gpr s 8 - 1).toNat + 1 = (gpr s 8).toNat := by
    rw [BitVec.toNat_sub_of_le (by change 1 ≤ (gpr s 8).toNat; omega)]
    change (gpr s 8).toNat - 1 + 1 = _
    omega
  obtain ⟨w,store⟩ := x137a pu.toSite
    (by rw [addr]; exact (mem.write (.inr (by omega))).of_external_eq path.mem)
  have wm := store.mem
  rw [path.mem,addr,vu] at wm
  have live : Loaded w.external := by
    rw [wm]
    exact (change _ _ _ (by omega)).live mem
  have site : Binary.Site signedCode w 0x137e :=
    ⟨store.ready,store.rip,wide,live.code signedFound⟩
  obtain ⟨z,pz,gz⟩ := x137e site.tracked
  obtain ⟨e,pe,ge⟩ := x1381 pz
  obtain ⟨l,pl,gl,test⟩ := x1384 pe
  obtain ⟨m,pm,gm,fm⟩ := x1388 pl
  obtain ⟨t,pt,gt⟩ := x138b pm
  have flags : cond m 7 = cond l 7 := by unfold CoreTransfer.cond; rw [fm]
  have original : gpr e 6 = num n := by
    rw [ge,gz,store.regs]
    exact (same 6 (by decide)).trans value
  rw [flags,test,original,num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at pt
  have ptr : gpr t 8 = gpr s 8 - 1 := by
    rw [gt,gm,gl,ge,gz,store.regs]
    exact congrArg (fun x : Word => x - 1) (same 8 (by decide))
  refine ⟨t,(store.path path).join pt.route,?_,?_,ptr,?_,?_,?_⟩
  · change Binary.Site signedCode t (if n < 10 then 0x138d else 0x1360)
    by_cases lt : n < 10
    · rw [ite_eq_left lt]
      rw [decide_eq_true (by omega)] at pt
      exact pt.toSite
    · rw [ite_eq_right lt]
      rw [decide_eq_false (by omega)] at pt
      exact pt.toSite
  · intro j hj
    have free : ∀ j, j ∉ signedLoop.scratch →
        j ≠ 6 ∧ j ≠ 8 ∧ j ≠ 9 ∧ j ∉ ([0,2,11] : List Reg) := by decide
    obtain ⟨h6,hp,hc,hu⟩ := free j hj
    rw [gt,gm,gl,ge,gz,store.regs,setReg,ite_eq_right h6,
      setReg,ite_eq_right hc,setReg,ite_eq_right hp,same j hu]
  · rw [gt,gm,gl,ge,gz,store.regs]
    exact (ku 2 (by decide)).trans divided
  · rw [gt,gm,gl,ge,gz,store.regs]
    change gpr u 9 + gpr u 1 = _
    rw [same 9 (by decide),same 1 (by decide)]
    change gpr s 9 + gpr s 1 = _
    rw [count,inc,amount_inc]
  · change t.external = memStore s.external (gpr t 8) (byte n).toBitVec
    rw [pt.mem,wm,ptr]

end JobChannel.HTTPS.Agent.ProcessResults.Decimal
