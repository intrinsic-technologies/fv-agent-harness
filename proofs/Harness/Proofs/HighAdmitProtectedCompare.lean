import Harness.Proofs.HighAdmitProtectedLib

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open ToolsArgs (Returned LibLayout LibMemory libSpill CStringAt WriteLayout CopyInput
  writePrefix CompareResult octetEq countNonzero readFirst)
open JobChannel.Controller.UTF8
open JobChannel.Controller (word32 natWord32 octet_wide)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

open ServiceElf.Ulib
open History.Machine (Space Writable PrivateCursor PrivatePC privateExec)

private theorem x9f (h : PrivateCursor memcmpCode origin s 0x9f) :
    ∃ t, PrivateCursor memcmpCode origin t 0xa2 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := privateExec h 0xa2
    (mov_r64_r64_effect_step 0x10000009f 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000009f 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

private theorem xa2 (h : PrivateCursor memcmpCode origin s 0xa2) :
    ∃ t, PrivateCursor memcmpCode origin t 0xa5 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 2 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec h 0xa5
    (test_r64_r64_effect_step 0x1000000a2 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000000a2 0x48 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 2 &&& gpr s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem xa5 [DataModel σ] (h : PrivateCursor memcmpCode origin s 0xa5) :
    ∃ t, PrivateCursor memcmpCode origin t (if cond s 4 then 0xbf else 0xa7) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec h (if cond s 4 then 0xbf else 0xa7)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000a5) (jcc_rel8_effect_step 0x1000000a5 4 0x18) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000a5) (jcc_rel8_effect_exact 0x1000000a5 4 0x18) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xbf else pcAt 0xa7) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xa7 (h : PrivateCursor memcmpCode origin s 0xa7) :
    ∃ t, PrivateCursor memcmpCode origin t 0xa9 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec h 0xa9
    (xor_r32_r32_effect_step 0x1000000a7 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x1000000a7 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xa9 [DataModel σ] (h : PrivateCursor memcmpCode origin s 0xa9) (rd : DataReadable s (gpr s 7 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, PrivateCursor memcmpCode origin t 0xad ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 7 + (gpr s 1 <<< 0) + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec h 0xad
    (movzx_r32_m8_effect_step_data 0x1000000a9 0 (.sib 7 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x1000000a9 0 (.sib 7 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem xad [DataModel σ] (h : PrivateCursor memcmpCode origin s 0xad) (rd : DataReadable s (gpr s 6 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, PrivateCursor memcmpCode origin t 0xb2 ∧
      gpr t = setReg (gpr s) 8 ((memLoad s.external (gpr s 6 + (gpr s 1 <<< 0) + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec h 0xb2
    (movzx_r32_m8_rex_effect_step_data 0x1000000ad 0x44 (by decide) 0 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x1000000ad 0x44 (by decide) 0 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

private theorem xb2 (h : PrivateCursor memcmpCode origin s 0xb2) :
    ∃ t, PrivateCursor memcmpCode origin t 0xb5 ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 0 == octet s 8) := by
  obtain ⟨t,go,e⟩ := privateExec h 0xb5
    (cmp_r8_r8_rex_effect_step 0x1000000b2 0x44 0xc0 (by decide) (by decide))
    (cmp_r8_r8_rex_effect_exact 0x1000000b2 0x44 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 0) (octet s 8) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xb5 [DataModel σ] (h : PrivateCursor memcmpCode origin s 0xb5) :
    ∃ t, PrivateCursor memcmpCode origin t (if cond s 5 then 0xc3 else 0xb7) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec h (if cond s 5 then 0xc3 else 0xb7)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000b5) (jcc_rel8_effect_step 0x1000000b5 5 0xc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000b5) (jcc_rel8_effect_exact 0x1000000b5 5 0xc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xc3 else pcAt 0xb7) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xb7 (h : PrivateCursor memcmpCode origin s 0xb7) :
    ∃ t, PrivateCursor memcmpCode origin t 0xba ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := privateExec h 0xba
    (inc_r64_effect_step 0x1000000b7 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000000b7 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xba (h : PrivateCursor memcmpCode origin s 0xba) :
    ∃ t, PrivateCursor memcmpCode origin t 0xbd ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 2 == gpr s 1) := by
  obtain ⟨t,go,e⟩ := privateExec h 0xbd
    (cmp_r64_r64_effect_step 0x1000000ba 0x48 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000000ba 0x48 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xbd [DataModel σ] (h : PrivateCursor memcmpCode origin s 0xbd) :
    ∃ t, PrivateCursor memcmpCode origin t (if cond s 5 then 0xa9 else 0xbf) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec h (if cond s 5 then 0xa9 else 0xbf)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000bd) (jcc_rel8_effect_step 0x1000000bd 5 0xea) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000bd) (jcc_rel8_effect_exact 0x1000000bd 5 0xea) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xa9 else pcAt 0xbf) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xbf (h : PrivateCursor memcmpCode origin s 0xbf) :
    ∃ t, PrivateCursor memcmpCode origin t 0xc1 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec h 0xc1
    (xor_r32_r32_effect_step 0x1000000bf 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000000bf 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem xc3 (h : PrivateCursor memcmpCode origin s 0xc3) :
    ∃ t, PrivateCursor memcmpCode origin t 0xc6 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 - dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec h 0xc6
    (sub_r32_r32_rex_effect_step 0x1000000c3 0x44 0xc0 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x1000000c3 0x44 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem xc1 [DataModel σ] [StackModel σ] (h : PrivateCursor memcmpCode origin s 0xc1) :
    ∃ t, PrivateCursor memcmpCode origin t 0xc6 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec h 0xc6
    (jmp_rel8_effect_step_data 0x1000000c1 0x3 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000000c1 0x3 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

variable [DataModel σ] [StackModel σ] {k : Nat} {xs ys : Bytes}

def ProtectedCompareResult (c : Region) (s : X86.State σ) (xs ys : Bytes) : Prop :=
  ∃ u r, Returned c s u (libSpill s) ((r : BitVec 32).setWidth 64) ∧
    ProtectedWalk s u ∧ (r = 0 ↔ xs = ys)

theorem protectedMemcmpEnd (away : PrivatePC (stackTop s)) (safe : SafeReturn (stackTop s)) (l : LibLayout memcmpCode s) (h : ProtectedLibAt memcmpCode s t 0xbf (libSpill s)) :
    ProtectedCompareResult memcmpCode s [] [] := by
  obtain ⟨a,pa,ga⟩ := xbf (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := xc1 pa
  have ha := h.scratch pb (by intro r n _ _ _ _; rw [gb,ga,setReg,ite_eq_right n])
  obtain ⟨u,hu,cert⟩ := protectedLibLeave away safe ha l.toLibMemory 0xc7 rfl rfl rfl rfl rfl
  rw [gb,ga,BitVec.xor_self] at hu
  exact ⟨u,0,hu,cert,by simp⟩

private theorem protectedMemcmpLoop (away : PrivatePC (stackTop s)) (safe : SafeReturn (stackTop s)) (l : LibLayout memcmpCode s)
    (h : ProtectedLibAt memcmpCode s t (if xs = [] then 0xbf else 0xa9) (libSpill s))
    (left : ByteSource t (bump (gpr t 7) k) xs) (right : ByteSource t (bump (gpr t 6) k) ys)
    (idx : xs ≠ [] → gpr t 1 = BitVec.ofNat 64 k)
    (len : gpr t 2 = BitVec.ofNat 64 (k+xs.length))
    (small : k + xs.length < 2^64) (eq : xs.length = ys.length) :
    ProtectedCompareResult memcmpCode s xs ys := by
  induction xs generalizing k t ys with
  | nil =>
    have empty : ys = [] := by simpa using eq.symm
    subst ys; exact protectedMemcmpEnd away safe l h
  | cons x xs ih =>
    cases ys with
    | nil => simp at eq
    | cons y ys =>
      rw [List.length_cons,List.length_cons,Nat.succ.injEq] at eq
      rw [List.length_cons] at small len
      rw [ite_eq_right (by simp)] at h
      specialize idx (by simp)
      have ptr : gpr t 7 + (gpr t 1 <<< 0) + 0 = bump (gpr t 7) k + 0 := by
        rw [BitVec.shiftLeft_zero,idx]; rfl
      obtain ⟨a,pa,ga⟩ := xa9 (PrivateCursor.start h.toSite) (by rw [ptr]; exact (readFirst left).1)
      have ptr' : gpr a 6 + (gpr a 1 <<< 0) + 0 = bump (gpr t 6) k + 0 := by
        rw [BitVec.shiftLeft_zero,ga]
        change gpr t 6 + gpr t 1 + 0 = _
        rw [idx]; rfl
      have src := readFirst (sameBytes right pa.mem)
      obtain ⟨b,pb,gb⟩ := xad pa (by rw [ptr']; exact src.1)
      obtain ⟨d,pd,gd,fd⟩ := xb2 pb
      obtain ⟨e,pe,ge⟩ := xb5 pd
      have xval : gpr b 0 = x.toBitVec.setWidth 64 := by rw [gb,ga,ptr,(readFirst left).2]; rfl
      have yval : gpr b 8 = y.toBitVec.setWidth 64 := by rw [gb,ptr',src.2]; rfl
      rw [fd,octet,octet,xval,yval,octet_wide,octet_wide,octetEq] at pe
      by_cases same : x = y
      · subst y
        rw [decide_eq_true rfl] at pe
        obtain ⟨f,pf,gf⟩ := xb7 pe
        obtain ⟨g,pg,gg,fg⟩ := xba pf
        obtain ⟨u,pu,gu⟩ := xbd pg
        have count : gpr f 2 = BitVec.ofNat 64 (k+1+xs.length) := by
          rw [gf,ge,gd,gb,ga,show k+1+xs.length = k+(xs.length+1) by omega]; exact len
        have next : gpr f 1 = BitVec.ofNat 64 (k+1) := by
          rw [gf,ge,gd,gb,ga,BitVec.ofNat_add]; exact congrArg (· + (1 : Word)) idx
        have step : (if cond g 5 then 0xa9 else 0xbf : Nat) =
            if xs = [] then 0xbf else 0xa9 := by
          rw [fg,count,next,countCompare (by omega) (by omega)]
          cases xs with
          | nil => simp
          | cons => simp
        rw [step] at pu
        have hu := h.scratch pu (by
          intro r n0 n1 _ _ n8
          rw [gu,gg,gf,ge,gd,gb,ga]; simp only [setReg,ite_eq_right n0,ite_eq_right n1,ite_eq_right n8])
        have lhs : ByteSource u (bump (gpr u 7) (k+1)) xs := by
          rw [gu,gg,gf,ge,gd,gb,ga,bump_add]
          exact sameBytes (left.cut (d := [x]) (raw := xs)) pu.mem
        have rhs : ByteSource u (bump (gpr u 6) (k+1)) ys := by
          rw [gu,gg,gf,ge,gd,gb,ga,bump_add]
          exact sameBytes (right.cut (d := [x]) (raw := ys)) pu.mem
        have go := ih hu lhs rhs (by intro _; rw [gu,gg,next]) (by rw [gu,gg,count]) (by omega) eq
        simpa only [ProtectedCompareResult,List.cons.injEq,true_and] using go
      rw [decide_eq_false same] at pe
      obtain ⟨f,pf,gf⟩ := xc3 pe
      have hf := h.scratch pf (by
        intro r n0 _ _ _ n8
        rw [gf,ge,gd,gb,ga]; simp only [setReg,ite_eq_right n0,ite_eq_right n8])
      obtain ⟨u,hu,cert⟩ := protectedLibLeave away safe hf l.toLibMemory 0xc7 rfl rfl rfl rfl rfl
      have a0 : dword e 0 = word32 x.toNat := by rw [dword,ge,gd,xval,byte32]
      have a8 : dword e 8 = word32 y.toNat := by rw [dword,ge,gd,yval,byte32]
      rw [gf,a0,a8] at hu
      exact ⟨u,word32 x.toNat - word32 y.toNat,hu,cert,by rw [subByte]; simp [same]⟩

theorem protectedMemcmpRet [Separate σ] (room : Space s 8) (away : PrivatePC (stackTop s))
    (safe : SafeReturn (stackTop s)) (h : Binary.Site memcmpCode s 0x9e) (l : LibLayout memcmpCode s)
    (src : ∀ t : X86.State σ, t.external = libSpill s →
      ByteSource t (gpr s 7) xs ∧ ByteSource t (gpr s 6) ys)
    (len : gpr s 2 = BitVec.ofNat 64 xs.length) (small : xs.length < 2^64) (eq : xs.length = ys.length) :
    ProtectedCompareResult memcmpCode s xs ys := by
  obtain ⟨a,ha,keep⟩ := protectedLibEnter room h l 0x9f 0xa2 (fun p => x9f p) rfl rfl rfl
  obtain ⟨b,pb,gb,fb⟩ := xa2 (PrivateCursor.start ha.toSite)
  obtain ⟨d,pd,gd⟩ := xa5 pb
  rw [fb,keep 2 (by decide) (by decide),len] at pd
  by_cases empty : xs = []
  · subst xs
    have nil : ys = [] := by simpa using eq.symm
    subst ys
    exact protectedMemcmpEnd away safe l (ha.scratch pd (by intro r _ _ _ _ _; rw [gd,gb]))
  rw [countNonzero (List.length_pos_iff.mpr empty) small] at pd
  obtain ⟨e,pe,ge⟩ := xa7 pd
  have he := ha.scratch pe (by intro r _ n _ _ _; rw [ge,gd,gb,setReg,ite_eq_right n])
  obtain ⟨left,right⟩ := src e he.mem
  refine protectedMemcmpLoop (k := 0) (t := e) away safe l ?_ ?_ ?_ ?_ ?_ ?_ eq
  · rw [ite_eq_right empty]; exact he
  · rw [bump_zero,ge,gd,gb]; rw [← keep 7 (by decide) (by decide)] at left; exact left
  · rw [bump_zero,ge,gd,gb]; rw [← keep 6 (by decide) (by decide)] at right; exact right
  · intro _; rw [ge,BitVec.xor_self]; rfl
  · rw [ge,gd,gb,Nat.zero_add]; exact (keep 2 (by decide) (by decide)).trans len
  · omega

end JobChannel.HTTPS.Agent.ServiceElf.Transport
