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

private theorem x20 (h : PrivateCursor memcpyCode origin s 0x20) :
    ∃ t, PrivateCursor memcpyCode origin t 0x23 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := privateExec h 0x23
    (mov_r64_r64_effect_step 0x100000020 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000020 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

private theorem x23 (h : PrivateCursor memcpyCode origin s 0x23) :
    ∃ t, PrivateCursor memcpyCode origin t 0x26 ∧
      gpr t = setReg (gpr s) 0 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := privateExec h 0x26
    (mov_r64_r64_effect_step 0x100000023 0x48 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000023 0x48 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem x26 (h : PrivateCursor memcpyCode origin s 0x26) :
    ∃ t, PrivateCursor memcpyCode origin t 0x29 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 2 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec h 0x29
    (test_r64_r64_effect_step 0x100000026 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100000026 0x48 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 2 &&& gpr s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x29 [DataModel σ] (h : PrivateCursor memcpyCode origin s 0x29) :
    ∃ t, PrivateCursor memcpyCode origin t (if cond s 4 then 0x3d else 0x2b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec h (if cond s 4 then 0x3d else 0x2b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000029) (jcc_rel8_effect_step 0x100000029 4 0x12) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000029) (jcc_rel8_effect_exact 0x100000029 4 0x12) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3d else pcAt 0x2b) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x2b (h : PrivateCursor memcpyCode origin s 0x2b) :
    ∃ t, PrivateCursor memcpyCode origin t 0x2d ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec h 0x2d
    (xor_r32_r32_effect_step 0x10000002b 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x10000002b 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem x2d [DataModel σ] (h : PrivateCursor memcpyCode origin s 0x2d) (rd : DataReadable s (gpr s 6 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, PrivateCursor memcpyCode origin t 0x31 ∧
      gpr t = setReg (gpr s) 7 (mergeGPR 8 (memLoad s.external (gpr s 6 + (gpr s 1 <<< 0) + 0) 8) (gpr s 7)) := by
  obtain ⟨t,go,e⟩ := privateExec h 0x31
    (mov_r8_m8_rex_effect_step_data 0x10000002d 0x40 (by decide) 7 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x10000002d 0x40 (by decide) 7 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem x31 [DataModel σ] (h : Binary.Site memcpyCode s 0x31)
    (w : DataWritable s (gpr s 0 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, PutBlock s t 0x35 (gpr s 0 + (gpr s 1 <<< 0) + 0) (octet s 7) ∧ CertStep s t := by
  obtain ⟨t,v⟩ := putBlock (n := 8) h 0x35 w (octet s 7)
    (mov_m8_r8_rex_effect_step_data 0x100000031 0x40 (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100000031 0x40 (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

  have edge := certRecord h
    (mov_m8_r8_rex_effect_step_data 0x100000031 0x40 (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100000031 0x40 (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl v.next (by rw [v.rip]; decide)
  exact ⟨t,v,edge⟩

private theorem x35 (h : PrivateCursor memcpyCode origin s 0x35) :
    ∃ t, PrivateCursor memcpyCode origin t 0x38 ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := privateExec h 0x38
    (inc_r64_effect_step 0x100000035 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000035 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem x38 (h : PrivateCursor memcpyCode origin s 0x38) :
    ∃ t, PrivateCursor memcpyCode origin t 0x3b ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 2 == gpr s 1) := by
  obtain ⟨t,go,e⟩ := privateExec h 0x3b
    (cmp_r64_r64_effect_step 0x100000038 0x48 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000038 0x48 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x3b [DataModel σ] (h : PrivateCursor memcpyCode origin s 0x3b) :
    ∃ t, PrivateCursor memcpyCode origin t (if cond s 5 then 0x2d else 0x3d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec h (if cond s 5 then 0x2d else 0x3d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000003b) (jcc_rel8_effect_step 0x10000003b 5 0xf0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000003b) (jcc_rel8_effect_exact 0x10000003b 5 0xf0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x2d else pcAt 0x3d) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

variable [DataModel σ] [StackModel σ] {k : Nat} {xs : Bytes}

omit [StackModel σ] in
private theorem memcpyStep [Separate σ]
    (dest : ∀ {a b : X86.State σ} {q : Nat}, ProtectedWriteAt memcpyCode s a xs 0x31 q →
      q < xs.length → Binary.Change a b (bump (gpr s 7) q).toNat
        ((bump (gpr s 7) q).toNat + 1) → ProtectedWrite a b)
    (l : WriteLayout memcpyCode s xs) (input : CopyInput s xs)
    (small : xs.length < 2^64) (h : ProtectedWriteAt memcpyCode s t xs 0x2d k) (lt : k < xs.length) :
    ∃ u, ProtectedWriteAt memcpyCode s u xs (if k+1 = xs.length then 0x3d else 0x2d) (k+1) := by
  obtain ⟨rd,val⟩ := input k lt t h.mem
  have ptr : gpr t 6 + (gpr t 1 <<< 0) + 0 = bump (gpr s 6) k := by
    rw [h.src,h.idx,BitVec.shiftLeft_zero]; exact BitVec.add_zero _
  obtain ⟨a,pa,ga⟩ := x2d (PrivateCursor.start h.toSite) (by rw [ptr]; exact rd)
  have ha : ProtectedWriteAt memcpyCode s a xs 0x31 k := by
    refine ⟨h.toProtectedLibAt.scratch pa ?_,?_,?_,?_,?_⟩
    · intro r _ _ _ n _; rw [ga,setReg,ite_eq_right n]
    · rw [ga]; exact h.dest
    · rw [ga]; exact h.src
    · rw [ga]; exact h.idx
    · rw [ga]; exact h.len
  have byte : octet a 7 = (xs[k]?.getD 0).toBitVec := by rw [octet,ga,ptr,val]; exact narrow _ _
  obtain ⟨b,hb,gb⟩ := ha.putGuarded l lt (fun ch => dest ha lt ch) byte x31
  obtain ⟨d,pd,gd⟩ := x35 (PrivateCursor.start hb.toSite)
  obtain ⟨e,pe,ge,fe⟩ := x38 pd
  obtain ⟨u,pu,gu⟩ := x3b pe
  have count : gpr d 2 = BitVec.ofNat 64 xs.length := by rw [gd,gb,ga]; exact h.len
  have idx : gpr d 1 = BitVec.ofNat 64 k + 1 := by
    rw [gd,gb,ga]; exact congrArg (· + (1 : Word)) h.idx
  rw [fe,count,idx,certCopyBranch lt small] at pu
  refine ⟨u,hb.scratch pu ?_,?_,?_,?_,?_⟩
  · intro r _ n _ _ _; rw [gu,ge,gd,setReg,ite_eq_right n]
  · rw [gu,ge,gd,gb,ga]; exact h.dest
  · rw [gu,ge,gd,gb,ga]; exact h.src
  · rw [gu,ge,idx,BitVec.ofNat_add]; rfl
  · rw [gu,ge,count]

theorem protectedMemcpyRetGuarded [Separate σ] (above : Launch.Machine.srcEnd ≤ (pushAddr s).toNat)
    (away : PrivatePC (stackTop s))
    (dest : ∀ {t u : X86.State σ} {k : Nat}, ProtectedWriteAt memcpyCode s t xs 0x31 k →
      k < xs.length → Binary.Change t u (bump (gpr s 7) k).toNat
        ((bump (gpr s 7) k).toNat + 1) → ProtectedWrite t u)
    (h : Binary.Site memcpyCode s 0x1f) (l : WriteLayout memcpyCode s xs)
    (input : CopyInput s xs) (len : gpr s 2 = BitVec.ofNat 64 xs.length) (small : xs.length < 2^64)
    (safe : SafeReturn (stackTop s)) :
    ∃ u, Returned memcpyCode s u (writePrefix s xs xs.length) (gpr s 7) ∧ ProtectedWalk s u := by
  obtain ⟨a,ha,keep⟩ := protectedLibEnterAbove above h l.toLibLayout 0x20 0x23 (fun p => x20 p) rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := x23 (PrivateCursor.start ha.toSite)
  obtain ⟨d,pd,gd,fd⟩ := x26 pb
  obtain ⟨e,pe,ge⟩ := x29 pd
  have count : gpr b 2 = BitVec.ofNat 64 xs.length := by rw [gb]; exact (keep 2 (by decide) (by decide)).trans len
  have dst : gpr e 0 = gpr s 7 := by rw [ge,gd,gb]; exact keep 7 (by decide) (by decide)
  rw [fd,count] at pe
  have done : ∃ u, ProtectedLibAt memcpyCode s u 0x3d (writePrefix s xs xs.length) ∧ gpr u 0 = gpr s 7 := by
    by_cases empty : xs.length = 0
    · rw [empty] at pe ⊢
      exact ⟨e,ha.scratch pe (by intro r n _ _ _ _; rw [ge,gd,gb,setReg,ite_eq_right n]),dst⟩
    have pos := Nat.pos_of_ne_zero empty
    rw [countNonzero pos small] at pe
    obtain ⟨f,pf,gf⟩ := x2b pe
    have hg : ProtectedWriteAt memcpyCode s f xs 0x2d 0 := by
      refine ⟨ha.scratch pf ?_,?_,?_,?_,?_⟩
      · intro r n m _ _ _; rw [gf,ge,gd,gb]; simp only [setReg,ite_eq_right n,ite_eq_right m]
      · rw [gf]; exact dst
      · rw [gf,ge,gd,gb]; exact keep 6 (by decide) (by decide)
      · rw [gf,BitVec.xor_self]; rfl
      · rw [gf,ge,gd]; exact count
    exact protectedWriteLoop (fun state more => memcpyStep dest l input small state more) hg pos
  obtain ⟨z,hz,val⟩ := done
  obtain ⟨u,hu⟩ := protectedLibLeave away safe hz l.finish 0x3e rfl rfl rfl rfl rfl
  rw [val] at hu
  exact ⟨u,hu⟩

theorem protectedMemcpyRetWith [Separate σ] (above : Launch.Machine.srcEnd ≤ (pushAddr s).toNat)
    (away : PrivatePC (stackTop s)) (dest : ∀ j, j < xs.length → CopyArea (bump (gpr s 7) j))
    (h : Binary.Site memcpyCode s 0x1f) (l : WriteLayout memcpyCode s xs)
    (input : CopyInput s xs) (len : gpr s 2 = BitVec.ofNat 64 xs.length) (small : xs.length < 2^64)
    (safe : SafeReturn (stackTop s)) :
    ∃ u, Returned memcpyCode s u (writePrefix s xs xs.length) (gpr s 7) ∧ ProtectedWalk s u := by
  refine protectedMemcpyRetGuarded above away ?_ h l input len small safe
  intro t u k _ lt ch
  exact (dest k lt).keep ch

theorem protectedMemcpyRetLow [Separate σ] (low : Launch.Machine.srcEnd + 8 ≤ (stackPtr s).toNat)
    (away : PrivatePC (stackTop s))
    (dest : ∀ j, j < xs.length → Writable (bump (gpr s 7) j) 1 ∨
      (0x10002f280 ≤ (bump (gpr s 7) j).toNat ∧ (bump (gpr s 7) j).toNat + 1 ≤ 0x100060130) ∨
      Launch.Machine.srcEnd ≤ (bump (gpr s 7) j).toNat)
    (h : Binary.Site memcpyCode s 0x1f) (l : WriteLayout memcpyCode s xs)
    (input : CopyInput s xs) (len : gpr s 2 = BitVec.ofNat 64 xs.length) (small : xs.length < 2^64)
    (safe : SafeReturn (stackTop s)) :
    ∃ u, Returned memcpyCode s u (writePrefix s xs xs.length) (gpr s 7) ∧ ProtectedWalk s u := by
  refine protectedMemcpyRetWith ?_ away ?_ h l input len small safe
  · rw [pushAddr,BitVec.toNat_sub_of_le (by change 8 ≤ (stackPtr s).toNat; omega)]
    change Launch.Machine.srcEnd ≤ (stackPtr s).toNat - 8
    omega
  intro j lt
  rcases dest j lt with w | lo | hi
  · exact CopyArea.writable w
  · exact .inl lo
  · exact .inr (.inr hi)

theorem protectedMemcpyRet [Separate σ] (room : Space s 8) (away : PrivatePC (stackTop s))
    (dest : ∀ j, j < xs.length → Writable (bump (gpr s 7) j) 1)
    (h : Binary.Site memcpyCode s 0x1f) (l : WriteLayout memcpyCode s xs)
    (input : CopyInput s xs) (len : gpr s 2 = BitVec.ofNat 64 xs.length) (small : xs.length < 2^64)
    (safe : SafeReturn (stackTop s)) :
    ∃ u, Returned memcpyCode s u (writePrefix s xs xs.length) (gpr s 7) ∧ ProtectedWalk s u :=
  protectedMemcpyRetLow room.1 away (fun j lt => .inl (dest j lt)) h l input len small safe

end JobChannel.HTTPS.Agent.ServiceElf.Transport
