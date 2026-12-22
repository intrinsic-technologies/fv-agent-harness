import Harness.Proofs.ProcessTransportCursorLib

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

private theorem x83 (h : CertCursor memsetCode origin s 0x83) :
    ∃ t, CertCursor memsetCode origin t 0x86 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := certExec h 0x86
    (mov_r64_r64_effect_step 0x100000083 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000083 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

private theorem x86 (h : CertCursor memsetCode origin s 0x86) :
    ∃ t, CertCursor memsetCode origin t 0x89 ∧
      gpr t = setReg (gpr s) 0 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := certExec h 0x89
    (mov_r64_r64_effect_step 0x100000086 0x48 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000086 0x48 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem x89 (h : CertCursor memsetCode origin s 0x89) :
    ∃ t, CertCursor memsetCode origin t 0x8c ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 2 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x8c
    (test_r64_r64_effect_step 0x100000089 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100000089 0x48 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 2 &&& gpr s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x8c [DataModel σ] (h : CertCursor memsetCode origin s 0x8c) :
    ∃ t, CertCursor memsetCode origin t (if cond s 4 then 0x9c else 0x8e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x9c else 0x8e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000008c) (jcc_rel8_effect_step 0x10000008c 4 0xe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000008c) (jcc_rel8_effect_exact 0x10000008c 4 0xe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x9c else pcAt 0x8e) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x8e (h : CertCursor memsetCode origin s 0x8e) :
    ∃ t, CertCursor memsetCode origin t 0x90 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x90
    (xor_r32_r32_effect_step 0x10000008e 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x10000008e 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem x90 [DataModel σ] (h : Binary.Site memsetCode s 0x90)
    (w : DataWritable s (gpr s 0 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, PutBlock s t 0x94 (gpr s 0 + (gpr s 1 <<< 0) + 0) (octet s 6) ∧ CertStep s t := by
  obtain ⟨t,v⟩ := putBlock (n := 8) h 0x94 w (octet s 6)
    (mov_m8_r8_rex_effect_step_data 0x100000090 0x40 (by decide) 6 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100000090 0x40 (by decide) 6 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

  have edge := certRecord h
    (mov_m8_r8_rex_effect_step_data 0x100000090 0x40 (by decide) 6 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100000090 0x40 (by decide) 6 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl v.next (by rw [v.rip]; decide)
  exact ⟨t,v,edge⟩

private theorem x94 (h : CertCursor memsetCode origin s 0x94) :
    ∃ t, CertCursor memsetCode origin t 0x97 ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x97
    (inc_r64_effect_step 0x100000094 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000094 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem x97 (h : CertCursor memsetCode origin s 0x97) :
    ∃ t, CertCursor memsetCode origin t 0x9a ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 2 == gpr s 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x9a
    (cmp_r64_r64_effect_step 0x100000097 0x48 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000097 0x48 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x9a [DataModel σ] (h : CertCursor memsetCode origin s 0x9a) :
    ∃ t, CertCursor memsetCode origin t (if cond s 5 then 0x90 else 0x9c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x90 else 0x9c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000009a) (jcc_rel8_effect_step 0x10000009a 5 0xf4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000009a) (jcc_rel8_effect_exact 0x10000009a 5 0xf4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x90 else pcAt 0x9c) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

variable [DataModel σ] [StackModel σ] {k : Nat} {xs : Bytes}

omit [StackModel σ] in
private theorem memsetStep (l : WriteLayout memsetCode s xs) (input : ∀ b ∈ xs, b.toBitVec = octet s 6)
    (small : xs.length < 2^64) (h : CertWriteAt memsetCode s t xs 0x90 k) (lt : k < xs.length) :
    ∃ u, CertWriteAt memsetCode s u xs (if k+1 = xs.length then 0x9c else 0x90) (k+1) := by
  have byte : octet t 6 = (xs[k]?.getD 0).toBitVec := by
    rw [octet,h.src,List.getElem?_eq_getElem lt,Option.getD_some]
    exact (input _ (List.getElem_mem lt)).symm
  obtain ⟨b,hb,gb⟩ := h.put l lt byte x90
  obtain ⟨d,pd,gd⟩ := x94 (CertCursor.start hb.toSite)
  obtain ⟨e,pe,ge,fe⟩ := x97 pd
  obtain ⟨u,pu,gu⟩ := x9a pe
  have count : gpr d 2 = BitVec.ofNat 64 xs.length := by rw [gd,gb]; exact h.len
  have idx : gpr d 1 = BitVec.ofNat 64 k + 1 := by
    rw [gd,gb]; exact congrArg (· + (1 : Word)) h.idx
  rw [fe,count,idx,certCopyBranch lt small] at pu
  refine ⟨u,hb.scratch pu ?_,?_,?_,?_,?_⟩
  · intro r _ n _ _ _; rw [gu,ge,gd,setReg,ite_eq_right n]
  · rw [gu,ge,gd,gb]; exact h.dest
  · rw [gu,ge,gd,gb]; exact h.src
  · rw [gu,ge,idx,BitVec.ofNat_add]; rfl
  · rw [gu,ge,count]

theorem certMemsetRet (h : Binary.Site memsetCode s 0x82) (l : WriteLayout memsetCode s xs)
    (input : ∀ b ∈ xs, b.toBitVec = octet s 6) (len : gpr s 2 = BitVec.ofNat 64 xs.length) (small : xs.length < 2^64)
    (safe : SafeReturn (stackTop s)) :
    ∃ u, Returned memsetCode s u (writePrefix s xs xs.length) (gpr s 7) ∧ CertWalk s u := by
  obtain ⟨a,ha,keep⟩ := certLibEnter h l.toLibLayout 0x83 0x86 (fun p => x83 p) rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := x86 (CertCursor.start ha.toSite)
  obtain ⟨d,pd,gd,fd⟩ := x89 pb
  obtain ⟨e,pe,ge⟩ := x8c pd
  have count : gpr b 2 = BitVec.ofNat 64 xs.length := by rw [gb]; exact (keep 2 (by decide) (by decide)).trans len
  have dst : gpr e 0 = gpr s 7 := by rw [ge,gd,gb]; exact keep 7 (by decide) (by decide)
  rw [fd,count] at pe
  have done : ∃ u, CertLibAt memsetCode s u 0x9c (writePrefix s xs xs.length) ∧ gpr u 0 = gpr s 7 := by
    by_cases empty : xs.length = 0
    · rw [empty] at pe ⊢
      exact ⟨e,ha.scratch pe (by intro r n _ _ _ _; rw [ge,gd,gb,setReg,ite_eq_right n]),dst⟩
    have pos := Nat.pos_of_ne_zero empty
    rw [countNonzero pos small] at pe
    obtain ⟨f,pf,gf⟩ := x8e pe
    have hg : CertWriteAt memsetCode s f xs 0x90 0 := by
      refine ⟨ha.scratch pf ?_,?_,?_,?_,?_⟩
      · intro r n m _ _ _; rw [gf,ge,gd,gb]; simp only [setReg,ite_eq_right n,ite_eq_right m]
      · rw [gf]; exact dst
      · rw [gf,ge,gd,gb]; exact keep 6 (by decide) (by decide)
      · rw [gf,BitVec.xor_self]; rfl
      · rw [gf,ge,gd]; exact count
    exact certWriteLoop (fun state more => memsetStep l input small state more) hg pos
  obtain ⟨z,hz,val⟩ := done
  obtain ⟨u,hu⟩ := certLibLeave safe hz l.finish 0x9d rfl rfl rfl rfl rfl
  rw [val] at hu
  exact ⟨u,hu⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
