import Harness.Proofs.ProcessTransportCursorLib
import Harness.Proofs.ServiceElfUlib
import Harness.Proofs.ServiceElfOpsUlib
import X86Proofs.Refine.Lemma.Norm

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Move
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

def moveCode : Region := ⟨0x3f, [0x55,0x48,0x89,0xe5,0x48,0x89,0xf8,0x48,0x39,0xf7,0x73,0x19,0x48,0x85,0xd2,0x74,0x30,0x31,0xc9,0x40,0x8a,0x3c,0xe,0x40,0x88,0x3c,0x8,0x48,0xff,0xc1,0x48,0x39,0xca,0x75,0xf0,0xeb,0x1c,0x76,0x1a,0x48,0x85,0xd2,0x74,0x15,0x48,0x89,0xd1,0x40,0x8a,0x7c,0x16,0xff,0x40,0x88,0x7c,0x10,0xff,0x48,0xff,0xc9,0x48,0x89,0xca,0x75,0xee,0x5d,0xc3]⟩

omit [Bindings] in
theorem moveFound : moveCode.found image := sectionAt (by decide +kernel)

variable [zone : SiteScope]

private theorem x40 (h : CertCursor moveCode origin s 0x40) :
    ∃ t, CertCursor moveCode origin t 0x43 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := certExec h 0x43
    (mov_r64_r64_effect_step 0x100000040 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000040 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

private theorem x43 (h : CertCursor moveCode origin s 0x43) :
    ∃ t, CertCursor moveCode origin t 0x46 ∧
      gpr t = setReg (gpr s) 0 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := certExec h 0x46
    (mov_r64_r64_effect_step 0x100000043 0x48 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000043 0x48 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem x46 (h : CertCursor moveCode origin s 0x46) :
    ∃ t, CertCursor moveCode origin t 0x49 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((gpr s 7).toNat < (gpr s 6).toNat) := by
  obtain ⟨t,go,e⟩ := certExec h 0x49
    (cmp_r64_r64_effect_step 0x100000046 0x48 0xf7 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000046 0x48 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 7) (gpr s 6) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

private theorem x49 [DataModel σ] (h : CertCursor moveCode origin s 0x49) :
    ∃ t, CertCursor moveCode origin t (if cond s 3 then 0x64 else 0x4b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 3 then 0x64 else 0x4b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000049) (jcc_rel8_effect_step 0x100000049 3 0x19) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000049) (jcc_rel8_effect_exact 0x100000049 3 0x19) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x64 else pcAt 0x4b) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x4b (h : CertCursor moveCode origin s 0x4b) :
    ∃ t, CertCursor moveCode origin t 0x4e ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 2 == 0) := by
  obtain ⟨t,go,e⟩ := certExec h 0x4e
    (test_r64_r64_effect_step 0x10000004b 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x10000004b 0x48 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 2 &&& gpr s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x4e [DataModel σ] (h : CertCursor moveCode origin s 0x4e) :
    ∃ t, CertCursor moveCode origin t (if cond s 4 then 0x80 else 0x50) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 4 then 0x80 else 0x50)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000004e) (jcc_rel8_effect_step 0x10000004e 4 0x30) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000004e) (jcc_rel8_effect_exact 0x10000004e 4 0x30) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x80 else pcAt 0x50) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x50 (h : CertCursor moveCode origin s 0x50) :
    ∃ t, CertCursor moveCode origin t 0x52 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x52
    (xor_r32_r32_effect_step 0x100000050 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x100000050 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem x52 [DataModel σ] (h : CertCursor moveCode origin s 0x52) (rd : DataReadable s (gpr s 6 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, CertCursor moveCode origin t 0x56 ∧
      gpr t = setReg (gpr s) 7 (mergeGPR 8 (memLoad s.external (gpr s 6 + (gpr s 1 <<< 0) + 0) 8) (gpr s 7)) := by
  obtain ⟨t,go,e⟩ := certExec h 0x56
    (mov_r8_m8_rex_effect_step_data 0x100000052 0x40 (by decide) 7 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x100000052 0x40 (by decide) 7 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem x56 [DataModel σ] (h : Binary.Site moveCode s 0x56)
    (w : DataWritable s (gpr s 0 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, PutBlock s t 0x5a (gpr s 0 + (gpr s 1 <<< 0) + 0) (octet s 7) ∧ CertStep s t := by
  obtain ⟨t,b⟩ := putBlock (n := 8) h 0x5a w (octet s 7)
    (mov_m8_r8_rex_effect_step_data 0x100000056 0x40 (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100000056 0x40 (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)
  exact ⟨t,b,certRecord h (Ops.op56 h.wide).step (Ops.op56 h.wide).writes
    ⟨h.rip,w⟩ rfl rfl b.next (by rw [b.rip]; decide) (by decide) (Ops.pinned56 h.wide)⟩

private theorem x5a (h : CertCursor moveCode origin s 0x5a) :
    ∃ t, CertCursor moveCode origin t 0x5d ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x5d
    (inc_r64_effect_step 0x10000005a 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000005a 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem x5d (h : CertCursor moveCode origin s 0x5d) :
    ∃ t, CertCursor moveCode origin t 0x60 ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 2 == gpr s 1) := by
  obtain ⟨t,go,e⟩ := certExec h 0x60
    (cmp_r64_r64_effect_step 0x10000005d 0x48 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000005d 0x48 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x60 [DataModel σ] (h : CertCursor moveCode origin s 0x60) :
    ∃ t, CertCursor moveCode origin t (if cond s 5 then 0x52 else 0x62) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h (if cond s 5 then 0x52 else 0x62)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000060) (jcc_rel8_effect_step 0x100000060 5 0xf0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000060) (jcc_rel8_effect_exact 0x100000060 5 0xf0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x52 else pcAt 0x62) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x62 [DataModel σ] [StackModel σ] (h : CertCursor moveCode origin s 0x62) :
    ∃ t, CertCursor moveCode origin t 0x80 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec h 0x80
    (jmp_rel8_effect_step_data 0x100000062 0x1c (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000062 0x1c (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

variable {c : Region} {i j k : Nat}
variable [DataModel σ] [StackModel σ]
variable {xs : Bytes}

omit [StackModel σ] in
private theorem moveStep (l : WriteLayout moveCode s xs) (input : CopyInput s xs)
    (small : xs.length < 2^64) (h : CertWriteAt moveCode s t xs 0x52 k) (lt : k < xs.length) :
    ∃ u, CertWriteAt moveCode s u xs (if k+1 = xs.length then 0x62 else 0x52) (k+1) := by
  obtain ⟨rd,val⟩ := input k lt t h.mem
  have ptr : gpr t 6 + (gpr t 1 <<< 0) + 0 = bump (gpr s 6) k := by
    rw [h.src,h.idx,BitVec.shiftLeft_zero]; exact BitVec.add_zero _
  obtain ⟨a,pa,ga⟩ := x52 (CertCursor.start h.toSite) (by rw [ptr]; exact rd)
  have ha : CertWriteAt moveCode s a xs 0x56 k := by
    refine ⟨h.toCertLibAt.scratch pa ?_,?_,?_,?_,?_⟩
    · intro r _ _ _ n _; rw [ga,setReg,ite_eq_right n]
    · rw [ga]; exact h.dest
    · rw [ga]; exact h.src
    · rw [ga]; exact h.idx
    · rw [ga]; exact h.len
  have byte : octet a 7 = (xs[k]?.getD 0).toBitVec := by rw [octet,ga,ptr,val]; exact narrow _ _
  obtain ⟨b,hb,gb⟩ := ha.put l lt byte x56
  obtain ⟨d,pd,gd⟩ := x5a (CertCursor.start hb.toSite)
  obtain ⟨e,pe,ge,fe⟩ := x5d pd
  obtain ⟨u,pu,gu⟩ := x60 pe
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

theorem forward (h : Binary.Site moveCode s 0x3f) (l : WriteLayout moveCode s xs)
    (forward : (gpr s 7).toNat < (gpr s 6).toNat)
    (input : CopyInput s xs) (len : gpr s 2 = BitVec.ofNat 64 xs.length) (small : xs.length < 2^64)
    (safe : SafeReturn (stackTop s)) :
    ∃ u, CertWalk s u ∧ Returned moveCode s u (writePrefix s xs xs.length) (gpr s 7) := by
  obtain ⟨a,ha,keep⟩ := certLibEnter h l.toLibLayout 0x40 0x43 (fun p => x40 p) rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := x43 (CertCursor.start ha.toSite)
  obtain ⟨r,pr,gr,fr⟩ := x46 pb
  obtain ⟨v,pv,gv⟩ := x49 pr
  have order : (gpr b 7).toNat < (gpr b 6).toNat := by
    rw [gb]
    change (gpr a 7).toNat < (gpr a 6).toNat
    rw [keep 7 (by decide) (by decide),keep 6 (by decide) (by decide)]
    exact forward
  rw [fr,decide_eq_true order] at pv
  obtain ⟨d,pd,gd,fd⟩ := x4b pv
  obtain ⟨e,pe,ge⟩ := x4e pd
  have count : gpr v 2 = BitVec.ofNat 64 xs.length := by rw [gv,gr,gb]; exact (keep 2 (by decide) (by decide)).trans len
  have dst : gpr e 0 = gpr s 7 := by rw [ge,gd,gv,gr,gb]; exact keep 7 (by decide) (by decide)
  rw [fd,count] at pe
  have done : ∃ u, CertLibAt moveCode s u 0x80 (writePrefix s xs xs.length) ∧ gpr u 0 = gpr s 7 := by
    by_cases empty : xs.length = 0
    · rw [empty] at pe ⊢
      exact ⟨e,ha.scratch pe (by intro r n _ _ _ _; rw [ge,gd,gv,gr,gb,setReg,ite_eq_right n]),dst⟩
    have pos := Nat.pos_of_ne_zero empty
    rw [countNonzero pos small] at pe
    obtain ⟨f,pf,gf⟩ := x50 pe
    have hg : CertWriteAt moveCode s f xs 0x52 0 := by
      refine ⟨ha.scratch pf ?_,?_,?_,?_,?_⟩
      · intro r n m _ _ _; rw [gf,ge,gd,gv,gr,gb]; simp only [setReg,ite_eq_right n,ite_eq_right m]
      · rw [gf]; exact dst
      · rw [gf,ge,gd,gv,gr,gb]; exact keep 6 (by decide) (by decide)
      · rw [gf,BitVec.xor_self]; rfl
      · rw [gf,ge,gd]; exact count
    obtain ⟨y,hy,dy⟩ := certWriteLoop (fun state more => moveStep l input small state more) hg pos
    obtain ⟨z,pz,gz⟩ := x62 (CertCursor.start hy.toSite)
    exact ⟨z,hy.scratch pz (by intro r _ _ _ _ _; rw [gz]),by rw [gz,dy]⟩
  obtain ⟨z,hz,val⟩ := done
  obtain ⟨u,hu,path⟩ := certLibLeave safe hz l.finish 0x81 rfl rfl rfl rfl rfl
  rw [val] at hu
  exact ⟨u,path,hu⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Move
