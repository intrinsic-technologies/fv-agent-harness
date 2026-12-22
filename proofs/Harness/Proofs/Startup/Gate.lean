import Harness.Proofs.Startup.Policy
import Harness.Proofs.Replay.Encoding
import Harness.Proofs.Startup.Entry
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple

set_option autoImplicit false
namespace JobChannel.Gate
open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs Startup

def Arg.modrm : Arg → UInt8
  | .slot => 0xff
  | .nr => 0xfe
  | .fd => 0xfa
  | .size => 0xf9

def Arg.reg : Arg → BitVec 5
  | .slot => 7
  | .nr => 6
  | .fd => 2
  | .size => 1

def imm (n : Nat) := BitVec.ofNat 32 n
def cmp (a : Arg) (n : Nat) : Bytes := 0x48 :: 0x81 :: a.modrm :: immBytes 32 (imm n)
def below (skip : Nat) : Bytes := 0x0f :: jccOpcode32 2 :: immBytes 32 (imm skip)
def answer (b : Bool) : Bytes := 0xb8 :: immBytes 32 (imm b.toNat)

def Tree.compile : Tree → Bytes
  | .done b => answer b ++ [0xc3]
  | .lt a n l r => cmp a n ++ (below r.compile.length ++ (r.compile ++ l.compile))

def Tree.encodable : Tree → Bool
  | .done _ => true
  | .lt _ n l r => decide (n < 2^31 ∧ r.compile.length < 2^31) && l.encodable && r.encodable

theorem nonempty (t : Tree) : 0 < t.compile.length := by
  cases t <;> simp [Tree.compile,answer,cmp]

private theorem extend {n : Nat} (small : n < 2^31) :
    (imm n).signExtend 64 = BitVec.ofNat 64 n := by
  have less : n < 2^32 := by omega
  have positive : (imm n).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt,imm,BitVec.toNat_ofNat,Nat.mod_eq_of_lt less]
    omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false positive]
  exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) less

private theorem rex : RexWPrefix (0x48 : UInt8).toBitVec := by
  unfold RexWPrefix
  decide

variable {σ : Type} [PhysicalMemory σ]

def gpr (s : X86.State σ) (i : BitVec 5) := (Operand.reg i : Operand 64).read s
def args (s : X86.State σ) : Input :=
  ⟨(gpr s 7).toNat,(gpr s 6).toNat,(gpr s 2).toNat,(gpr s 1).toNat⟩

theorem arg (s : X86.State σ) (a : Arg) :
    (args s).get a = (gpr s a.reg).toNat := by cases a <;> rfl

variable [Bindings] [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

inductive Steps : X86.State σ → X86.State σ → Nat → Prop
  | nil (s) : Steps s s 0
  | cons {s u t : X86.State σ} {n : Nat} : stepTo s u → Steps u t n → Steps s t (n+1)

structure Returns (s t : X86.State σ) (b : Bool) : Prop where
  target : t.RIP = stackTop s
  value : gpr t 0 = BitVec.ofNat 64 b.toNat
  sp : stackPtr t = stackPtr s + 8
  others : ∀ i, i ≠ 0 → i ≠ 4 → gpr t i = gpr s i
  memory : t.external = s.external

variable [MemoryModel σ] [DataModel σ]

variable [StackModel σ]

private theorem leaf (b : Bool) (p : BitVec 64) (s : X86.State σ)
    (ready : ReadyToStep s) (pc : s.RIP = p)
    (code : CodeIn (codeRange p (Tree.done b).compile) s)
    (readable : DataReadable s (stackPtr s) 8) (target : (stackTop s).toNat < memoryLimit σ) :
    ∃ t, CheckedSteps s t 2 ∧ ReadyToStep t ∧ Returns s t b := by
  rw [Tree.compile,codeRange_append,CodeIn.append_iff] at code
  have first := code.1
  obtain ⟨u,hu,ru,eu⟩ := mov_r32_imm32_effect_step p 0xb8 (by decide) (imm b.toNat)
    s ready first pc
  have mu : u.external = s.external :=
    mov_r32_imm32_effect_exact p 0xb8 (by decide) (imm b.toNat) s ready first pc u hu
  have sp : stackPtr u = stackPtr s :=
    eu.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
  have top : stackTop u = stackTop s := by simp only [stackTop,sp,Operand.read,mu]
  have pre : DataRetPre (p+5) u := by
    refine ⟨⟨eu.rip,?_⟩,top.symm ▸ target⟩
    rw [sp]
    exact readable.of_external_eq mu
  have second : CodeIn (codeRange (p+5) [0xc3]) u := CodeIn.of_external_eq mu code.2
  obtain ⟨t,ht,rt,et⟩ := ret_effect_step_data (p+5) u ru second pre
  have mt : t.external = u.external := ret_effect_exact_data (p+5) u ru second pre t ht
  refine ⟨t,.cons (plain hu ready (.mov_r32_imm32 p 0xb8 (by decide) (imm b.toNat) first pc) mu)
    (.cons (plain ht ru (.ret (p+5) second pre) mt) (.nil t)),rt,et.rip.trans top,?_,?_,?_,mt.trans mu⟩
  · have keep : gpr t 0 = gpr u 0 := et.agrees.agree (.reg 0) (by simp) rfl
    rw [keep]
    have val : gpr u 0 = (imm b.toNat).setWidth 64 := eu.writes
    cases b <;> exact val
  · exact Eq.trans et.writes (congrArg (· + 8) sp)
  · intro i a c
    have ht' : gpr t i = gpr u i := et.agrees.agree (.reg i) (by simp; exact c) rfl
    have hu' : gpr u i = gpr s i :=
      eu.agrees.agree (.reg i) (by change _ ∉ [Component.reg 0,.rip]; simp; exact a) rfl
    exact ht'.trans hu'

omit [Bindings] in
private theorem regEq (a : Arg) :
    gprNumber 0 (rexB (0x48 : UInt8).toBitVec) (modrmRm a.modrm) = a.reg := by
  cases a <;> rfl

omit [StackModel σ] in
private theorem test (a : Arg) (n : Nat) (nsmall : n < 2^31)
    (skip : Nat) (fit : skip < 2^31) (p : BitVec 64) (s : X86.State σ)
    (ready : ReadyToStep s) (pc : s.RIP = p)
    (first : CodeIn (codeRange p (cmp a n)) s)
    (second : CodeIn (codeRange (p+7) (below skip)) s)
    (dest : (p+7+6+BitVec.ofNat 64 skip).toNat < memoryLimit σ) :
    ∃ u t, CheckedStep s u ∧ CheckedStep u t ∧ ReadyToStep t ∧
      t.RIP = (if (args s).get a < n then p+7+6+BitVec.ofNat 64 skip else p+7+6) ∧
      (∀ i, gpr t i = gpr s i) ∧ t.external = s.external := by
  have mode : modrmMod a.modrm = 3 := by cases a <;> rfl
  have index : modrmReg a.modrm = 7 := by cases a <;> rfl
  obtain ⟨u,hu,ru,eu⟩ := cmp_r64_imm32_effect_step p 0x48 a.modrm (imm n)
    rex mode index s ready first pc
  have mu : u.external = s.external :=
    cmp_r64_imm32_effect_exact p 0x48 a.modrm (imm n) rex mode index s ready first pc u hu
  have cond : condHolds 2 (StatusFlags.ofRFLAGS u.RFLAGS) = decide ((args s).get a < n) := by
    have flags : condHolds 2 (StatusFlags.ofRFLAGS u.RFLAGS) =
        decide ((gpr s (gprNumber 0 (rexB (0x48 : UInt8).toBitVec)
          (modrmRm a.modrm))).toNat < ((imm n).signExtend 64).toNat) :=
      eu.flags.1
    rw [flags,regEq,extend nsmall,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),arg]
  have bound : condHolds 2 (StatusFlags.ofRFLAGS u.RFLAGS) = true →
      (branchTarget (p+7) 6 ((imm skip).signExtend 64)).toNat < memoryLimit σ := by
    rw [extend fit]
    exact fun _ => dest
  have loaded := CodeIn.of_external_eq mu second
  obtain ⟨t,ht,rt,et⟩ := jcc_rel32_effect_step (p+7) 2 (imm skip)
    u ru loaded ⟨eu.rip,bound⟩
  have mt : t.external = u.external :=
    jcc_rel32_effect_exact (p+7) 2 (imm skip) u ru loaded ⟨eu.rip,bound⟩ t ht
  refine ⟨u,t,plain hu ready (.cmp_r64_imm32 p 0x48 a.modrm (imm n) rex mode index first pc) mu,
    plain ht ru (.jcc_rel32 (p+7) 2 (imm skip) loaded ⟨eu.rip,bound⟩) mt,rt,?_,?_,mt.trans mu⟩
  · rw [et.rip]
    simp only [jccEffect,branchEffect,cond,branchTarget,extend fit,decide_eq_true_eq]
    rfl
  · intro i
    have ht' : gpr t i = gpr u i := et.agrees.agree (.reg i) (by simp [jccEffect]) rfl
    have hu' : gpr u i = gpr s i := eu.agrees.agree (.reg i) (by simp) rfl
    exact ht'.trans hu'

def ReturnsWithin (s : X86.State σ) (limit : Nat) (b : Bool) :=
  ∃ k t, k ≤ limit ∧ CheckedSteps s t k ∧ ReadyToStep t ∧ Returns s t b

omit [StackModel σ] in
private theorem join {s u t : X86.State σ} {limit total : Nat} {b : Bool}
    (one : CheckedStep s u) (two : CheckedStep u t)
    (same : ∀ i, gpr t i = gpr s i) (mem : t.external = s.external)
    (bound : 2 + limit ≤ total) (h : ReturnsWithin t limit b) :
    ReturnsWithin s total b := by
  obtain ⟨k,z,le,path,ready,r⟩ := h
  have sp : stackPtr t = stackPtr s := same 4
  have top : stackTop t = stackTop s := by simp only [stackTop,sp,Operand.read,mem]
  refine ⟨k+1+1,z,by omega,.cons one (.cons two path),ready,
    r.target.trans top,r.value,r.sp.trans (congrArg (· + 8) sp),?_,r.memory.trans mem⟩
  exact fun i x y => (r.others i x y).trans (same _)

theorem run (t : Tree) (small : t.encodable = true) (p : BitVec 64)
    (s : X86.State σ) (ready : ReadyToStep s) (pc : s.RIP = p)
    (code : CodeIn (codeRange p t.compile) s)
    (readable : DataReadable s (stackPtr s) 8) (target : (stackTop s).toNat < memoryLimit σ) :
    ReturnsWithin s t.cost (t.eval (args s)) := by
  induction t generalizing p s with
  | done b =>
    obtain ⟨t,path,rt,r⟩ := leaf b p s ready pc code readable target
    exact ⟨2,t,Nat.le_refl _,path,rt,r⟩
  | lt a n l r il ir =>
    simp only [Tree.encodable,Bool.and_eq_true,decide_eq_true_eq] at small
    obtain ⟨⟨⟨ns,fit⟩,ls⟩,rs⟩ := small
    rw [Tree.compile,codeRange_append,CodeIn.append_iff] at code
    have more : CodeIn (codeRange (p+7) (below r.compile.length ++
        (r.compile ++ l.compile))) s := code.2
    rw [codeRange_append,CodeIn.append_iff] at more
    have children : CodeIn (codeRange (p+7+6) (r.compile ++ l.compile)) s := more.2
    rw [codeRange_append,CodeIn.append_iff] at children
    have dest : (p+7+6+BitVec.ofNat 64 r.compile.length).toNat < memoryLimit σ := by
      have h := (children.2 _ (mem_codeRange _ _ 0 (nonempty l))).1
      simpa using h
    obtain ⟨v,w,one,two,rw',next,same,mem⟩ :=
      test a n ns _ fit _ _ ready pc code.1 more.1 dest
    have sp : stackPtr w = stackPtr s := same 4
    have top : stackTop w = stackTop s := by simp only [stackTop,sp,Operand.read,mem]
    have read : DataReadable w (stackPtr w) 8 := by rw [sp]; exact readable.of_external_eq mem
    have belowLimit : (stackTop w).toNat < memoryLimit σ := top.symm ▸ target
    have input : args w = args s := by simp only [args,same]
    rw [Tree.eval,Tree.cost]
    by_cases h : (args s).get a < n
    · rw [ite_eq_left h] at next ⊢
      rw [← input]
      exact join one two same mem (Nat.add_le_add_left (Nat.le_max_left _ _) _)
        (il ls _ w rw' next (CodeIn.of_external_eq mem children.2) read belowLimit)
    · rw [ite_eq_right h] at next ⊢
      rw [← input]
      exact join one two same mem (Nat.add_le_add_left (Nat.le_max_right _ _) _)
        (ir rs _ w rw' next (CodeIn.of_external_eq mem children.1) read belowLimit)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

end JobChannel.Gate
