import X86Proofs.Instructions.Not.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Test.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.Movzx.Generated.RR16.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import Harness.Proofs.ProcExit

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop

namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (load32LowStep store32ImmStep cmpMem64Step)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)

variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}

private theorem b201d60 : Slice 0x201d60 [0x55] := by constructor; decide; decide; kernel_rfl
private theorem b201d61 : Slice 0x201d61 [0x48, 0x89, 0xe5] := by constructor; decide; decide; kernel_rfl
private theorem b201d64 : Slice 0x201d64 [0xc1, 0xe6, 0x08] := by constructor; decide; decide; kernel_rfl
private theorem b201d67 : Slice 0x201d67 [0x0f, 0xb7, 0xf6] := by constructor; decide; decide; kernel_rfl
private theorem b201d6a : Slice 0x201d6a [0xe8, 0x01, 0xf2, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b201d6f : Slice 0x201d6f [0x31, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b201d71 : Slice 0x201d71 [0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b201d72 : Slice 0x201d72 [0xc3] := by constructor; decide; decide; kernel_rfl

private theorem b201d80 : Slice 0x201d80 [0x55] := by constructor; decide; decide; kernel_rfl
private theorem b201d81 : Slice 0x201d81 [0x48, 0x89, 0xe5] := by constructor; decide; decide; kernel_rfl
private theorem b201d84 : Slice 0x201d84 [0x41, 0x57] := by constructor; decide; decide; kernel_rfl
private theorem b201d86 : Slice 0x201d86 [0x41, 0x56] := by constructor; decide; decide; kernel_rfl
private theorem b201d88 : Slice 0x201d88 [0x41, 0x55] := by constructor; decide; decide; kernel_rfl
private theorem b201d8a : Slice 0x201d8a [0x41, 0x54] := by constructor; decide; decide; kernel_rfl
private theorem b201d8c : Slice 0x201d8c [0x53] := by constructor; decide; decide; kernel_rfl
private theorem b201d8d : Slice 0x201d8d [0x50] := by constructor; decide; decide; kernel_rfl
private theorem b201d8e : Slice 0x201d8e [0x48, 0x89, 0xd3] := by constructor; decide; decide; kernel_rfl
private theorem b201d91 : Slice 0x201d91 [0x49, 0x89, 0xf7] := by constructor; decide; decide; kernel_rfl
private theorem b201d94 : Slice 0x201d94 [0x49, 0x89, 0xfc] := by constructor; decide; decide; kernel_rfl
private theorem b201d97 : Slice 0x201d97 [0x48, 0x83, 0xfa, 0x09] := by constructor; decide; decide; kernel_rfl
private theorem b201d9b : Slice 0x201d9b [0x74, 0x10] := by constructor; decide; decide; kernel_rfl
private theorem b201d9d : Slice 0x201d9d [0x49, 0xc7, 0xc6, 0xea, 0xff, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b201da4 : Slice 0x201da4 [0x48, 0x85, 0xdb] := by constructor; decide; decide; kernel_rfl
private theorem b201da7 : Slice 0x201da7 [0x0f, 0x85, 0x8c, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201dad : Slice 0x201dad [0x49, 0xc7, 0xc6, 0xfd, 0xff, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b201db4 : Slice 0x201db4 [0x45, 0x85, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b201db7 : Slice 0x201db7 [0x0f, 0x8e, 0x7c, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201dbd : Slice 0x201dbd [0x45, 0x31, 0xed] := by constructor; decide; decide; kernel_rfl
private theorem b201dc0 : Slice 0x201dc0 [0x41, 0x8b, 0x95, 0xc0, 0xd4, 0x20, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201dc7 : Slice 0x201dc7 [0xb1, 0x01] := by constructor; decide; decide; kernel_rfl
private theorem b201dc9 : Slice 0x201dc9 [0x85, 0xd2] := by constructor; decide; decide; kernel_rfl
private theorem b201dcb : Slice 0x201dcb [0x74, 0x53] := by constructor; decide; decide; kernel_rfl
private theorem b201dcd : Slice 0x201dcd [0x45, 0x39, 0xbd, 0xc4, 0xd4, 0x20, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201dd4 : Slice 0x201dd4 [0x75, 0x4a] := by constructor; decide; decide; kernel_rfl
private theorem b201dd6 : Slice 0x201dd6 [0x41, 0x8b, 0x85, 0xc8, 0xd4, 0x20, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201ddd : Slice 0x201ddd [0x41, 0x3b, 0x84, 0x24, 0xb4, 0x02, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201de5 : Slice 0x201de5 [0x75, 0x28] := by constructor; decide; decide; kernel_rfl
private theorem b201de7 : Slice 0x201de7 [0x31, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b201de9 : Slice 0x201de9 [0xb9, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201dee : Slice 0x201dee [0x48, 0x85, 0xdb] := by constructor; decide; decide; kernel_rfl
private theorem b201df1 : Slice 0x201df1 [0x74, 0x2d] := by constructor; decide; decide; kernel_rfl
private theorem b201df3 : Slice 0x201df3 [0x83, 0xfa, 0x03] := by constructor; decide; decide; kernel_rfl
private theorem b201df6 : Slice 0x201df6 [0x74, 0x28] := by constructor; decide; decide; kernel_rfl
private theorem b201df8 : Slice 0x201df8 [0x49, 0x8d, 0xbd, 0x10, 0xd2, 0x20, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201dff : Slice 0x201dff [0xbe, 0x09, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201e04 : Slice 0x201e04 [0xe8, 0x67, 0xf1, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b201e09 : Slice 0x201e09 [0x31, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b201e0b : Slice 0x201e0b [0x31, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b201e0d : Slice 0x201e0d [0xeb, 0x11] := by constructor; decide; decide; kernel_rfl
private theorem b201e0f : Slice 0x201e0f [0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b201e16 : Slice 0x201e16 [0x31, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b201e18 : Slice 0x201e18 [0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201e20 : Slice 0x201e20 [0x84, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b201e22 : Slice 0x201e22 [0x74, 0x12] := by constructor; decide; decide; kernel_rfl
private theorem b201e24 : Slice 0x201e24 [0x49, 0x81, 0xc5, 0x90, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201e2b : Slice 0x201e2b [0x49, 0x81, 0xfd, 0x00, 0x39, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201e32 : Slice 0x201e32 [0x75, 0x8c] := by constructor; decide; decide; kernel_rfl
private theorem b201e34 : Slice 0x201e34 [0xeb, 0x03] := by constructor; decide; decide; kernel_rfl
private theorem b201e36 : Slice 0x201e36 [0x49, 0x89, 0xc6] := by constructor; decide; decide; kernel_rfl
private theorem b201e39 : Slice 0x201e39 [0x4c, 0x89, 0xf0] := by constructor; decide; decide; kernel_rfl
private theorem b201e3c : Slice 0x201e3c [0x48, 0x83, 0xc4, 0x08] := by constructor; decide; decide; kernel_rfl
private theorem b201e40 : Slice 0x201e40 [0x5b] := by constructor; decide; decide; kernel_rfl
private theorem b201e41 : Slice 0x201e41 [0x41, 0x5c] := by constructor; decide; decide; kernel_rfl
private theorem b201e43 : Slice 0x201e43 [0x41, 0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b201e45 : Slice 0x201e45 [0x41, 0x5e] := by constructor; decide; decide; kernel_rfl
private theorem b201e47 : Slice 0x201e47 [0x41, 0x5f] := by constructor; decide; decide; kernel_rfl
private theorem b201e49 : Slice 0x201e49 [0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b201e4a : Slice 0x201e4a [0xc3] := by constructor; decide; decide; kernel_rfl

private theorem b200d00 : Slice 0x200d00 [0x55] := by constructor; decide; decide; kernel_rfl
private theorem b200d01 : Slice 0x200d01 [0x48, 0x89, 0xe5] := by constructor; decide; decide; kernel_rfl
private theorem b200d04 : Slice 0x200d04 [0x53] := by constructor; decide; decide; kernel_rfl
private theorem b200d05 : Slice 0x200d05 [0x50] := by constructor; decide; decide; kernel_rfl
private theorem b200d06 : Slice 0x200d06 [0x8b, 0x05, 0xe4, 0xc4, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b200d0c : Slice 0x200d0c [0xb9, 0xff, 0xff, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b200d11 : Slice 0x200d11 [0x48, 0x39, 0xc8] := by constructor; decide; decide; kernel_rfl
private theorem b200d14 : Slice 0x200d14 [0x74, 0x75] := by constructor; decide; decide; kernel_rfl
private theorem b200d16 : Slice 0x200d16 [0x48, 0x89, 0xfb] := by constructor; decide; decide; kernel_rfl
private theorem b200d19 : Slice 0x200d19 [0x48, 0x8b, 0x4f, 0x78] := by constructor; decide; decide; kernel_rfl
private theorem b200d1d : Slice 0x200d1d [0x48, 0x89, 0xca] := by constructor; decide; decide; kernel_rfl
private theorem b200d20 : Slice 0x200d20 [0x48, 0x83, 0xe2, 0xfd] := by constructor; decide; decide; kernel_rfl
private theorem b200d24 : Slice 0x200d24 [0xbe, 0x05, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b200d29 : Slice 0x200d29 [0x48, 0x83, 0xfa, 0x01] := by constructor; decide; decide; kernel_rfl
private theorem b200d2d : Slice 0x200d2d [0x74, 0x3b] := by constructor; decide; decide; kernel_rfl
private theorem b200d2f : Slice 0x200d2f [0x48, 0x83, 0xf9, 0x0f] := by constructor; decide; decide; kernel_rfl
private theorem b200d33 : Slice 0x200d33 [0x7e, 0x19] := by constructor; decide; decide; kernel_rfl
private theorem b200d35 : Slice 0x200d35 [0x48, 0x83, 0xf9, 0x10] := by constructor; decide; decide; kernel_rfl
private theorem b200d39 : Slice 0x200d39 [0x74, 0x2a] := by constructor; decide; decide; kernel_rfl
private theorem b200d3b : Slice 0x200d3b [0x48, 0x83, 0xf9, 0x13] := by constructor; decide; decide; kernel_rfl
private theorem b200d3f : Slice 0x200d3f [0x74, 0x24] := by constructor; decide; decide; kernel_rfl
private theorem b200d41 : Slice 0x200d41 [0x48, 0x83, 0xf9, 0x11] := by constructor; decide; decide; kernel_rfl
private theorem b200d45 : Slice 0x200d45 [0x75, 0x17] := by constructor; decide; decide; kernel_rfl
private theorem b200d47 : Slice 0x200d47 [0xbe, 0x07, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b200d4c : Slice 0x200d4c [0xeb, 0x1c] := by constructor; decide; decide; kernel_rfl
private theorem b200d4e : Slice 0x200d4e [0x48, 0x85, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b200d51 : Slice 0x200d51 [0x74, 0x12] := by constructor; decide; decide; kernel_rfl
private theorem b200d53 : Slice 0x200d53 [0xbe, 0x04, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b200d58 : Slice 0x200d58 [0x48, 0x83, 0xf9, 0x06] := by constructor; decide; decide; kernel_rfl
private theorem b200d5c : Slice 0x200d5c [0x74, 0x0c] := by constructor; decide; decide; kernel_rfl
private theorem b200d5e : Slice 0x200d5e [0xbe, 0x0b, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b200d63 : Slice 0x200d63 [0xeb, 0x05] := by constructor; decide; decide; kernel_rfl
private theorem b200d65 : Slice 0x200d65 [0xbe, 0x08, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b200d6a : Slice 0x200d6a [0x48, 0x69, 0xc0, 0x90, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b200d71 : Slice 0x200d71 [0x48, 0x8d, 0xb8, 0x10, 0xd2, 0x20, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b200d78 : Slice 0x200d78 [0xe8, 0xf3, 0x01, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b200d7d : Slice 0x200d7d [0x48, 0x89, 0xdf] := by constructor; decide; decide; kernel_rfl
private theorem b200d80 : Slice 0x200d80 [0x48, 0x83, 0xc4, 0x08] := by constructor; decide; decide; kernel_rfl
private theorem b200d84 : Slice 0x200d84 [0x5b] := by constructor; decide; decide; kernel_rfl
private theorem b200d85 : Slice 0x200d85 [0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b200d86 : Slice 0x200d86 [0xe9, 0xa5, 0x11, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl

open Sched (R M D Slot proc field fieldNat)
variable {slot s : Slot} {p q a : Word} {u : Nat}

private theorem statusShift (o : Ordinary r) (h : Reached r k root 0x201d64) :
    Changed r k root 0x201d67 6 (((R r k 6).setWidth 32 <<< 8).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x201d67
    (shl_r32_imm8_effect_step 0x201d64 0xe6 8 rfl rfl)
    (shl_r32_imm8_effect_exact 0x201d64 0xe6 8 rfl rfl) h.pc b201d64 rfl rfl
  exact Fetched.change step o e.writes fun z ne =>
    e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

private theorem statusLow (o : Ordinary r) (h : Reached r k root 0x201d67) :
    Changed r k root 0x201d6a 6 (((R r k 6).setWidth 16).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x201d6a
    (movzx_r32_r16_effect_step 0x201d67 0xf6 rfl)
    (movzx_r32_r16_effect_exact 0x201d67 0xf6 rfl) h.pc b201d67 rfl rfl
  exact Fetched.change step o e.writes fun z ne =>
    e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem vectorMask (o : Ordinary r) (h : Reached r k root 0x200d20) :
    Changed r k root 0x200d24 2 (R r k 2 &&& 0xfffffffffffffffd) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x200d24
    (and_r64_imm8_effect_step 0x200d20 0x48 0xe2 0xfd (by decide) rfl rfl)
    (and_r64_imm8_effect_exact 0x200d20 0x48 0xe2 0xfd (by decide) rfl rfl) h.pc b200d20 rfl rfl
  exact Fetched.change step o e.writes fun z ne =>
    e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

structure LifeFlow (r : KernelRun) (k l : Nat) (sp : Word) (s : Slot) : Prop where
  flow : ProcFlow r k l (ExitWrites sp s)
  confined : ConfinedFds (M r k) → ConfinedFds (M r l)

theorem LifeFlow.stack (f : Flow r k l (StackPart sp)) : LifeFlow r k l sp s :=
  ⟨exitStack f,(ProcFlow.ofFlow f).confined (by
    intro t j i hi; have := fdAddr_bounds t j
    unfold StackPart; rw [small_add (by omega)]; omega)⟩

theorem LifeFlow.plain (v : Still r k l) : LifeFlow r k l sp s := .stack (.plain v)

theorem LifeFlow.trans (f : LifeFlow r k l sp s) (g : LifeFlow r l u sp s) :
    LifeFlow r k u sp s := ⟨f.flow.trans g.flow,g.confined ∘ f.confined⟩

theorem LifeFlow.grow (f : LifeFlow r k l sp s) (le : sp.toNat ≤ a.toNat) :
    LifeFlow r k l a s := ⟨f.flow.allow (fun _ => ExitWrites.grow le),f.confined⟩

theorem LifeFlow.authority (f : LifeFlow r k l sp s) : PreservedAuthority (M r k) (M r l) :=
  authorityExit f.flow

theorem LifeFlow.words {ws : List Word} (f : LifeFlow r k l sp s)
    (w : Words (M r k) sp ws) (lo : 0x1200000 ≤ sp.toNat) : Words (M r l) sp ws :=
  f.flow.saved w fun _ ge hi => exitOffStack lo ge hi

theorem stackExitRoot (f : Flow r k l (StackPart sp)) :
    exitRoot (M r l) root s = exitRoot (M r k) root s := by
  have v := stackRead f 0x20d1f0 32 (by decide)
  unfold D at v; unfold exitRoot; rw [v]

structure ExitCall (r : KernelRun) (k l : Nat) (root ret sp : Word) (slot : Slot) : Prop where
  dest : Reached r l (exitRoot (M r k) root slot) ret
  keep : PreservesCallee r k l
  frame : LifeFlow r k l sp slot
  result : ProcExited r (k+1) l root ret (sp-8) slot
  status : D r l (field slot 720) 32 = (R r k 6).setWidth 32

theorem callExit (o : Ordinary r) (hw : Sched.Hardware r) (h : Reached r k root p)
    (ptr : R r k 4 = sp) (hi : sp.toNat + 8 ≤ 0x1600000) (room : Space (M r k) sp 16)
    (di : R r k 7 = proc slot) (e : ExitReady r k root slot)
    (rel : BitVec 32) (part : Slice p (encodeCallRel32 rel))
    (target : branchTarget p 5 (rel.signExtend 64) = 0x200f70) (low : (p+5).toNat < 2^32) :
    ∃ l, ExitCall r k l root (p+5) sp slot := by
  have c := call o h (by unfold R at ptr; rw [ptr]) room.fst rel part (by rw [target]; decide)
  rw [target] at c
  have f := Flow.push c (sub8Bound room.fst)
  obtain ⟨l,z⟩ := proc_exit o hw c.dest c.ptr ⟨c.keep room.fst,c.top⟩ (flowSpace f room.rest)
    low ((c.regs 7 (by decide)).trans di) (e.stack f hi)
  have tail : LifeFlow r (k+1) l (sp-8) slot := ⟨z.back.flow,z.closed.confined⟩
  have d := z.back.dest
  rw [stackExitRoot f] at d
  refine ⟨l,d,?_,(LifeFlow.stack f).trans (tail.grow (sub8_le room.fst (Nat.le_refl _))),z,
    z.status.trans (congrArg (BitVec.setWidth 32) (c.regs 6 (by decide)))⟩
  intro j hj
  by_cases eq : j = 4
  · subst j; exact z.back.rsp.trans ((BitVec.sub_add_cancel sp 8).trans ptr.symm)
  exact (z.back.callee j hj eq).trans (c.regs j eq)

def groupStatus (code : Word) := (((code.setWidth 32 <<< 8).setWidth 16).setWidth 32)

structure GroupExited (r : KernelRun) (k l : Nat) (root ret sp : Word) (slot : Slot) : Prop where
  back : ProcBack r k l (exitRoot (M r k) root slot) ret sp (ExitWrites sp slot)
  result : R r l 0 = 0
  status : D r l (field slot 720) 32 = groupStatus (R r k 6)
  frame : LifeFlow r k l sp slot
  trace : ∃ j, ExitCall r (k+4) j root 0x201d6f (sp-8) slot ∧ l = j+3

theorem sys_exit_group (o : Ordinary r) (hw : Sched.Hardware r) (h : Reached r k root 0x201d60)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Space (M r k) sp 17)
    (low : ret.toNat < 2^32) (di : R r k 7 = proc slot) (e : ExitReady r k root slot) :
    ∃ l, GroupExited r k l root ret sp slot := by
  unfold R at ptr
  have stk : Stack r k 17 [ret] := Stack.start (by rw [ptr]; exact room) (by rw [ptr]; exact top)
  have p0 := push o h rfl stk.free.fst 0x55 (by unfold PushOpcode; decide) b201d60
  have p1 := mov64RRStep o p0.dest 0x48 0xe5 (by decide) rfl b201d61
  have p2 := statusShift o p1.dest
  have p3 := statusLow o p2.dest
  have st := (p1.still.trans p2.still).trans p3.still
  have f : Flow r k (k+4) (StackPart sp) :=
    (pushFlow p0 (by rw [ptr]; exact Nat.le_refl _)).trans (.plain st)
  have g : ∀ z, z ≠ 5 → z ≠ 6 → R r (k+4) z = R r (k+1) z := fun z n5 n6 =>
    (p3.other z n6).trans ((p2.other z n6).trans (p1.other z n5))
  have pos := (g 4 (by decide) (by decide)).trans (p0.ptr.trans (congrArg (·-8) ptr))
  have arg := (g 7 (by decide) (by decide)).trans ((p0.regs 7 (by decide)).trans di)
  have status : (R r (k+4) 6).setWidth 32 = groupStatus (R r k 6) := by
    have v : R r (k+2) 6 = R r k 6 := (p1.other 6 (by decide)).trans (p0.regs 6 (by decide))
    have v2 : R r (k+3) 6 = ((R r (k+2) 6).setWidth 32 <<< 8).setWidth 64 := p2.val
    have v3 : R r (k+4) 6 = ((R r (k+3) 6).setWidth 16).setWidth 64 := p3.val
    rw [v3,v2,v]; simp [groupStatus]
  obtain ⟨l,z⟩ := callExit o hw p3.dest pos room.fst.hi (flowSpace f room.rest)
    arg (e.stack f top.hi) 0xfffff201 b201d6a (by decide) (by decide)
  have d := z.dest
  rw [stackExitRoot f] at d
  have u := xor32SelfStep o d 0xc0 rfl rfl b201d6f
  have words : Words (M r (k+4)) (sp-8) [R r k 5,ret] := by
    have w := (stk.push p0).words
    rw [p0.ptr,ptr] at w
    exact w.above (.plain st.frame)
  have saved := z.frame.words words room.fst.lo
  have pos' := (u.other 4 (by decide)).trans ((z.keep 4 (by unfold callee; decide)).trans pos)
  have v := pop o u.dest pos' (saved.first.move u.still.frame) 0x5d (by unfold PopOpcode; decide)
    (by decide) b201d71
  have t := leave o v.dest v.ptr ((saved.rest.first.move u.still.frame).move v.below) low b201d72
  have tail := (u.still.trans v.still).trans t.still
  have life := ((LifeFlow.stack f).trans (z.frame.grow (sub8_le room.fst (Nat.le_refl _)))).trans
    (.plain tail)
  have := fieldNat slot (j := 720) (by decide)
  refine ⟨l+3,⟨t.dest,?_,?_,life.flow⟩,(t.other 0 (by decide)).trans
    ((v.regs 0 (by decide) (by decide)).trans u.val),(stillMemLoadEq tail _ _ (by omega)).trans
    (z.status.trans status),life,⟨l,z,rfl⟩⟩
  · exact t.val.trans (by rw [BitVec.sub_add_cancel])
  · intro j c n4
    by_cases n5 : j = 5
    · subst j; exact (t.other 5 (by decide)).trans v.val
    have free := calleeFree c
    exact (t.other j n4).trans ((v.regs j n5 n4).trans ((u.other j free.1).trans
      ((z.keep j c).trans ((g j n5 free.2.2.2.1).trans (p0.regs j n4)))))

theorem sysExitGroup_preserves_confinedFds (e : GroupExited r k l root ret sp slot)
    (cf : ConfinedFds (M r k)) : ConfinedFds (M r l) := e.frame.confined cf

theorem sysExitGroup_preserves_authority (e : GroupExited r k l root ret sp slot) :
    PreservedAuthority (M r k) (M r l) := e.frame.authority

theorem cmp64Eq {x y : Word} (f : flags (stage r k) = cmpSpec x y) :
    cc (stage r k) 4 = decide (x = y) := by
  rw [cc,f,condHolds_4,cmpSpec_ZF,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem cmp64Ne {x y : Word} (f : flags (stage r k) = cmpSpec x y) :
    cc (stage r k) 5 = decide (x ≠ y) := by
  rw [cc,f,cmpNe]; simp only [Ne,BitVec.toNat_inj]

theorem cmp64Le {x y : Word} (f : flags (stage r k) = cmpSpec x y) :
    cc (stage r k) 14 = decide (x.toInt ≤ y.toInt) := by
  have neg : ∀ v, condHolds 14 v = !(condHolds 15 v) := by
    intro v; rw [condHolds_14,condHolds_15]
    cases v.ZF <;> cases v.SF <;> cases v.OF <;> decide
  rw [cc,f,neg,cmpSpec_jg]
  by_cases e : y.toInt < x.toInt
  · rw [decide_eq_true e,decide_eq_false (show ¬ x.toInt ≤ y.toInt by omega)]; rfl
  rw [decide_eq_false e,decide_eq_true (show x.toInt ≤ y.toInt by omega)]; rfl

def faultSignal (v : Word) : Word :=
  if v &&& 0xfffffffffffffffd = 1 then 5
  else if v.toInt ≤ 15 then (if v = 0 then 8 else if v = 6 then 4 else 11)
  else if v = 16 then 8 else if v = 19 then 8 else if v = 17 then 7 else 11

private def SignalPath (r : KernelRun) (k : Nat) (root sig : Word) :=
  ∃ l, Reached r l root 0x200d6a ∧ Still r k l ∧ R r l 6 = sig ∧
    (∀ z, z ≠ 2 → z ≠ 6 → R r l z = R r k z)

private theorem SignalPath.pre (v : SignalPath r l root a)
    (st : Still r k l) (g : ∀ z, z ≠ 2 → z ≠ 6 → R r l z = R r k z) :
    SignalPath r k root a := by
  obtain ⟨u,d,f,si,h⟩ := v
  exact ⟨u,d,st.trans f,si,fun z n2 n6 => (h z n2 n6).trans (g z n2 n6)⟩

private theorem SignalPath.pair {p q : Word}
    (u : Retained r k root p) (v : Retained r (k+1) root q)
    (f : SignalPath r (k+2) root a) : SignalPath r k root a :=
  f.pre (u.still.trans v.still) fun z _ _ => (v.regs z).trans (u.regs z)

private theorem floatSig (o : Ordinary r) (h : Reached r k root 0x200d65) : SignalPath r k root 8 := by
  have v := mov32Imm32Step o h 0xbe (by unfold MovImmOpcode; decide) 8 b200d65
  exact ⟨_,v.dest,v.still,v.val,fun z _ n6 => v.other z n6⟩

private theorem segvSig (o : Ordinary r) (h : Reached r k root 0x200d5e) : SignalPath r k root 11 := by
  have v := mov32Imm32Step o h 0xbe (by unfold MovImmOpcode; decide) 11 b200d5e
  have w := jump8 o v.dest 5 b200d63 (by decide)
  exact ⟨_,w.dest,v.still.trans w.still,(w.regs 6).trans v.val,fun z _ n6 =>
    (w.regs z).trans (v.other z n6)⟩

private theorem lowVector (o : Ordinary r) (h : Reached r k root 0x200d4e) (cx : R r k 1 = a) :
    SignalPath r k root (if a = 0 then 8 else if a = 6 then 4 else 11) := by
  obtain ⟨t,f,_⟩ := test64SelfStep o h 0x48 0xc9 (by decide) rfl rfl b200d4e
  have b := cond8 o t.dest 4 0x12 _ f b200d51 (by decide)
  have d := b.dest
  change Reached r (k+2) root (if decide (R r k 1 = 0) then 0x200d65 else 0x200d53) at d
  rw [cx] at d
  apply SignalPath.pair t b
  by_cases z : a = 0
  · rw [decide_eq_true z] at d; simp only [z,↓reduceIte]; exact floatSig o d
  rw [decide_eq_false z] at d
  simp only [z,↓reduceIte]
  have v := mov32Imm32Step o d 0xbe (by unfold MovImmOpcode; decide) 4 b200d53
  obtain ⟨c,fc⟩ := Dispatch.cmp64Imm8Step o v.dest 0x48 0xf9 6 (by decide) rfl rfl b200d58
  have br := cond8 o c.dest 4 0xc _ (cmp64Eq fc) b200d5c (by decide)
  have dst := br.dest
  change Reached r (k+5) root (if decide (reg (stage r (k+3)) 1 = 6) then 0x200d6a else 0x200d5e) at dst
  unfold R at cx
  rw [v.other 1 (by decide),b.regs,t.regs,cx] at dst
  have st := (v.still.trans c.still).trans br.still
  have g : ∀ j, j ≠ 2 → j ≠ 6 → R r (k+5) j = R r (k+2) j := fun j _ n6 =>
    (br.regs j).trans ((c.regs j).trans (v.other j n6))
  by_cases eq : a = 6
  · rw [decide_eq_true eq] at dst
    simp only [eq,↓reduceIte]
    exact ⟨_,dst,st,(br.regs 6).trans ((c.regs 6).trans v.val),g⟩
  rw [decide_eq_false eq] at dst
  simp only [eq,↓reduceIte]; exact (segvSig o dst).pre st g

private theorem highVector (o : Ordinary r) (h : Reached r k root 0x200d35) (cx : R r k 1 = a) :
    SignalPath r k root (if a = 16 then 8 else if a = 19 then 8 else if a = 17 then 7 else 11) := by
  unfold R at cx
  obtain ⟨c0,f0⟩ := Dispatch.cmp64Imm8Step o h 0x48 0xf9 16 (by decide) rfl rfl b200d35
  have b0 := cond8 o c0.dest 4 42 _ (cmp64Eq f0) b200d39 (by decide)
  have d0 := b0.dest
  change Reached r (k+2) root (if decide (reg (stage r k) 1 = 16) then 0x200d65 else 0x200d3b) at d0
  rw [cx] at d0
  apply SignalPath.pair c0 b0
  by_cases e0 : a = 16
  · rw [decide_eq_true e0] at d0
    simp only [e0,↓reduceIte]; exact floatSig o d0
  rw [decide_eq_false e0] at d0
  simp only [e0,↓reduceIte]
  obtain ⟨c1,f1⟩ := Dispatch.cmp64Imm8Step o d0 0x48 0xf9 19 (by decide) rfl rfl b200d3b
  have b1 := cond8 o c1.dest 4 36 _ (cmp64Eq f1) b200d3f (by decide)
  have d1 := b1.dest
  change Reached r (k+4) root (if decide (reg (stage r (k+2)) 1 = 19) then 0x200d65 else 0x200d41) at d1
  rw [b0.regs,c0.regs,cx] at d1
  apply SignalPath.pair c1 b1
  by_cases e1 : a = 19
  · rw [decide_eq_true e1] at d1
    simp only [e1,↓reduceIte]; exact floatSig o d1
  rw [decide_eq_false e1] at d1
  simp only [e1,↓reduceIte]
  obtain ⟨c2,f2⟩ := Dispatch.cmp64Imm8Step o d1 0x48 0xf9 17 (by decide) rfl rfl b200d41
  have b2 := cond8 o c2.dest 5 23 _ (cmp64Ne f2) b200d45 (by decide)
  have d2 := b2.dest
  change Reached r (k+6) root (if decide (reg (stage r (k+4)) 1 ≠ 17) then 0x200d5e else 0x200d47) at d2
  rw [b1.regs,c1.regs,b0.regs,c0.regs,cx] at d2
  apply SignalPath.pair c2 b2
  by_cases e2 : a = 17
  case neg =>
    rw [decide_eq_true e2] at d2
    simp only [e2,↓reduceIte]; exact segvSig o d2
  rw [decide_eq_false (Not.intro (fun ne => ne e2))] at d2
  simp only [e2,↓reduceIte]
  have v := mov32Imm32Step o d2 0xbe (by unfold MovImmOpcode; decide) 7 b200d47
  have w := jump8 o v.dest 0x1c b200d4c (by decide)
  exact ⟨_,w.dest,v.still.trans w.still,(w.regs 6).trans v.val,fun z _ n6 =>
    (w.regs z).trans (v.other z n6)⟩

private theorem signalPath (o : Ordinary r) (h : Reached r k root 0x200d1d) (cx : R r k 1 = a) :
    SignalPath r k root (faultSignal a) := by
  have u1 := mov64RRStep o h 0x48 0xca (by decide) rfl b200d1d
  have u2 := vectorMask o u1.dest
  have u3 := mov32Imm32Step o u2.dest 0xbe (by unfold MovImmOpcode; decide) 5 b200d24
  obtain ⟨u4,f4⟩ := Dispatch.cmp64Imm8Step o u3.dest 0x48 0xfa 1 (by decide) rfl rfl b200d29
  have u5 := cond8 o u4.dest 4 0x3b _ (cmp64Eq f4) b200d2d (by decide)
  have d := u5.dest
  change Reached r (k+5) root (if decide (reg (stage r (k+3)) 2 = 1) then 0x200d6a else 0x200d2f) at d
  have dx : reg (stage r (k+3)) 2 = a &&& 0xfffffffffffffffd := by
    rw [u3.other 2 (by decide),u2.val]
    have eq : R r (k+1) 2 = a := u1.val.trans cx
    rw [eq]
  rw [dx] at d
  have g : ∀ z, z ≠ 2 → z ≠ 6 → R r (k+5) z = R r k z := by
    intro z n2 n6; unfold R
    rw [u5.regs,u4.regs,u3.other z n6,u2.other z n2,u1.other z n2]
  have st := ((((u1.still.trans u2.still).trans u3.still).trans u4.still).trans u5.still)
  unfold faultSignal
  by_cases eq : a &&& 0xfffffffffffffffd = 1
  · rw [decide_eq_true eq] at d
    simp only [eq,↓reduceIte]
    exact ⟨_,d,st,(u5.regs 6).trans ((u4.regs 6).trans u3.val),g⟩
  rw [decide_eq_false eq] at d
  simp only [eq,↓reduceIte]
  obtain ⟨c,f⟩ := Dispatch.cmp64Imm8Step o d 0x48 0xf9 15 (by decide) rfl rfl b200d2f
  have b := cond8 o c.dest 14 0x19 _ (cmp64Le f) b200d33 (by decide)
  have dest := b.dest
  change Reached r (k+7) root (if decide ((R r (k+5) 1).toInt ≤ 15) then 0x200d4e else 0x200d35) at dest
  have v := (g 1 (by decide) (by decide)).trans cx
  rw [v] at dest
  have v' := (b.regs 1).trans ((c.regs 1).trans v)
  apply SignalPath.pre _ st g
  apply SignalPath.pair c b
  by_cases le : a.toInt ≤ 15
  · rw [decide_eq_true le] at dest
    simp only [le,↓reduceIte]; exact lowVector o dest v'
  rw [decide_eq_false le] at dest
  simp only [le,↓reduceIte]; exact highVector o dest v'

private theorem faultPrepare {tf : Word} (o : Ordinary r) (h : Reached r k root 0x200d06)
    (live : LiveTables (M r k)) (di : R r k 7 = tf) (vec : Cell (M r k) (tf+120))
    (cur : D r k 0x20d1f0 32 = BitVec.ofNat 32 slot.val) :
    ∃ l, Reached r l root 0x200d78 ∧ Still r k l ∧ R r l 7 = proc slot ∧ R r l 3 = tf ∧
      R r l 6 = faultSignal (D r k (tf+120) 64) ∧
      (∀ z, z ≠ 0 → z ≠ 1 → z ≠ 2 → z ≠ 3 → z ≠ 6 → z ≠ 7 → R r l z = R r k z) := by
  have u1 := load32LowStep o h 0 (.rip 0xc4e4) (by decide) rfl rfl b200d06
    (a := 0x20d1f0) rfl (live.backed (by decide) (by decide))
  have u2 := mov32Imm32Step o u1.dest 0xb9 (by unfold MovImmOpcode; decide) 0xffffffff b200d0c
  have ax : reg (stage r (k+2)) 0 = num slot.val := by
    rw [u2.other 0 (by decide)]
    exact u1.val.trans ((num_word_eq_memLoad32 _ _).trans
      ((congrArg (BitVec.setWidth 64) cur).trans (ofNat32_setWidth64 (by omega))))
  obtain ⟨u3,f3⟩ := cmp64RRStep o u2.dest 0x48 0xc8 (by decide) rfl b200d11
  have no : cc (stage r (k+3)) 4 = false := by
    rw [cmp64Eq f3]
    change decide (reg (stage r (k+2)) 0 = reg (stage r (k+2)) 1) = false
    erw [ax,u2.val]; exact (by decide : ∀ s : Slot, decide (num s.val = 0xffffffff) = false) slot
  have u4 := cond8 o u3.dest 4 0x75 false no b200d14 (by decide)
  have u5 := mov64RRStep o u4.dest 0x48 0xfb (by decide) rfl b200d16
  have st5 := ((((u1.still.trans u2.still).trans u3.still).trans u4.still).trans u5.still)
  have arg : reg (stage r (k+4)) 7 = tf := by
    unfold R at di; rw [u4.regs 7, u3.regs 7, u2.other 7 (by decide), u1.other 7 (by decide),di]
  have u6 := Dispatch.load64Step o u5.dest 0x48 (by decide) 1 (.base 7 (.d8 120)) (by decide) rfl rfl
    b200d19 (a := tf+120) (by
      change reg (stage r (k+5)) 7 + 120 = _; rw [u5.other 7 (by decide),arg])
    (vec.transport st5.frame).writable.toBacked
  have cx : R r (k+6) 1 = D r k (tf+120) 64 :=
    u6.val.trans (stillMemLoadEq st5 _ _ vec.hi)
  obtain ⟨l,d,f,si,g⟩ := signalPath o u6.dest cx
  have ax' : R r l 0 = num slot.val := by
    rw [g 0 (by decide) (by decide)]; unfold R
    rw [u6.other 0 (by decide), u5.other 0 (by decide), u4.regs 0, u3.regs 0,ax]
  have v := imul64Imm32Step o d 0x48 0xc0 (by decide) rfl 912 b200d6a
  have w := lea64Step o v.dest 0x48 (by decide) 7 (.base 0 (.d32 0x20d210)) (by decide) rfl rfl b200d71
  have g' : ∀ z, z ≠ 0 → z ≠ 7 → R r (l+2) z = R r l z :=
    fun z n0 n7 => (w.other z n7).trans (v.other z n0)
  refine ⟨_,w.dest,(((st5.trans u6.still).trans f).trans v.still).trans w.still,?_,
    (g' 3 (by decide) (by decide)).trans ((g 3 (by decide) (by decide)).trans
      ((u6.other 3 (by decide)).trans (u5.val.trans arg))),
    (g' 6 (by decide) (by decide)).trans si,?_⟩
  · apply w.val.trans
    change reg (stage r (l+1)) 0 + 0x20d210 = _
    have mul : reg (stage r (l+1)) 0 = BitVec.ofInt 64 ((R r l 0).toInt * (912 : Word).toInt) := v.val
    rw [mul,ax']
    exact (by decide : ∀ s : Slot, BitVec.ofInt 64 ((num s.val).toInt * (912 : Word).toInt) +
      0x20d210 = proc s) slot
  · intro z n0 n1 n2 n3 n6 n7
    rw [g' z n0 n7,g z n2 n6]; unfold R
    rw [u6.other z n1, u5.other z n3, u4.regs z, u3.regs z, u2.other z n1, u1.other z n0]

structure FaultDispatched (r : KernelRun) (k l : Nat) (root sp tf : Word) (slot : Slot) : Prop where
  dest : Reached r l (exitRoot (M r k) root slot) 0x201f30
  rsp : R r l 4 = sp
  di : R r l 7 = tf
  status : D r l (field slot 720) 32 = (faultSignal (D r k (tf+120) 64)).setWidth 32
  frame : LifeFlow r k l sp slot
  trace : ∃ i j, k+4 ≤ i ∧ ExitCall r i j root 0x200d7d (sp-8-8-8) slot ∧ l = j+5

theorem fault_dispatch {tf : Word} (o : Ordinary r) (hw : Sched.Hardware r)
    (h : Reached r k root 0x200d00) (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret)
    (room : Space (M r k) sp 19) (di : R r k 7 = tf) (vec : Cell (M r k) (tf+120))
    (above : sp.toNat ≤ (tf+120).toNat)
    (cur : D r k 0x20d1f0 32 = BitVec.ofNat 32 slot.val) (e : ExitReady r k root slot) :
    ∃ l, FaultDispatched r k l root sp tf slot := by
  unfold R at ptr
  have stk0 : Stack r k 19 [ret] := Stack.start (by rw [ptr]; exact room) (by rw [ptr]; exact top)
  have le0 : (reg (stage r k) 4).toNat ≤ sp.toNat := Nat.le_of_eq (congrArg BitVec.toNat ptr)
  have p0 := push o h rfl stk0.free.fst 0x55 (by unfold PushOpcode; decide) b200d00
  have stk1 := stk0.push p0
  have le1 : (reg (stage r (k+1)) 4).toNat ≤ sp.toNat := by rw [p0.ptr]; exact sub8_le stk0.free.fst le0
  have p1 := mov64RRStep o p0.dest 0x48 0xe5 (by decide) rfl b200d01
  have stk2 := stk1.still p1.still (p1.other 4 (by decide))
  have le2 : (reg (stage r (k+2)) 4).toNat ≤ sp.toNat := by rw [p1.other 4 (by decide)]; exact le1
  have p2 := push o p1.dest rfl stk2.free.fst 0x53 (by unfold PushOpcode; decide) b200d04
  have stk3 := stk2.push p2
  have le3 : (reg (stage r (k+3)) 4).toNat ≤ sp.toNat := by rw [p2.ptr]; exact sub8_le stk2.free.fst le2
  have p3 := push o p2.dest rfl stk3.free.fst 0x50 (by unfold PushOpcode; decide) b200d05
  have stk4 := stk3.push p3
  have fl : Flow r k (k+4) (StackPart sp) := ((((pushFlow p0 le0).trans (.plain p1.still)).trans (pushFlow p2 le2)).trans (pushFlow p3 le3))
  have pos : reg (stage r (k+4)) 4 = sp-8-8-8 := by rw [p3.ptr, p2.ptr, p1.other 4 (by decide), p0.ptr,ptr]
  have sv3 : reg (stage r (k+2)) 3 = reg (stage r k) 3 := by rw [p1.other 3 (by decide), p0.regs 3 (by decide)]
  have sv0 : reg (stage r (k+3)) 0 = reg (stage r k) 0 := by rw [p2.regs 0 (by decide), p1.other 0 (by decide), p0.regs 0 (by decide)]
  have saved := stk4.words
  rw [pos] at saved
  change Words (M r (k+4)) (sp-8-8-8) [reg (stage r (k+3)) 0,reg (stage r (k+2)) 3,reg (stage r k) 5,ret] at saved
  rw [sv0,sv3] at saved
  have arg7 : reg (stage r (k+4)) 7 = reg (stage r k) 7 := by rw [p3.regs 7 (by decide), p2.regs 7 (by decide), p1.other 7 (by decide), p0.regs 7 (by decide)]
  obtain ⟨i,d,st,arg,bx,si,g⟩ := faultPrepare o p3.dest (e.live.flow fl) (arg7.trans di)
    (fl.cell vec) ((stackRead fl _ _ (by decide)).trans cur)
  have f := fl.trans (.plain st)
  have eq : D r (k+4) (tf+120) 64 = D r k (tf+120) 64 := by
    apply flowMemLoadEq fl _ _ vec.hi
    intro j hj; have := vec.hi; unfold StackPart; rw [small_add (by omega)]; omega
  rw [eq] at si
  have cell := room.rest.rest.fst
  obtain ⟨j,z⟩ := callExit o hw d ((g 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans pos) cell.hi (flowSpace f room.rest.rest.rest) arg (e.stack f top.hi)
    0x1f3 b200d78 (by decide) (by decide)
  have save := z.frame.words (saved.above (.plain st.frame)) cell.lo
  have dest := z.dest
  rw [stackExitRoot f] at dest
  have a0 := mov64RRStep o dest 0x48 0xdf (by decide) rfl b200d7d
  have a1 := add64Imm8Step o a0.dest 0x48 0xc4 8 (by decide) rfl rfl b200d80
  have pos1 : R r (j+2) 4 = sp-8-8 := by
    have v : R r (j+2) 4 = R r (j+1) 4 + 8 := a1.val
    have ptr' : R r (j+1) 4 = sp-8-8-8 := (a0.other 4 (by decide)).trans
      ((z.keep 4 (by unfold callee; decide)).trans ((g 4 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans pos))
    rw [v,ptr',BitVec.sub_add_cancel]
  have w1 := save.rest.above (mem' := M r (j+2)) (.plain (a0.still.trans a1.still).frame)
  rw [BitVec.sub_add_cancel] at w1
  have a2 := pop o a1.dest pos1 w1.first 0x5b (by unfold PopOpcode; decide) (by decide) b200d84
  have a3 := pop o a2.dest a2.ptr (w1.rest.first.move a2.below) 0x5d
    (by unfold PopOpcode; decide) (by decide) b200d85
  have a4 := jump32 o a3.dest 0x11a5 b200d86 (by decide)
  have tail := ((((a0.still.trans a1.still).trans a2.still).trans a3.still).trans a4.still)
  have le := sub8_le cell (sub8_le room.rest.fst (sub8_le room.fst (Nat.le_refl _)))
  have := fieldNat slot (j := 720) (by decide)
  refine ⟨_,a4.dest,(a4.regs 4).trans (a3.ptr.trans (by rw [BitVec.sub_add_cancel,BitVec.sub_add_cancel])),
    ?_,(stillMemLoadEq tail _ _ (by omega)).trans (z.status.trans (congrArg (BitVec.setWidth 32) si)),
    ((LifeFlow.stack f).trans (z.frame.grow le)).trans (.plain tail),⟨i,j,st.order,z,rfl⟩⟩
  exact (a4.regs 7).trans ((a3.regs 7 (by decide) (by decide)).trans
    ((a2.regs 7 (by decide) (by decide)).trans ((a1.other 7 (by decide)).trans
      (a0.val.trans ((z.keep 3 (by unfold callee; decide)).trans bx)))))

theorem faultDispatch_preserves_confinedFds {tf : Word} (e : FaultDispatched r k l root sp tf slot)
    (cf : ConfinedFds (M r k)) : ConfinedFds (M r l) := e.frame.confined cf

theorem faultDispatch_preserves_authority {tf : Word} (e : FaultDispatched r k l root sp tf slot) :
    PreservedAuthority (M r k) (M r l) := e.frame.authority

theorem cmpRM32Rex (o : Ordinary r) (h : Reached r k root p)
    (rex : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (src : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB)
    (part : Slice p (rex :: 0x3b :: am.modrm src :: am.tail))
    (eq : am.addr (stage r k) (p + num (3 + am.tail.length)) = a)
    (rd : Backed (M r k) a 4) :
    Retained r k root (p + num (3 + am.tail.length)) ∧
    flags (stage r (k+1)) = cmpSpec (lo (stage r k) (gprNumber 0 (rexR rex.toBitVec) src)) (memLoad (M r k) a 32) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [←eq] at rd ⊢
  have b := rd.busData
  obtain ⟨t, step, e⟩ := plain h (p + num (3 + am.tail.length))
    (cmp_r32_m32_rex_effect_step_data p rex hrex src am hv hx hb)
    (cmp_r32_m32_rex_effect_exact_data p rex hrex src am hv hx hb)
    ⟨h.pc,b.limit,b⟩ part rfl rfl
  refine ⟨Fetched.keep step o (fun z => e.agrees.agree (.reg z) (by simp) rfl), ?_⟩
  rw [(Fetched.result step o).next o]
  have z : flags t = cmpSpec (lo (stage r k) (gprNumber 0 (rexR rex.toBitVec) src)) (memLoad (stage r k).external (am.addr (stage r k) (p + num (3 + am.tail.length))) 32) := exactFlags e.flags
  change flags t = _
  rw [z, Backed.load (n := 32) b, stage_ram]

theorem load32Ext (o : Ordinary r) (h : Reached r k root p) (dst : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 1)
    (part : Slice p (0x41 :: 0x8B :: am.modrm dst :: am.tail))
    (eq : am.addr (stage r k) (p + num (3 + am.tail.length)) = a)
    (rd : Backed (M r k) a 4) :
    Changed r k root (p + num (3 + am.tail.length))
      (gprNumber 0 0 dst) (num (ramReadU32 (M r k) a).toNat) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [←eq] at rd ⊢
  have b := rd.busData
  obtain ⟨t, step, e⟩ := plain h (p + num (3 + am.tail.length))
    (mov_r32_m32_effect_step_data p 0x41 (by decide) dst am hv hx.symm hb.symm)
    (mov_r32_m32_effect_exact_data p 0x41 (by decide) dst am hv hx.symm hb.symm)
    ⟨h.pc,b.limit,b⟩ part rfl rfl
  refine Fetched.change step o (e.writes.trans (wordNum b)) ?_
  intro j ne
  exact e.agrees.agree (.reg j)
    (by change _ ∉ [Component.reg (gprNumber 0 0 dst), .rip]; simp; exact ne) rfl

private theorem markKill (o : Ordinary r) (h : Reached r k root 0x201dc7) :
    Changed r k root 0x201dc9 1 (mergeGPR 8 1 (R r k 1)) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x201dc9
    (mov_r8_imm8_effect_step 0x201dc7 0xb1 (by decide) 1)
    (mov_r8_imm8_effect_exact 0x201dc7 0xb1 (by decide) 1) h.pc b201dc7 rfl rfl
  exact Fetched.change step o e.writes fun z ne =>
    e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem incKill (o : Ordinary r) (h : Reached r k root 0x201e24) :
    Changed r k root 0x201e2b 13 (R r k 13 + 912) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x201e2b
    (add_r64_imm32_effect_step 0x201e24 0x49 0xc5 912 (by decide) rfl rfl)
    (add_r64_imm32_effect_exact 0x201e24 0x49 0xc5 912 (by decide) rfl rfl) h.pc b201e24 rfl rfl
  exact Fetched.change step o e.writes fun z ne =>
    e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

private theorem killNop (o : Ordinary r) (h : Reached r k root 0x201e18) :
    Retained r k root 0x201e20 := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  let am : AddrMode := .sib 0 (some 0) 0 (.d32 0)
  obtain ⟨_,step,e⟩ := plain h 0x201e20
    (nop_m_effect_step 0x201e18 [] (by decide) (by decide) am (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x201e18 [] (by decide) (by decide) am (by decide) (by decide) (by decide))
    h.pc (by unfold am; exact b201e18) rfl rfl
  exact Fetched.keep step o fun j =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

def nonPositive (v : BitVec 32) := decide (v = 0) || v.msb

theorem testNonPositive {v : BitVec 32} {f : StatusFlags}
    (h : (testFlags v).Allows f) : condHolds 14 f = nonPositive v := by
  have z : f.ZF = (v == 0#32) := h.2.2.2.1
  have s : f.SF = v.msb := h.2.2.2.2.1
  have o : f.OF = false := h.2.2.2.2.2
  rw [condHolds_14,z,s,o,beq_zero_eq_decide]; simp [nonPositive]

private theorem killPid (o : Ordinary r) (h : Reached r k root 0x201db4) :
    Retained r k root 0x201db7 ∧
    cc (stage r (k+1)) 14 = nonPositive (lo (stage r k) 15) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x201db7
    (test_r32_r32_rex_effect_step 0x201db4 0x45 0xff (by decide) rfl)
    (test_r32_r32_rex_effect_exact 0x201db4 0x45 0xff (by decide) rfl) h.pc b201db4 rfl rfl
  have hf : (testFlags (lo (stage r k) 15 &&& lo (stage r k) 15)).Allows (flags t) := e.flags
  rw [BitVec.and_self] at hf
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [cc,(Fetched.result step o).next o]; exact testNonPositive hf

theorem stillField {n off : Nat} (f : Still r k l) (s : Slot) (ho : off ≤ 904) (hn : n ≤ 64) :
    D r l (field s off) n = D r k (field s off) n := by
  have := fieldNat s (j := off) (by omega)
  exact stillMemLoadEq f _ _ (by omega)

def KillMatch (m : Ram) (s : Slot) (pid : BitVec 32) :=
  memLoad m (field s 688) 32 ≠ 0 ∧ memLoad m (field s 692) 32 = pid

def NoKillBefore (m : Ram) (pid : BitVec 32) (n : Nat) :=
  ∀ s : Slot, s.val < n → ¬ KillMatch m s pid

def killOff (n : Nat) := num (912*n)

private theorem killProbe (o : Ordinary r) (h : Reached r k root 0x201dc0)
    (ix : R r k 13 = killOff s.val) (live : LiveTables (M r k)) :
    ∃ l, Still r k l ∧ (∀ z, z ≠ 1 → z ≠ 2 → R r l z = R r k z) ∧
      (R r l 1).setWidth 8 = 1 ∧ lo (stage r l) 2 = D r k (field s 688) 32 ∧
      ((KillMatch (M r k) s (lo (stage r k) 15) ∧ Reached r l root 0x201dd6) ∨
       (¬ KillMatch (M r k) s (lo (stage r k) 15) ∧ Reached r l root 0x201e20)) := by
  have := fieldNat s (j := 688) (by decide)
  have := fieldNat s (j := 692) (by decide)
  have u := load32Ext o h 2 (.base 13 (.d32 0x20d4c0)) (by decide) rfl rfl b201dc0
    (a := field s 688) (by
      change R r k 13 + 0x20d4c0 = _; rw [ix]
      exact (by decide : ∀ t : Slot, killOff t.val + 0x20d4c0 = field t 688) s)
    (live.backed (by omega) (by omega))
  have v := markKill o u.dest
  obtain ⟨t,f⟩ := test32SelfStep o v.dest 0xd2 rfl rfl b201dc9
  have dx : lo (stage r (k+2)) 2 = D r k (field s 688) 32 :=
    readLo ((v.other 2 (by decide)).trans u.val)
  have cond : cc (stage r (k+3)) 4 = decide (D r k (field s 688) 32 = 0) := by rw [←dx]; exact f
  have b := cond8 o t.dest 4 0x53 _ cond b201dcb (by decide)
  have st := ((u.still.trans v.still).trans t.still).trans b.still
  have g : ∀ z, z ≠ 1 → z ≠ 2 → R r (k+4) z = R r k z := fun z n1 n2 =>
    (b.regs z).trans ((t.regs z).trans ((v.other z n1).trans (u.other z n2)))
  have cl : (R r (k+4) 1).setWidth 8 = 1 := by
    unfold R; rw [b.regs,t.regs,v.val,setWidth_mergeGPR8]
  have dx' : lo (stage r (k+4)) 2 = D r k (field s 688) 32 := by
    unfold lo; rw [b.regs,t.regs]; exact dx
  have d := b.dest
  by_cases z : D r k (field s 688) 32 = 0
  · rw [decide_eq_true z] at d
    exact ⟨_,st,g,cl,dx',.inr ⟨fun w => w.1 z,d⟩⟩
  rw [decide_eq_false z] at d
  obtain ⟨c,fc⟩ := cmpMR32Rex o d 0x45 (by decide) 7 (.base 13 (.d32 0x20d4c4))
    (by decide) rfl rfl b201dcd (a := field s 692) (by
      change R r (k+4) 13 + 0x20d4c4 = _; rw [g 13 (by decide) (by decide),ix]
      exact (by decide : ∀ t : Slot, killOff t.val + 0x20d4c4 = field t 692) s)
    ((live.flow (P := Headers) (.plain st)).backed (by omega) (by omega))
  have test : cc (stage r (k+5)) 5 = decide (D r k (field s 692) 32 ≠ lo (stage r k) 15) := by
    have pid : lo (stage r (k+4)) 15 = lo (stage r k) 15 :=
      congrArg (BitVec.setWidth 32) (g 15 (by decide) (by decide))
    rw [←pid,←stillField st s (off := 692) (n := 32) (by decide) (by decide)]
    exact cmpUnequal fc
  have b' := cond8 o c.dest 5 0x4a _ test b201dd4 (by decide)
  have d' := b'.dest
  refine ⟨_,(st.trans c.still).trans b'.still,fun j n1 n2 =>
    (b'.regs j).trans ((c.regs j).trans (g j n1 n2)),?_,?_,?_⟩
  · unfold R; rw [b'.regs,c.regs]; exact cl
  · unfold lo; rw [b'.regs,c.regs]; exact dx'
  · by_cases eq : D r k (field s 692) 32 = lo (stage r k) 15
    · rw [decide_eq_false (Not.intro fun ne => ne eq)] at d'
      exact .inl ⟨⟨z,eq⟩,d'⟩
    rw [decide_eq_true eq] at d'
    exact .inr ⟨fun w => eq w.2,d'⟩

private theorem killAdvance (o : Ordinary r) (h : Reached r k root 0x201e20)
    (ix : R r k 13 = killOff s.val) (cl : (R r k 1).setWidth 8 = 1) :
    Reached r (k+5) root (if s.val+1 = 16 then 0x201e34 else 0x201dc0) ∧ Still r k (k+5) ∧
    (∀ z, z ≠ 13 → R r (k+5) z = R r k z) ∧ R r (k+5) 13 = killOff (s.val+1) := by
  obtain ⟨u,f⟩ := test8SelfStep o h 0xc9 rfl (by decide) (by decide) rfl b201e20
  have no : cc (stage r (k+1)) 4 = false := by
    rw [f]; change decide ((R r k 1).setWidth 8 = 0) = _; rw [cl]; rfl
  have v := cond8 o u.dest 4 0x12 false no b201e22 (by decide)
  have w := incKill o v.dest
  have val : R r (k+3) 13 = killOff (s.val+1) := by
    apply w.val.trans
    have e : R r (k+2) 13 = killOff s.val := (v.regs 13).trans ((u.regs 13).trans ix)
    rw [e]; exact (by decide : ∀ i : Slot, killOff i.val + 912 = killOff (i.val+1)) s
  obtain ⟨c,fc⟩ := cmp64Imm32Step o w.dest 0x49 0xfd 0x3900 (by decide) rfl rfl b201e2b
  have test : cc (stage r (k+4)) 5 = decide (s.val+1 ≠ 16) := by
    rw [cmp64Ne fc]; change decide (R r (k+3) 13 ≠ 0x3900) = _
    rw [val]; exact (by decide : ∀ i : Slot, decide (killOff (i.val+1) ≠ 0x3900) =
      decide (i.val+1 ≠ 16)) s
  have b := cond8 o c.dest 5 0x8c _ test b201e32 (by decide)
  refine ⟨?_,((((u.still.trans v.still).trans w.still).trans c.still).trans b.still),fun z n =>
    (b.regs z).trans ((c.regs z).trans ((w.other z n).trans ((v.regs z).trans (u.regs z)))),
    (b.regs 13).trans ((c.regs 13).trans val)⟩
  have d := b.dest
  change Reached r (k+5) root (if decide (s.val+1 ≠ 16) then 0x201dc0 else 0x201e34) at d
  by_cases e : s.val+1 = 16 <;> simpa [e] using d

private theorem killScan {j k : Nat} {pid : BitVec 32} (o : Ordinary r)
    (live : LiveTables (M r j)) (n : Nat) (hn : n ≤ 16)
    (fromJ : Still r j k)
    (h : Reached r k root (if n = 16 then 0x201e34 else 0x201dc0))
    (ix : R r k 13 = killOff n) (arg : lo (stage r k) 15 = pid)
    (prev : NoKillBefore (M r j) pid n) :
    ∃ l, Still r j l ∧ (∀ z, z ≠ 1 → z ≠ 2 → z ≠ 13 → R r l z = R r k z) ∧
      ((NoKillBefore (M r j) pid 16 ∧ Reached r l root 0x201e39) ∨
       ∃ s : Slot, NoKillBefore (M r j) pid s.val ∧ KillMatch (M r j) s pid ∧
        Reached r l root 0x201dd6 ∧ R r l 13 = killOff s.val ∧ lo (stage r l) 2 = D r j (field s 688) 32) := by
  by_cases last : n = 16
  · subst n; have w := jump8 o h 3 b201e34 (by decide)
    exact ⟨_,fromJ.trans w.still,fun z _ _ _ => w.regs z,.inl ⟨prev,w.dest⟩⟩
  have lt : n < 16 := by omega
  let s : Slot := ⟨n,lt⟩
  simp only [last,↓reduceIte] at h
  obtain ⟨m,st,g,cl,dx,br⟩ := killProbe (s := s) o h ix (live.flow (P := Headers) (.plain fromJ))
  have eq : KillMatch (M r k) s (lo (stage r k) 15) ↔ KillMatch (M r j) s pid := by
    unfold KillMatch; rw [arg,stillMemLoadEq fromJ _ _ (by have := fieldNat s (j := 688) (by decide); omega),
      stillMemLoadEq fromJ _ _ (by have := fieldNat s (j := 692) (by decide); omega)]
  have ix' := (g 13 (by decide) (by decide)).trans ix
  rcases br with ⟨yes,d⟩|⟨no,d⟩
  · exact ⟨m,fromJ.trans st,fun z n1 n2 _ => g z n1 n2,.inr ⟨s,prev,eq.mp yes,d,ix',
      dx.trans (stillField fromJ s (by decide) (by decide))⟩⟩
  obtain ⟨d',st',g',next⟩ := killAdvance (s := s) o d ix' cl
  have arg' : lo (stage r (m+5)) 15 = pid :=
    (congrArg (BitVec.setWidth 32) ((g' 15 (by decide)).trans (g 15 (by decide) (by decide)))).trans arg
  have prev' : NoKillBefore (M r j) pid (n+1) := by
    intro t ht
    by_cases e : t.val = n
    · have id : t = s := Fin.ext e
      rw [id]; exact fun w => no (eq.mpr w)
    exact prev t (by omega)
  obtain ⟨l,f,gl,res⟩ := killScan o live (n+1) lt ((fromJ.trans st).trans st') d' next arg' prev'
  exact ⟨l,f,fun z n1 n2 n13 => (gl z n1 n2 n13).trans ((g' z n13).trans (g z n1 n2)),res⟩
termination_by 16-n

def KillAbsent (m : Ram) (pid : BitVec 32) (sig code : Word) :=
  (sig ≠ 9 ∧ sig ≠ 0 ∧ code = 0xffffffffffffffea) ∨
  ((sig = 9 ∨ sig = 0) ∧ (nonPositive pid = true ∨ NoKillBefore m pid 16) ∧
    code = 0xfffffffffffffffd)

def KillFound (m : Ram) (pid : BitVec 32) (sig : Word) (s : Slot) :=
  (sig = 9 ∨ sig = 0) ∧ nonPositive pid = false ∧ NoKillBefore m pid s.val ∧ KillMatch m s pid

private theorem killStart (o : Ordinary r) (h : Reached r k root 0x201d97)
    (live : LiveTables (M r k)) (sig : R r k 3 = R r k 2) :
    ∃ l, Still r k l ∧ R r l 4 = R r k 4 ∧ R r l 3 = R r k 3 ∧ R r l 12 = R r k 12 ∧
      ((Reached r l root 0x201e39 ∧ KillAbsent (M r k) (lo (stage r k) 15) (R r k 3) (R r l 14)) ∨
      ∃ s, KillFound (M r k) (lo (stage r k) 15) (R r k 3) s ∧ Reached r l root 0x201dd6 ∧
        R r l 13 = killOff s.val ∧ lo (stage r l) 2 = D r k (field s 688) 32) := by
  obtain ⟨u,f⟩ := Dispatch.cmp64Imm8Step o h 0x48 0xfa 9 (by decide) rfl rfl b201d97
  have b := cond8 o u.dest 4 0x10 _ (cmp64Eq f) b201d9b (by decide)
  have d := b.dest
  change Reached r (k+2) root (if decide (R r k 2 = 9) then 0x201dad else 0x201d9d) at d
  rw [←sig] at d
  have st := u.still.trans b.still
  have g : ∀ z, R r (k+2) z = R r k z := fun z => (b.regs z).trans (u.regs z)
  have fork : ∃ j, Still r k j ∧ (∀ z, z ≠ 14 → R r j z = R r k z) ∧
      ((Reached r j root 0x201e39 ∧ R r k 3 ≠ 9 ∧ R r k 3 ≠ 0 ∧ R r j 14 = 0xffffffffffffffea) ∨
        (Reached r j root 0x201dad ∧ (R r k 3 = 9 ∨ R r k 3 = 0))) := by
    by_cases nine : R r k 3 = 9
    · rw [decide_eq_true nine] at d
      exact ⟨_,st,fun z _ => g z,.inr ⟨d,.inl nine⟩⟩
    rw [decide_eq_false nine] at d
    have v := Trap.mov64Imm32Step o d 0x49 0xc6 (by decide) rfl rfl 0xffffffea b201d9d
    obtain ⟨t,ft,_⟩ := test64SelfStep o v.dest 0x48 0xdb (by decide) rfl rfl b201da4
    have cond : cc (stage r (k+4)) 5 = decide (R r k 3 ≠ 0) := by
      have e : R r (k+3) 3 = R r k 3 := (v.other 3 (by decide)).trans (g 3)
      rw [cc,condHolds_5,←condHolds_4,←cc,ft]
      change (!decide (R r (k+3) 3 = 0)) = _
      rw [e]; simp
    have w := cond32 o t.dest 5 0x8c _ cond b201da7 (by decide)
    have dw := w.dest
    refine ⟨_,((st.trans v.still).trans t.still).trans w.still,fun z nz =>
      (w.regs z).trans ((t.regs z).trans ((v.other z nz).trans (g z))),?_⟩
    by_cases z : R r k 3 = 0
    · rw [decide_eq_false (Not.intro fun ne => ne z)] at dw
      exact .inr ⟨dw,.inr z⟩
    rw [decide_eq_true z] at dw
    exact .inl ⟨dw,nine,z,(w.regs 14).trans ((t.regs 14).trans v.val)⟩
  obtain ⟨j,fj,gj,res⟩ := fork
  rcases res with ⟨dest,bad⟩ | ⟨dest,ok⟩
  · exact ⟨_,fj,gj 4 (by decide),gj 3 (by decide),gj 12 (by decide),.inl ⟨dest,.inl bad⟩⟩
  have v := Trap.mov64Imm32Step o dest 0x49 0xc6 (by decide) rfl rfl 0xfffffffd b201dad
  obtain ⟨t,ft⟩ := killPid o v.dest
  have id : lo (stage r (j+1)) 15 = lo (stage r k) 15 :=
    congrArg (BitVec.setWidth 32) ((v.other 15 (by decide)).trans (gj 15 (by decide)))
  rw [id] at ft
  have w := cond32 o t.dest 14 0x7c _ ft b201db7 (by decide)
  have dw := w.dest
  have f3 := ((fj.trans v.still).trans t.still).trans w.still
  have g3 : ∀ z, z ≠ 14 → R r (j+3) z = R r k z := fun z nz =>
    (w.regs z).trans ((t.regs z).trans ((v.other z nz).trans (gj z nz)))
  have err : R r (j+3) 14 = 0xfffffffffffffffd := (w.regs 14).trans ((t.regs 14).trans v.val)
  cases eq : nonPositive (lo (stage r k) 15) with
  | true =>
    rw [eq] at dw
    exact ⟨_,f3,g3 4 (by decide),g3 3 (by decide),g3 12 (by decide),.inl ⟨dw,.inr ⟨ok,.inl eq,err⟩⟩⟩
  | false =>
    rw [eq] at dw
    have x := xor32SelfRexStep o dw 0x45 0xed (by decide) rfl rfl b201dbd
    have arg : lo (stage r (j+4)) 15 = lo (stage r k) 15 :=
      congrArg (BitVec.setWidth 32) ((x.other 15 (by decide)).trans (g3 15 (by decide)))
    obtain ⟨l,fl,gl,out⟩ := killScan o live 0 (by decide) (f3.trans x.still) x.dest x.val arg
      (by intro s lt; omega)
    have keep : ∀ z : BitVec 5, z ≠ 1 → z ≠ 2 → z ≠ 13 → z ≠ 14 → R r l z = R r k z :=
      fun z n1 n2 n13 n14 => (gl z n1 n2 n13).trans ((x.other z n13).trans (g3 z n14))
    refine ⟨l,fl,keep 4 (by decide) (by decide) (by decide) (by decide),
      keep 3 (by decide) (by decide) (by decide) (by decide),
      keep 12 (by decide) (by decide) (by decide) (by decide),?_⟩
    rcases out with ⟨none,d'⟩ | ⟨s,miss,hit,more⟩
    · exact .inl ⟨d',.inr ⟨ok,.inr none,(gl 14 (by decide) (by decide) (by decide)).trans
        ((x.other 14 (by decide)).trans err)⟩⟩
    exact .inr ⟨s,⟨ok,eq,miss,hit⟩,more⟩

private theorem killAnswer (o : Ordinary r) (h : Reached r k root 0x201e20)
    (cx : R r k 1 = 0) :
    Reached r (k+3) root 0x201e39 ∧ Still r k (k+3) ∧ R r (k+3) 4 = R r k 4 ∧
    R r (k+3) 14 = R r k 0 := by
  obtain ⟨u,f⟩ := test8SelfStep o h 0xc9 rfl (by decide) (by decide) rfl b201e20
  have yes : cc (stage r (k+1)) 4 = true := by
    rw [f]; change decide ((R r k 1).setWidth 8 = 0) = _; rw [cx]; rfl
  have v := cond8 o u.dest 4 0x12 true yes b201e22 (by decide)
  have w := mov64RRStep o v.dest 0x49 0xc6 (by decide) rfl b201e36
  exact ⟨w.dest,(u.still.trans v.still).trans w.still,(w.other 4 (by decide)).trans
    ((v.regs 4).trans (u.regs 4)),w.val.trans ((v.regs 0).trans (u.regs 0))⟩

abbrev IsChild (m : Ram) (s caller : Slot) := memLoad m (field s 696) 32 = memLoad m (field caller 692) 32

private theorem killParent (o : Ordinary r) (h : Reached r k root 0x201dd6)
    (ix : R r k 13 = killOff s.val) (caller : R r k 12 = proc slot) (live : LiveTables (M r k)) :
    Reached r (k+3) root (if IsChild (M r k) s slot then 0x201de7 else 0x201e0f) ∧
    Still r k (k+3) ∧ (∀ z, z ≠ 0 → R r (k+3) z = R r k z) := by
  have := fieldNat s (j := 696) (by decide)
  have := fieldNat slot (j := 692) (by decide)
  have v := load32Ext o h 0 (.base 13 (.d32 0x20d4c8)) (by decide) rfl rfl b201dd6
    (a := field s 696) (by
      change R r k 13 + 0x20d4c8 = _; rw [ix]
      exact (by decide : ∀ t : Slot, killOff t.val + 0x20d4c8 = field t 696) s)
    (live.backed (by omega) (by omega))
  obtain ⟨c,f⟩ := cmpRM32Rex o v.dest 0x41 (by decide) 0 (.sib 12 none 0 (.d32 692))
    (by decide) rfl rfl b201ddd (a := field slot 692) (by
      change reg (stage r (k+1)) 12 + 692 = _
      unfold R at caller; rw [v.other 12 (by decide),caller]; exact procPlus slot)
    ((live.flow (P := Headers) (.plain v.still)).backed (by omega) (by omega))
  have cond : cc (stage r (k+2)) 5 = decide (D r k (field s 696) 32 ≠ D r k (field slot 692) 32) := by
    have dx : lo (stage r (k+1)) 0 = D r k (field s 696) 32 := readLo v.val
    rw [←dx,←stillField v.still slot (off := 692) (n := 32) (by decide) (by decide)]
    exact cmpUnequal f
  have b := cond8 o c.dest 5 0x28 _ cond b201de5 (by decide)
  refine ⟨?_,(v.still.trans c.still).trans b.still,fun z nz =>
    (b.regs z).trans ((c.regs z).trans (v.other z nz))⟩
  have d := b.dest
  change Reached r (k+3) root (if decide (D r k (field s 696) 32 ≠ D r k (field slot 692) 32)
    then 0x201e0f else 0x201de7) at d
  unfold IsChild; unfold D at d
  by_cases e : memLoad (M r k) (field s 696) 32 = memLoad (M r k) (field slot 692) 32 <;>
    simpa [e] using d

private theorem killNonChild (o : Ordinary r) (h : Reached r k root 0x201e0f) :
    Reached r (k+6) root 0x201e39 ∧ Still r k (k+6) ∧ R r (k+6) 4 = R r k 4 ∧
    R r (k+6) 14 = 0xffffffffffffffff := by
  have v := Trap.mov64Imm32Step o h 0x48 0xc0 (by decide) rfl rfl 0xffffffff b201e0f
  have x := xor32SelfStep o v.dest 0xc9 rfl rfl b201e16
  have w := killNop o x.dest
  obtain ⟨d,f,g,a⟩ := killAnswer o w.dest ((w.regs 1).trans x.val)
  exact ⟨d,((v.still.trans x.still).trans w.still).trans f,
    g.trans ((w.regs 4).trans ((x.other 4 (by decide)).trans (v.other 4 (by decide)))),
    a.trans ((w.regs 0).trans ((x.other 0 (by decide)).trans v.val))⟩

private theorem killChild (o : Ordinary r) (h : Reached r k root 0x201de7) :
    ∃ l, Still r k l ∧ R r l 4 = R r k 4 ∧
      (((R r k 3 = 0 ∨ lo (stage r k) 2 = 3) ∧ Reached r l root 0x201e39 ∧ R r l 14 = 0) ∨
        (R r k 3 ≠ 0 ∧ lo (stage r k) 2 ≠ 3 ∧ Reached r l root 0x201df8 ∧ R r l 13 = R r k 13)) := by
  have x := xor32SelfStep o h 0xc0 rfl rfl b201de7
  have v := mov32Imm32Step o x.dest 0xb9 (by unfold MovImmOpcode; decide) 0 b201de9
  obtain ⟨t,f,_⟩ := test64SelfStep o v.dest 0x48 0xdb (by decide) rfl rfl b201dee
  have test : cc (stage r (k+3)) 4 = decide (R r k 3 = 0) := by
    rw [f]; change decide (reg (stage r (k+2)) 3 = 0) = _
    rw [v.other 3 (by decide),x.other 3 (by decide)]
  have b := cond8 o t.dest 4 0x2d _ test b201df1 (by decide)
  have d := b.dest
  have st := ((x.still.trans v.still).trans t.still).trans b.still
  have g : ∀ z, z ≠ 0 → z ≠ 1 → R r (k+4) z = R r k z := fun z n0 n1 =>
    (b.regs z).trans ((t.regs z).trans ((v.other z n1).trans (x.other z n0)))
  have ax : R r (k+4) 0 = 0 := (b.regs 0).trans ((t.regs 0).trans ((v.other 0 (by decide)).trans x.val))
  have cx : R r (k+4) 1 = 0 := (b.regs 1).trans ((t.regs 1).trans v.val)
  by_cases z : R r k 3 = 0
  · rw [decide_eq_true z] at d
    obtain ⟨endpc,tail,pos,ans⟩ := killAnswer o d cx
    exact ⟨_,st.trans tail,pos.trans (g 4 (by decide) (by decide)),.inl ⟨.inl z,endpc,ans.trans ax⟩⟩
  rw [decide_eq_false z] at d
  obtain ⟨c,fc⟩ := cmp32Imm8Step o d 0xfa 3 rfl rfl b201df3
  have cond : cc (stage r (k+5)) 4 = decide (lo (stage r k) 2 = 3) := by
    have eq : lo (stage r (k+4)) 2 = lo (stage r k) 2 :=
      congrArg (BitVec.setWidth 32) (g 2 (by decide) (by decide))
    rw [←eq]; exact cmpEqual fc
  have br := cond8 o c.dest 4 0x28 _ cond b201df6 (by decide)
  have dst := br.dest
  have f6 := (st.trans c.still).trans br.still
  have keep : ∀ j, R r (k+6) j = R r (k+4) j := fun j => (br.regs j).trans (c.regs j)
  have ptr := (keep 4).trans (g 4 (by decide) (by decide))
  by_cases zombie : lo (stage r k) 2 = 3
  · rw [decide_eq_true zombie] at dst
    obtain ⟨endpc,tail,pos,ans⟩ := killAnswer o dst ((keep 1).trans cx)
    exact ⟨_,f6.trans tail,pos.trans ptr,.inl ⟨.inr zombie,endpc,ans.trans ((keep 0).trans ax)⟩⟩
  rw [decide_eq_false zombie] at dst
  exact ⟨_,f6,ptr,.inr ⟨z,zombie,dst,(keep 13).trans (g 13 (by decide) (by decide))⟩⟩

private theorem killLive (o : Ordinary r) (hw : Sched.Hardware r) (h : Reached r k root 0x201df8)
    (ix : R r k 13 = killOff s.val) (ptr : R r k 4 = sp)
    (hi : sp.toNat + 8 ≤ 0x1600000) (room : Space (M r k) sp 16)
    (e : ExitReady r k root s) :
    ∃ l, Reached r l (exitRoot (M r k) root s) 0x201e39 ∧ LifeFlow r k l sp s ∧
      R r l 4 = sp ∧ R r l 14 = 0 ∧ D r l (field s 720) 32 = 9 ∧
      ∃ j, ExitCall r (k+2) j root 0x201e09 sp s ∧ l = j+6 := by
  have u := lea64Step o h 0x49 (by decide) 7 (.base 13 (.d32 0x20d210)) (by decide) rfl rfl b201df8
  have v := mov32Imm32Step o u.dest 0xbe (by unfold MovImmOpcode; decide) 9 b201dff
  have di : R r (k+2) 7 = proc s := by
    apply (v.other 7 (by decide)).trans; apply u.val.trans
    change R r k 13 + 0x20d210 = _; rw [ix]
    exact (by decide : ∀ t : Slot, killOff t.val + 0x20d210 = proc t) s
  have pos := (v.other 4 (by decide)).trans ((u.other 4 (by decide)).trans ptr)
  have st : Flow r k (k+2) (StackPart sp) := .plain (u.still.trans v.still)
  obtain ⟨j,call1⟩ := callExit o hw v.dest pos hi (flowSpace st room) di (e.stack st hi)
    0xfffff167 b201e04 (by decide) (by decide)
  have d := call1.dest
  rw [stackExitRoot st] at d
  have x := xor32SelfStep o d 0xc9 rfl rfl b201e09
  have y := xor32SelfStep o x.dest 0xc0 rfl rfl b201e0b
  have b := jump8 o y.dest 0x11 b201e0d (by decide)
  obtain ⟨endpc,f,g,ans⟩ := killAnswer o b.dest
    ((b.regs 1).trans ((y.other 1 (by decide)).trans x.val))
  have tail := ((x.still.trans y.still).trans b.still).trans f
  have status : D r j (field s 720) 32 = 9 :=
    call1.status.trans (congrArg (BitVec.setWidth 32) (show R r (k+2) 6 = 9 from v.val))
  exact ⟨_,endpc,((LifeFlow.stack st).trans call1.frame).trans (.plain tail),
    g.trans ((b.regs 4).trans ((y.other 4 (by decide)).trans ((x.other 4 (by decide)).trans
      ((call1.keep 4 (by unfold callee; decide)).trans pos)))),
    ans.trans ((b.regs 0).trans y.val),(stillField tail s (by decide) (by decide)).trans status,
    ⟨j,call1,rfl⟩⟩

def KillOutcome (r : KernelRun) (k l : Nat) (root sp : Word) (caller : Slot) (pid : BitVec 32)
    (sig code finalRoot : Word) (target : Slot) :=
  let m := M r k
  (KillAbsent m pid sig code ∧ finalRoot = root ∧ Still r k l) ∨
  KillFound m pid sig target ∧
    ((¬ IsChild m target caller ∧ code = 0xffffffffffffffff ∧ finalRoot = root ∧ Still r k l) ∨
    (IsChild m target caller ∧ code = 0 ∧
      (((sig = 0 ∨ memLoad m (field target 688) 32 = 3) ∧ finalRoot = root ∧ Still r k l) ∨
      (sig = 9 ∧ memLoad m (field target 688) 32 ≠ 3 ∧ finalRoot = exitRoot m root target ∧
        D r l (field target 720) 32 = 9 ∧ ∃ i j, k ≤ i ∧ ExitCall r i j root 0x201e09 sp target ∧ l = j+6))))

private theorem killBody (o : Ordinary r) (hw : Sched.Hardware r) (h : Reached r k root 0x201d97)
    (caller : R r k 12 = proc slot) (sig : R r k 3 = R r k 2)
    (ptr : R r k 4 = sp) (hi : sp.toNat + 8 ≤ 0x1600000) (room : Space (M r k) sp 16)
    (e : ∀ s, ExitReady r k root s) :
    ∃ l rt s, Reached r l rt 0x201e39 ∧ LifeFlow r k l sp s ∧ R r l 4 = sp ∧
      KillOutcome r k l root sp slot (lo (stage r k) 15) (R r k 3) (R r l 14) rt s := by
  obtain ⟨j,st,pos,bx,r12,res⟩ := killStart o h (e slot).live sig
  rcases res with ⟨d,absent⟩|⟨s,found,d,ix,dx⟩
  · exact ⟨j,root,slot,d,.plain st,pos.trans ptr,.inl ⟨absent,rfl,st⟩⟩
  obtain ⟨dest,f,g⟩ := killParent o d ix (r12.trans caller) ((e s).live.flow (P := Headers) (.plain st))
  have eq : IsChild (M r j) s slot ↔ IsChild (M r k) s slot := by
    unfold IsChild
    rw [stillMemLoadEq st _ _ (by have := fieldNat s (j := 696) (by decide); omega),
      stillMemLoadEq st _ _ (by have := fieldNat slot (j := 692) (by decide); omega)]
  have pos' := (g 4 (by decide)).trans (pos.trans ptr)
  by_cases child : IsChild (M r k) s slot
  case neg =>
    simp only [show ¬ IsChild (M r j) s slot from fun v => child (eq.mp v),↓reduceIte] at dest
    obtain ⟨endpc,tail,endsp,ans⟩ := killNonChild o dest
    have all := (st.trans f).trans tail
    exact ⟨_,root,s,endpc,.plain all,endsp.trans pos',.inr ⟨found,.inl ⟨child,ans,rfl,all⟩⟩⟩
  have yes : IsChild (M r j) s slot := eq.mpr child
  rw [ite_eq_left yes] at dest
  obtain ⟨m,toM,pm,action⟩ := killChild o dest
  have all := (st.trans f).trans toM
  have val := (g 3 (by decide)).trans bx
  have state : lo (stage r (j+3)) 2 = D r k (field s 688) 32 :=
    (congrArg (BitVec.setWidth 32) (g 2 (by decide))).trans dx
  rw [val,state] at action
  rcases action with ⟨ignore,endpc,ans⟩|⟨nz,live,d',off⟩
  · exact ⟨m,root,s,endpc,.plain all,pm.trans pos',.inr ⟨found,.inr
      ⟨child,ans,.inl ⟨ignore,rfl,all⟩⟩⟩⟩
  have pre : Flow r k m (StackPart sp) := .plain all
  obtain ⟨l,hl,life,pl,ans,status,i,call1,last⟩ := killLive o hw d'
    (off.trans ((g 13 (by decide)).trans ix)) (pm.trans pos') hi (flowSpace pre room) ((e s).stack pre hi)
  rw [stackExitRoot pre] at hl
  have nine := found.1.elim id (fun z => False.elim (nz z))
  have := all.order
  exact ⟨l,_,s,hl,(LifeFlow.plain all).trans life,pl,.inr ⟨found,.inr
    ⟨child,ans,.inr ⟨nine,live,rfl,status,⟨m+2,i,by omega,call1,last⟩⟩⟩⟩⟩

def sysFrame (sp : Word) := sp-8-8-8-8-8-8
def sysWords (r : KernelRun) (k : Nat) (ret : Word) :=
  [R r k 3,R r k 12,R r k 13,R r k 14,R r k 15,R r k 5,ret]

private theorem killLeave {j : Nat} (o : Ordinary r) (h : Reached r k root 0x201e3c)
    (ptr : R r k 4 = sysFrame sp-8) (saved : Words (M r k) (sysFrame sp-8) (R r j 0 :: sysWords r j ret))
    (low : ret.toNat < 2^32) :
    Reached r (k+8) root ret ∧ R r (k+8) 4 = sp+8 ∧ R r (k+8) 0 = R r k 0 ∧
    (∀ z, callee z → z ≠ 4 → R r (k+8) z = R r j z) ∧ Still r k (k+8) := by
  unfold sysWords sysFrame at saved
  have p0 := add64Imm8Step o h 0x48 0xc4 8 (by decide) rfl rfl b201e3c
  have pos0 : R r (k+1) 4 = sp-8-8-8-8-8-8 := by
    have v : R r (k+1) 4 = R r k 4 + 8 := p0.val
    rw [v,ptr]; exact BitVec.sub_add_cancel _ _
  have w0 := (saved.rest).above (mem' := M r (k+1)) (.plain p0.still.frame)
  rw [BitVec.sub_add_cancel] at w0
  have p1 := pop o p0.dest pos0 w0.first 0x5b (by unfold PopOpcode; decide) (by decide) b201e40
  have pos1 := p1.ptr.trans (BitVec.sub_add_cancel _ 8)
  have w1 := w0.rest.above (mem' := M r (k+2)) (.plain p1.still.frame)
  rw [BitVec.sub_add_cancel] at w1
  have p2 := popHi o p1.dest pos1 w1.first 0x5c (by unfold PopOpcode; decide) (by decide) b201e41
  have pos2 := p2.ptr.trans (BitVec.sub_add_cancel _ 8)
  have w2 := w1.rest.above (mem' := M r (k+3)) (.plain p2.still.frame)
  rw [BitVec.sub_add_cancel] at w2
  have p3 := popHi o p2.dest pos2 w2.first 0x5d (by unfold PopOpcode; decide) (by decide) b201e43
  have pos3 := p3.ptr.trans (BitVec.sub_add_cancel _ 8)
  have w3 := w2.rest.above (mem' := M r (k+4)) (.plain p3.still.frame)
  rw [BitVec.sub_add_cancel] at w3
  have p4 := popHi o p3.dest pos3 w3.first 0x5e (by unfold PopOpcode; decide) (by decide) b201e45
  have pos4 := p4.ptr.trans (BitVec.sub_add_cancel _ 8)
  have w4 := w3.rest.above (mem' := M r (k+5)) (.plain p4.still.frame)
  rw [BitVec.sub_add_cancel] at w4
  have p5 := popHi o p4.dest pos4 w4.first 0x5f (by unfold PopOpcode; decide) (by decide) b201e47
  have pos5 := p5.ptr.trans (BitVec.sub_add_cancel _ 8)
  have w5 := w4.rest.above (mem' := M r (k+6)) (.plain p5.still.frame)
  rw [BitVec.sub_add_cancel] at w5
  have p6 := pop o p5.dest pos5 w5.first 0x5d (by unfold PopOpcode; decide) (by decide) b201e49
  have pos6 := p6.ptr.trans (BitVec.sub_add_cancel _ 8)
  have w6 := w5.rest.above (mem' := M r (k+7)) (.plain p6.still.frame)
  rw [BitVec.sub_add_cancel] at w6
  have end1 := leave o p6.dest pos6 w6.first low b201e4a
  refine ⟨end1.dest,end1.val,(end1.other 0 (by decide)).trans ((p6.regs 0 (by decide) (by decide)).trans ((p5.regs 0 (by decide) (by decide)).trans ((p4.regs 0 (by decide) (by decide)).trans ((p3.regs 0 (by decide) (by decide)).trans ((p2.regs 0 (by decide) (by decide)).trans ((p1.regs 0 (by decide) (by decide)).trans (p0.other 0 (by decide)))))))),?_,
    (((((((p0.still.trans p1.still).trans p2.still).trans p3.still).trans p4.still).trans p5.still).trans p6.still).trans end1.still)⟩
  intro z c ne
  rw [callee_saved_mem] at c
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (end1.other 3 (by decide)).trans ((p6.regs 3 (by decide) (by decide)).trans ((p5.regs 3 (by decide) (by decide)).trans ((p4.regs 3 (by decide) (by decide)).trans ((p3.regs 3 (by decide) (by decide)).trans ((p2.regs 3 (by decide) (by decide)).trans (p1.val))))))
  · contradiction
  · exact (end1.other 5 (by decide)).trans (p6.val)
  · exact (end1.other 12 (by decide)).trans ((p6.regs 12 (by decide) (by decide)).trans ((p5.regs 12 (by decide) (by decide)).trans ((p4.regs 12 (by decide) (by decide)).trans ((p3.regs 12 (by decide) (by decide)).trans (p2.val)))))
  · exact (end1.other 13 (by decide)).trans ((p6.regs 13 (by decide) (by decide)).trans ((p5.regs 13 (by decide) (by decide)).trans ((p4.regs 13 (by decide) (by decide)).trans (p3.val))))
  · exact (end1.other 14 (by decide)).trans ((p6.regs 14 (by decide) (by decide)).trans ((p5.regs 14 (by decide) (by decide)).trans (p4.val)))
  · exact (end1.other 15 (by decide)).trans ((p6.regs 15 (by decide) (by decide)).trans (p5.val))

structure Killed (r : KernelRun) (k l : Nat) (root ret sp : Word) (slot : Slot)
    (rt : Word) (target : Slot) : Prop where
  back : ProcBack r k l rt ret sp (ExitWrites sp target)
  frame : LifeFlow r k l sp target
  entry : Flow r k (k+11) (StackPart sp)
  result : ∃ j, l = j+9 ∧ KillOutcome r (k+11) j root (sysFrame sp-8) slot
    ((R r k 6).setWidth 32) (R r k 2) (R r l 0) rt target

theorem sys_kill (o : Ordinary r) (hw : Sched.Hardware r) (h : Reached r k root 0x201d80)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Space (M r k) sp 23)
    (low : ret.toNat < 2^32) (di : R r k 7 = proc slot) (e : ∀ s, ExitReady r k root s) :
    ∃ l rt target, Killed r k l root ret sp slot rt target := by
  unfold R at ptr
  have stk0 : Stack r k 23 [ret] := Stack.start (by rw [ptr]; exact room) (by rw [ptr]; exact top)
  have le0 : (reg (stage r k) 4).toNat ≤ sp.toNat := Nat.le_of_eq (congrArg BitVec.toNat ptr)
  have p0 := push o h rfl stk0.free.fst 0x55 (by unfold PushOpcode; decide) b201d80
  have stk1 := stk0.push p0
  have le1 : (reg (stage r (k+1)) 4).toNat ≤ sp.toNat := by rw [p0.ptr]; exact sub8_le stk0.free.fst le0
  have p1 := mov64RRStep o p0.dest 0x48 0xe5 (by decide) rfl b201d81
  have stk2 := stk1.still p1.still (p1.other 4 (by decide))
  have le2 : (reg (stage r (k+2)) 4).toNat ≤ sp.toNat := by rw [p1.other 4 (by decide)]; exact le1
  have p2 := pushHi o p1.dest rfl stk2.free.fst 0x57 (by unfold PushOpcode; decide) b201d84
  have stk3 := stk2.push p2
  have le3 : (reg (stage r (k+3)) 4).toNat ≤ sp.toNat := by rw [p2.ptr]; exact sub8_le stk2.free.fst le2
  have p3 := pushHi o p2.dest rfl stk3.free.fst 0x56 (by unfold PushOpcode; decide) b201d86
  have stk4 := stk3.push p3
  have le4 : (reg (stage r (k+4)) 4).toNat ≤ sp.toNat := by rw [p3.ptr]; exact sub8_le stk3.free.fst le3
  have p4 := pushHi o p3.dest rfl stk4.free.fst 0x55 (by unfold PushOpcode; decide) b201d88
  have stk5 := stk4.push p4
  have le5 : (reg (stage r (k+5)) 4).toNat ≤ sp.toNat := by rw [p4.ptr]; exact sub8_le stk4.free.fst le4
  have p5 := pushHi o p4.dest rfl stk5.free.fst 0x54 (by unfold PushOpcode; decide) b201d8a
  have stk6 := stk5.push p5
  have le6 : (reg (stage r (k+6)) 4).toNat ≤ sp.toNat := by rw [p5.ptr]; exact sub8_le stk5.free.fst le5
  have p6 := push o p5.dest rfl stk6.free.fst 0x53 (by unfold PushOpcode; decide) b201d8c
  have stk7 := stk6.push p6
  have le7 : (reg (stage r (k+7)) 4).toNat ≤ sp.toNat := by rw [p6.ptr]; exact sub8_le stk6.free.fst le6
  have p7 := push o p6.dest rfl stk7.free.fst 0x50 (by unfold PushOpcode; decide) b201d8d
  have stk8 := stk7.push p7
  have fl : Flow r k (k+8) (StackPart sp) := ((((((((pushFlow p0 le0).trans (.plain p1.still)).trans (pushFlow p2 le2)).trans (pushFlow p3 le3)).trans (pushFlow p4 le4)).trans (pushFlow p5 le5)).trans (pushFlow p6 le6)).trans (pushFlow p7 le7))
  have pos : reg (stage r (k+8)) 4 = sp-8-8-8-8-8-8-8 := by rw [p7.ptr, p6.ptr, p5.ptr, p4.ptr, p3.ptr, p2.ptr, p1.other 4 (by decide), p0.ptr,ptr]
  have sv15 : reg (stage r (k+2)) 15 = reg (stage r k) 15 := by rw [p1.other 15 (by decide), p0.regs 15 (by decide)]
  have sv14 : reg (stage r (k+3)) 14 = reg (stage r k) 14 := by rw [p2.regs 14 (by decide), p1.other 14 (by decide), p0.regs 14 (by decide)]
  have sv13 : reg (stage r (k+4)) 13 = reg (stage r k) 13 := by rw [p3.regs 13 (by decide), p2.regs 13 (by decide), p1.other 13 (by decide), p0.regs 13 (by decide)]
  have sv12 : reg (stage r (k+5)) 12 = reg (stage r k) 12 := by rw [p4.regs 12 (by decide), p3.regs 12 (by decide), p2.regs 12 (by decide), p1.other 12 (by decide), p0.regs 12 (by decide)]
  have sv3 : reg (stage r (k+6)) 3 = reg (stage r k) 3 := by rw [p5.regs 3 (by decide), p4.regs 3 (by decide), p3.regs 3 (by decide), p2.regs 3 (by decide), p1.other 3 (by decide), p0.regs 3 (by decide)]
  have sv0 : reg (stage r (k+7)) 0 = reg (stage r k) 0 := by rw [p6.regs 0 (by decide), p5.regs 0 (by decide), p4.regs 0 (by decide), p3.regs 0 (by decide), p2.regs 0 (by decide), p1.other 0 (by decide), p0.regs 0 (by decide)]
  have saved := stk8.words
  rw [pos] at saved
  change Words (M r (k+8)) (sp-8-8-8-8-8-8-8) [reg (stage r (k+7)) 0,reg (stage r (k+6)) 3,reg (stage r (k+5)) 12,reg (stage r (k+4)) 13,reg (stage r (k+3)) 14,reg (stage r (k+2)) 15,reg (stage r k) 5,ret] at saved
  rw [sv0,sv3,sv12,sv13,sv14,sv15] at saved
  have arg2 : reg (stage r (k+8)) 2 = reg (stage r k) 2 := by rw [p7.regs 2 (by decide), p6.regs 2 (by decide), p5.regs 2 (by decide), p4.regs 2 (by decide), p3.regs 2 (by decide), p2.regs 2 (by decide), p1.other 2 (by decide), p0.regs 2 (by decide)]
  have arg6 : reg (stage r (k+8)) 6 = reg (stage r k) 6 := by rw [p7.regs 6 (by decide), p6.regs 6 (by decide), p5.regs 6 (by decide), p4.regs 6 (by decide), p3.regs 6 (by decide), p2.regs 6 (by decide), p1.other 6 (by decide), p0.regs 6 (by decide)]
  have arg7 : reg (stage r (k+8)) 7 = reg (stage r k) 7 := by rw [p7.regs 7 (by decide), p6.regs 7 (by decide), p5.regs 7 (by decide), p4.regs 7 (by decide), p3.regs 7 (by decide), p2.regs 7 (by decide), p1.other 7 (by decide), p0.regs 7 (by decide)]
  have u1 := mov64RRStep o p7.dest 0x48 0xd3 (by decide) rfl b201d8e
  have u2 := mov64RRStep o u1.dest 0x49 0xf7 (by decide) rfl b201d91
  have u3 := mov64RRStep o u2.dest 0x49 0xfc (by decide) rfl b201d94
  have st := (u1.still.trans u2.still).trans u3.still
  have f := fl.trans (.plain st)
  have caller : R r (k+11) 12 = proc slot :=
    u3.val.trans ((u2.other 7 (by decide)).trans ((u1.other 7 (by decide)).trans (arg7.trans di)))
  have sig : R r (k+11) 3 = R r k 2 := (u3.other 3 (by decide)).trans
    ((u2.other 3 (by decide)).trans (u1.val.trans arg2))
  have dx : R r (k+11) 2 = R r k 2 := by unfold R; rw [u3.other 2 (by decide), u2.other 2 (by decide), u1.other 2 (by decide),arg2]
  have pid : lo (stage r (k+11)) 15 = (R r k 6).setWidth 32 :=
    congrArg (BitVec.setWidth 32) ((u3.other 15 (by decide)).trans
      (u2.val.trans ((u1.other 6 (by decide)).trans arg6)))
  have pos' : R r (k+11) 4 = sysFrame sp-8 := by
    unfold R; rw [u3.other 4 (by decide), u2.other 4 (by decide), u1.other 4 (by decide),pos]; rfl
  have cell := room.rest.rest.rest.rest.rest.rest.fst
  obtain ⟨j,rt,s,d,life,ptr',out⟩ := killBody o hw u3.dest caller (sig.trans dx.symm) pos'
    cell.hi (flowSpace f room.rest.rest.rest.rest.rest.rest.rest) (fun s => (e s).stack f top.hi)
  have save := life.words (saved.above (.plain st.frame)) cell.lo
  have v := mov64RRStep o d 0x4c 0xf0 (by decide) rfl b201e39
  obtain ⟨dest,rsp,ax,g,tail⟩ := killLeave o v.dest ((v.other 4 (by decide)).trans ptr')
    (save.above (.plain v.still.frame)) low
  have le : (sysFrame sp-8).toNat ≤ sp.toNat := sub8_le cell
    (sub8_le room.rest.rest.rest.rest.rest.fst (sub8_le room.rest.rest.rest.rest.fst
      (sub8_le room.rest.rest.rest.fst (sub8_le room.rest.rest.fst
        (sub8_le room.rest.fst (sub8_le room.fst (Nat.le_refl _)))))))
  have total := ((LifeFlow.stack f).trans (life.grow le)).trans (.plain (v.still.trans tail))
  have ans : R r (j+9) 0 = R r j 14 := ax.trans v.val
  rw [pid,sig,←ans] at out
  exact ⟨_,rt,s,⟨dest,rsp,g,total.flow⟩,total,f,⟨j,rfl,out⟩⟩

theorem sysKill_preserves_confinedFds {rt : Word} (e : Killed r k l root ret sp slot rt s)
    (cf : ConfinedFds (M r k)) : ConfinedFds (M r l) := e.frame.confined cf

theorem sysKill_preserves_authority {rt : Word} (e : Killed r k l root ret sp slot rt s) :
    PreservedAuthority (M r k) (M r l) := e.frame.authority

end Channel
end JobChannel.HTTPS.Agent.Low
