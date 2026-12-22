import Harness.Proofs.SchedOps
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}
open Pipes Loop
variable {l u : Nat} {sp ret w : Word} {d : BitVec 5} {slot : Fin 16}

namespace Sched
open X86Proofs.VM

theorem bytes201e60 : Slice 0x201e60 [0x55] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem bytes201e61 : Slice 0x201e61 [0x48,0x89,0xe5] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem bytes201e64 : Slice 0x201e64 [0x5d] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem bytes201e65 : Slice 0x201e65 [0xe9,0xa6,0x66,0x00,0x00] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem bytes201f00 : Slice 0x201f00 [0x55] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem bytes201f01 : Slice 0x201f01 [0x48,0x89,0xe5] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem bytes201f04 : Slice 0x201f04 [0x53] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem bytes201f05 : Slice 0x201f05 [0x50] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem bytes201f06 : Slice 0x201f06 [0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem bytes201f10 : Slice 0x201f10 [0xe8,0x4b,0xff,0xff,0xff] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem bytes201f15 : Slice 0x201f15 [0x83,0xf8,0xff] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem bytes201f18 : Slice 0x201f18 [0x0f,0x45,0xd8] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem bytes201f1b : Slice 0x201f1b [0x74,0xf3] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem bytes201f1d : Slice 0x201f1d [0x89,0xd8] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem bytes201f1f : Slice 0x201f1f [0x48,0x83,0xc4,0x08] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem bytes201f23 : Slice 0x201f23 [0x5b] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem bytes201f24 : Slice 0x201f24 [0x5d] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem bytes201f25 : Slice 0x201f25 [0xc3] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem op208606 (o : Ordinary r) (h : Here r k root 0x208606) :
    Put r k root 0x20860b 3 (0xffffffff) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x20860b
    (mov_r32_imm32_effect_step 0x208606 0xbb (by unfold MovImmOpcode; decide) 0xffffffff)
    (mov_r32_imm32_effect_exact 0x208606 0xbb (by unfold MovImmOpcode; decide) 0xffffffff)
    h.dest.pc bytes208606 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem op201e60 (o : Ordinary r) (h : Here r k root 0x201e60)
    (pos : R r k 4 - 8 = a) (c : Cell (M r k) a) :
    Push r k root 0x201e61 a (R r k 5) :=
  pushed h.bank (push o h.dest pos c 0x55 (by unfold PushOpcode; decide) bytes201e60)

theorem op201e61 (o : Ordinary r) (h : Here r k root 0x201e61) :
    Put r k root 0x201e64 5 (R r k 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201e64
    (mov_r64_r64_effect_step 0x201e61 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x201e61 0x48 0xe5 (by decide) rfl)
    h.dest.pc bytes201e61 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem op201e64 (o : Ordinary r) (h : Here r k root 0x201e64)
    (ptr : R r k 4 = sp) (c : Contains (M r k) sp w) :
    Popped r k root 0x201e65 sp 5 w :=
  pop o h.dest ptr c 0x5d (by unfold PopOpcode; decide) (by decide) bytes201e64

theorem op201e65 (o : Ordinary r) (h : Here r k root 0x201e65) :
    Keep r k root 0x208510 :=
  keep h.bank (jump32 o h.dest 0x66a6 bytes201e65 (by decide))

theorem op201f01 (o : Ordinary r) (h : Here r k root 0x201f01) :
    Put r k root 0x201f04 5 (R r k 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201f04
    (mov_r64_r64_effect_step 0x201f01 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x201f01 0x48 0xe5 (by decide) rfl)
    h.dest.pc bytes201f01 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem op201f05 (o : Ordinary r) (h : Here r k root 0x201f05)
    (pos : R r k 4 - 8 = a) (c : Cell (M r k) a) :
    Push r k root 0x201f06 a (R r k 0) :=
  pushed h.bank (push o h.dest pos c 0x50 (by unfold PushOpcode; decide) bytes201f05)

theorem op201f06 (o : Ordinary r) (h : Here r k root 0x201f06) :
    Keep r k root 0x201f10 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have ok : ∀ q ∈ [0x66,0x2e], NopPrefix q := by simp [NopPrefix]
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201f10
    (nop_m_effect_step 0x201f06 [0x66,0x2e] ok (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) rfl rfl)
    (nop_m_effect_exact 0x201f06 [0x66,0x2e] ok (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) rfl rfl)
    h.dest.pc bytes201f06 rfl rfl
  exact keep h.bank (Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl))

theorem op201f10 (o : Ordinary r) (h : Here r k root 0x201f10)
    (pos : R r k 4 - 8 = a) (c : Cell (M r k) a) :
    Push r k root 0x201e60 a 0x201f15 :=
  pushed h.bank (call o h.dest pos c 0xffffff4b bytes201f10 (by decide))

theorem op201f15 (o : Ordinary r) (h : Here r k root 0x201f15) :
    Cmp r k root 0x201f18 (decide ((R r k 0).setWidth 32 = 0xffffffff)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201f18
    (cmp_r32_imm8_effect_step 0x201f15 0xf8 0xff rfl rfl)
    (cmp_r32_imm8_effect_exact 0x201f15 0xf8 0xff rfl rfl)
    h.dest.pc bytes201f15 rfl rfl
  refine ⟨keep h.bank (Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)),?_⟩
  unfold Z
  rw [(Fetched.result edge o).next o]
  change cc t 4 = decide ((R r k 0).setWidth 32 = 0xffffffff)
  exact cmpBit (x := (R r k 0).setWidth 32) (y := 0xffffffff) e.flags

theorem op201f18 (o : Ordinary r) (h : Here r k root 0x201f18) :
    PreserveZ r k root 0x201f1b 3
      ((if !Z r k then (R r k 0).setWidth 32 else (R r k 3).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201f1b
    (cmov_r32_r32_effect_step 0x201f18 5 0xd8 rfl (!Z r k))
    (cmov_r32_r32_effect_exact 0x201f18 5 0xd8 rfl (!Z r k))
    ⟨h.dest.pc,neBit⟩ bytes201f18 rfl rfl
  refine ⟨put h.bank (Fetched.change edge o e.writes ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl
  · unfold Z
    rw [(Fetched.result edge o).next o]
    change cc t 4 = _
    rw [cc,cc,show flags t = flags (stage r k) from e.agrees.agree .flags (by simp) rfl]

theorem op201f1b (o : Ordinary r) (h : Here r k root 0x201f1b) (z : Bool) (hz : Z r k = z) :
    Keep r k root (if z then 0x201f10 else 0x201f1d) := by
  have step := cond8 o h.dest 4 0xf3 z hz bytes201f1b (by decide)
  cases z <;> exact keep h.bank step

theorem op201f1d (o : Ordinary r) (h : Here r k root 0x201f1d) :
    Put r k root 0x201f1f 0 (zext (R r k 3)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201f1f
    (mov_r32_r32_effect_step 0x201f1d 0xd8 rfl)
    (mov_r32_r32_effect_exact 0x201f1d 0xd8 rfl)
    h.dest.pc bytes201f1d rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op201f1f (o : Ordinary r) (h : Here r k root 0x201f1f) :
    Put r k root 0x201f23 4 (R r k 4 + 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x201f23
    (add_r64_imm8_effect_step 0x201f1f 0x48 0xc4 0x08 (by decide) rfl rfl)
    (add_r64_imm8_effect_exact 0x201f1f 0x48 0xc4 0x08 (by decide) rfl rfl)
    h.dest.pc bytes201f1f rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem op201f23 (o : Ordinary r) (h : Here r k root 0x201f23)
    (ptr : R r k 4 = sp) (c : Contains (M r k) sp w) :
    Popped r k root 0x201f24 sp 3 w :=
  pop o h.dest ptr c 0x5b (by unfold PopOpcode; decide) (by decide) bytes201f23

theorem op201f24 (o : Ordinary r) (h : Here r k root 0x201f24)
    (ptr : R r k 4 = sp) (c : Contains (M r k) sp w) :
    Popped r k root 0x201f25 sp 5 w :=
  pop o h.dest ptr c 0x5d (by unfold PopOpcode; decide) (by decide) bytes201f24

theorem op201f25 (o : Ordinary r) (h : Here r k root 0x201f25)
    (ptr : R r k 4 = sp) (c : Contains (M r k) sp ret) (low : ret.toNat < 2^32) :
    Put r k root ret 4 (sp + 8) :=
  returning o h ptr c low bytes201f25

theorem op201f49Fallthrough (o : Ordinary r) (h : Here r k root 0x201f49) (hz : Z r k = true) :
    Keep r k root 0x201f4b :=
  op201f49 o h true hz

theorem op201f4b (o : Ordinary r) (h : Here r k root 0x201f4b)
    (pos : R r k 4 - 8 = a) (c : Cell (M r k) a) :
    Push r k root 0x201f00 a 0x201f50 :=
  pushed h.bank (call o h.dest pos c 0xffffffb0 bytes201f4b (by decide))

end Sched
end JobChannel.HTTPS.Agent.Low
