import Harness.Proofs.PipeWriteCapacity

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
variable {u l : Nat} {w : Word} {mem mem' : Ram}
variable {d : Harness.Pipe} {wr : Bool} {entry depth : Nat} {ret : Word}
variable {addr asked : Word}

theorem parkWordCode : Slice 0x2027d2 [0x48,0xb8,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x40] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem parkWord (o : Ordinary r) (h : Reached r k root 0x2027d2) :
    Changed r k root 0x2027dc 0 0x4000000000000000 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2027dc
    (mov_r64_imm64_effect_step 0x2027d2 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0x4000000000000000)
    (mov_r64_imm64_effect_exact 0x2027d2 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0x4000000000000000)
    h.pc parkWordCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem peerLostCode : Slice 0x202849 [0x48,0xc7,0xc0,0xe0,0xff,0xff,0xff] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem peerLost (o : Ordinary r) (h : Reached r k root 0x202849) :
    Changed r k root 0x202850 0 0xffffffffffffffe0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202850
    (mov_r64_imm32_effect_step 0x202849 0x48 0xc0 (by decide) rfl rfl 0xffffffe0)
    (mov_r64_imm32_effect_exact 0x202849 0x48 0xc0 (by decide) rfl rfl 0xffffffe0)
    h.pc peerLostCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem setStatusCode : Slice 0x20270e [0x0f,0x95,0xc0] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem setStatus (o : Ordinary r) (h : Reached r k root 0x20270e) :
    Changed r k root 0x202711 0 (mergeGPR 8 (if cc (stage r k) 5 then 1 else 0) (reg (stage r k) 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202711
    (setcc_r8_effect_step 0x20270e 5 0xc0 rfl (by decide) (cc (stage r k) 5))
    (setcc_r8_effect_exact 0x20270e 5 0xc0 rfl (by decide) (cc (stage r k) 5))
    ⟨h.pc,rfl⟩ setStatusCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem scaleCode : Slice 0x202711 [0x48,0xc1,0xe0,0x3e] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem scale (o : Ordinary r) (h : Reached r k root 0x202711) :
    Changed r k root 0x202715 0 (reg (stage r k) 0 <<< 62) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202715
    (shl_r64_imm8_effect_step 0x202711 0x48 0xe0 0x3e (by decide) rfl rfl)
    (shl_r64_imm8_effect_exact 0x202711 0x48 0xe0 0x3e (by decide) rfl rfl)
    h.pc scaleCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

def parked : Word := 0x4000000000000000
def broken : Word := 0xffffffffffffffe0

structure Restored (r : KernelRun) (k l : Nat) (root ret v : Word) : Prop where
  dest : Reached r l root ret
  ptr : reg (stage r l) 4 = reg (stage r k) 4 + 8
  answer : reg (stage r l) 0 = v
  saved : ∀ j, callee j → j ≠ 4 → reg (stage r l) j = reg (stage r k) j

theorem Unwound.restored {w : Word} (a : Unwound r k l u root ret w) : Restored r k u root ret w :=
  ⟨a.dest,a.ptr,a.answer,a.saved⟩

structure Quiet (r : KernelRun) (k l : Nat) (root ret v : Word) : Prop
    extends Restored r k l root ret v where
  over : Over r k l
  high : Held r k l

theorem Path.readExit (h : Path r k l root 0x202686 ret d false) (o : Ordinary r) :
    Quiet r k (l+8) root ret (reg (stage r l) 0) := by
  have a := h.stack.read o h.dest
  exact ⟨a.restored,h.over.trans (.plain a.steps),a.steps.high.trans h.high⟩

theorem Path.writeExit (h : Path r k l root 0x2028b9 ret d true) (o : Ordinary r) :
    Quiet r k (l+4) root ret (reg (stage r l) 0) := by
  have a := h.stack.write o h.dest
  exact ⟨a.restored,h.over.trans (.plain a.steps),a.steps.high.trans h.high⟩

theorem Path.answerOnly (h : Path r k l root p ret d wr)
    (a : Changed r l root x 0 w) (b : Retained r (l+1) root q) :
    Path r k (l+2) root q ret d wr ∧ reg (stage r (l+2)) 0 = w :=
  ⟨h.step (a.still.trans b.still) b.dest ((b.regs 4).trans (a.other 4 (by decide)))
    (fun _ j hj => (b.regs j).trans (a.other j (upper_regs j hj).1)),(b.regs 0).trans a.val⟩

theorem Path.readZero (s : Path r k l root 0x202700 ret d false) (o : Ordinary r) :
    Quiet r k (l+10) root ret 0 := by
  have a := clearResult o s.dest (by constructor; decide; decide; kernel_rfl)
  have b : Retained r (l+1) root 0x202686 := jump8 o a.dest 0x82 (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨p,v⟩ := s.answerOnly a b
  have done := p.readExit o
  rw [v,BitVec.xor_self] at done
  exact done

theorem Path.writeZero (s : Path r k l root 0x202852 ret d true) (o : Ordinary r) :
    Quiet r k (l+6) root ret 0 := by
  have a := clearResult o s.dest (by constructor; decide; decide; kernel_rfl)
  have b : Retained r (l+1) root 0x2028b9 := jump8 o a.dest 0x63 (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨p,v⟩ := s.answerOnly a b
  have done := p.writeExit o
  rw [v,BitVec.xor_self] at done
  exact done

theorem Path.noReader (s : Path r k l root 0x202849 ret d true) (o : Ordinary r) :
    Quiet r k (l+6) root ret broken := by
  have a := peerLost o s.dest
  have b : Retained r (l+1) root 0x2028b9 := jump8 o a.dest 0x67 (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨p,v⟩ := s.answerOnly a b
  have done := p.writeExit o
  rw [v] at done
  exact done

theorem Path.noRoom (s : Path r k l root 0x2027d2 ret d true) (o : Ordinary r) :
    Quiet r k (l+6) root ret parked := by
  have a := parkWord o s.dest
  have b : Retained r (l+1) root 0x2028b9 := jump32 o a.dest 0xd8 (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨p,v⟩ := s.answerOnly a b
  have done := p.writeExit o
  rw [v] at done
  exact done

end JobChannel.HTTPS.Agent.Low
