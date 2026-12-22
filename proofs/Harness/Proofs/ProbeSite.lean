import Harness.Proofs.PipeDescriptorBranches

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

theorem checkProcCode : Slice 0x2025d5 [0x49,0x89,0xff] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem checkProc (o : Ordinary r) (h : Reached r k root 0x2025d5) :
    Changed r k root 0x2025d8 15 (reg (stage r k) 7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2025d8
    (mov_r64_r64_effect_step 0x2025d5 0x49 0xff (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2025d5 0x49 0xff (by decide) rfl)
    h.pc checkProcCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem checkBufferCode : Slice 0x2025d8 [0x49,0x89,0xd6] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem checkBuffer (o : Ordinary r) (h : Reached r k root 0x2025d8) :
    Changed r k root 0x2025db 14 (reg (stage r k) 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2025db
    (mov_r64_r64_effect_step 0x2025d8 0x49 0xd6 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2025d8 0x49 0xd6 (by decide) rfl)
    h.pc checkBufferCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem checkVACode : Slice 0x2025db [0x48,0x89,0xd6] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem checkVA (o : Ordinary r) (h : Reached r k root 0x2025db) :
    Changed r k root 0x2025de 6 (reg (stage r k) 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2025de
    (mov_r64_r64_effect_step 0x2025db 0x48 0xd6 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2025db 0x48 0xd6 (by decide) rfl)
    h.pc checkVACode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem checkLenCode : Slice 0x2025de [0x48,0x89,0xda] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem checkLen (o : Ordinary r) (h : Reached r k root 0x2025de) :
    Changed r k root 0x2025e1 2 (reg (stage r k) 3) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2025e1
    (mov_r64_r64_effect_step 0x2025de 0x48 0xda (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2025de 0x48 0xda (by decide) rfl)
    h.pc checkLenCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem checkModeCode : Slice 0x2025e1 [0xb9,0x01,0x00,0x00,0x00] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem checkMode (o : Ordinary r) (h : Reached r k root 0x2025e1) :
    Changed r k root 0x2025e6 1 0x00000001 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2025e6
    (mov_r32_imm32_effect_step 0x2025e1 0xb9 (by unfold MovImmOpcode; decide) 0x00000001)
    (mov_r32_imm32_effect_exact 0x2025e1 0xb9 (by unfold MovImmOpcode; decide) 0x00000001)
    h.pc checkModeCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem checkRetCode : Slice 0x2025eb [0x48,0x89,0xc1] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem checkRet (o : Ordinary r) (h : Reached r k root 0x2025eb) :
    Changed r k root 0x2025ee 1 (reg (stage r k) 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2025ee
    (mov_r64_r64_effect_step 0x2025eb 0x48 0xc1 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2025eb 0x48 0xc1 (by decide) rfl)
    h.pc checkRetCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem checkFaultCode : Slice 0x2025ee [0x48,0xc7,0xc0,0xf2,0xff,0xff,0xff] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem checkFault (o : Ordinary r) (h : Reached r k root 0x2025ee) :
    Changed r k root 0x2025f5 0 0xfffffffffffffff2 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2025f5
    (mov_r64_imm32_effect_step 0x2025ee 0x48 0xc0 (by decide) rfl rfl 0xfffffff2)
    (mov_r64_imm32_effect_exact 0x2025ee 0x48 0xc0 (by decide) rfl rfl 0xfffffff2)
    h.pc checkFaultCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

def checkTarget (v : Word) : Word := if decide (v ≠ 0) then 0x202686 else 0x2025fe

theorem checkResume (o : Ordinary r) (h : Reached r k root 0x2025eb) :
    Resumed r k (k+4) root (checkTarget (reg (stage r k) 0)) := by
  have a := checkRet o h
  have b := checkFault o a.dest
  obtain ⟨c,flag⟩ := isEmpty1 o b.dest (by constructor; decide; decide; kernel_rfl)
  have neg : cc (stage r (k+3)) 5 = decide (reg (stage r k) 0 ≠ 0) := by
    rw [cc,condHolds_5,←condHolds_4,←cc,flag,b.other 1 (by decide),a.val]
    simp
  have e := cond32 o c.dest 5 0x88 _ neg (by constructor; decide; decide; kernel_rfl) (by decide)
  refine ⟨((a.still.trans b.still).trans c.still).trans e.still,?_,?_,
    (e.regs 0).trans ((c.regs 0).trans b.val)⟩
  · exact e.dest
  · intro j hc
    have ne : j ≠ 0 := by rintro rfl; exact (by decide : ¬callee 0) hc
    have one : j ≠ 1 := by rintro rfl; exact (by decide : ¬callee 1) hc
    exact (e.regs j).trans ((c.regs j).trans ((b.other j ne).trans (a.other j one)))

end JobChannel.HTTPS.Agent.Low
