import Kernel.Proofs.Loop
import X86Proofs.Instructions.Mov.Generated.R8.Step

namespace Kernel.Proofs.Direct.UserCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

irq_rule X86Proofs.mov_r8_r8_step

def moveByte (bytes : List UInt8) (dst src : BitVec 5) : Form where
  bytes := bytes
  book := record bytes.length .pure (fun _ => false)
  guard := noGuard
  eval x _ := ⟨x.pc+bump bytes.length,
    x.put dst (mergeGPR 8 ((x.reg src).setWidth 8) (x.reg dst)), x.flags, .none⟩

def mov8 (m : UInt8) :=
  moveByte [0x88,m] (gprNumber 0 0 (modrmRm m)) (gprNumber 0 0 (modrmReg m))

def mov8X (rex m : UInt8) :=
  moveByte [rex,0x88,m] (rmReg rex m) (srcReg rex m)

theorem mov8_ok (m : UInt8) (hm : modrmMod m = 3)
    (hs : (gprNumber 0 0 (modrmReg m)).toNat < 4)
    (hd : (gprNumber 0 0 (modrmRm m)).toNat < 4) : Verified (mov8 m) := by
  intro inst _ _ s h _ hc _
  have step := IRQ.Library.X86Proofs.mov_r8_r8_step s h.armed [] (by simp) (by decide)
    rfl rfl m hm (.inr hs) (.inr hd) (encodedAt h hc) hc.low
  exact ⟨trivial,_,step,rfl,rfl,advancePC h.armed.ready _,rfl,rfl,rfl,.same⟩

theorem mov8X_ok (rex m : UInt8) (hr : RexPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (mov8X rex m) := by
  intro inst _ _ s h _ hc _
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr
  have step := IRQ.Library.X86Proofs.mov_r8_r8_step s h.armed [rex]
    (by simpa using hr.scanPrefix) (by simp) (by rw [sc]; rfl) (by rw [sc]; rfl)
    m hm (by rw [sc]; exact .inl rfl) (by rw [sc]; exact .inl rfl) (encodedAt h hc) hc.low
  simp only [sc] at step
  exact ⟨trivial,_,step,rfl,rfl,advancePC h.armed.ready _,rfl,rfl,rfl,.same⟩

theorem ip207d67 : Site 0x207d67 (mov8 0xc8) :=
  ⟨mov8_ok _ rfl (by decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip207e40 : Site 0x207e40 (mov8X 0x41 0xc8) :=
  ⟨mov8X_ok _ _ (by unfold RexPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207d69 : Site 0x207d69 (Form.lea 0x48 1 (.abs (some 0) 1 5)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207d71 : Site 0x207d71 (Form.imm64 0x49 0xb8 0xffffffff00000000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207d7b : Site 0x207d7b (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207d7d : Site 0x207d7d (Form.nop [] (.base 0 .none)) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207e43 : Site 0x207e43 (Form.lea 0x4a 1 (.abs (some 8) 1 0x85)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207e4b : Site 0x207e4b (Form.imm64 0x49 0xb8 0xfffffffe00000000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207e55 : Site 0x207e55 (Form.nop [0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

def mask (huge wr : Bool) : Addr :=
  if huge then (if wr then 0x87 else 0x85) else (if wr then 7 else 5)

structure Ready (huge wr : Bool) (x y : View) : Prop where
  pc : y.pc = if huge then 0x207e60 else 0x207d80
  result : y.regs[0] = if huge then x.regs[0] else 0
  bits : y.regs[1] = mask huge wr
  delta : y.regs[8] = if huge then 0xfffffffe00000000 else 0xffffffff00000000
  keep : KeepsRegs [0,1,8] x.regs y.regs
  mem : y.ram = x.ram

variable {x : View} {wr : Bool}

theorem smallMask (pc : x.pc = 0x207d67) (zero : x.regs[0] = 0)
    (cl : x.regs[1].setWidth 8 = if wr then 1 else 0) :
    Cert 5 x (Ready false wr x) := by
  apply Cert.atPc pc
  reg_step ip207d67 with [mov8,moveByte,bump,zero,cl]
  reg_step ip207d69 with [cl]
  reg_step ip207d71 with [cl]
  direct_step ip207d7b
  direct_step ip207d7d
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp [Form.xor_self]
  · simp
    cases wr <;> decide
  · simp
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,c⟩ := keep
    simp [Ne.symm a,Ne.symm b,Ne.symm c]

theorem hugeMask (pc : x.pc = 0x207e40) (zero : x.regs[8] = 0)
    (cl : x.regs[1].setWidth 8 = if wr then 1 else 0) :
    Cert 4 x (Ready true wr x) := by
  apply Cert.atPc pc
  reg_step ip207e40 with [mov8X,moveByte,bump,zero,cl]
  reg_step ip207e43 with [cl]
  reg_step ip207e4b with [cl]
  direct_step ip207e55
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp
  · simp
    cases wr <;> decide
  · simp
  · intro j hj keep
    simp at keep
    obtain ⟨_,b,c⟩ := keep
    simp [Ne.symm b,Ne.symm c]

end Kernel.Proofs.Direct.UserCopy
