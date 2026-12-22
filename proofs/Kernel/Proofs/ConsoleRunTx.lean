import Kernel.Proofs.ConsoleRunWait
import Kernel.Proofs.PrepCopyLoop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Tx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a44e : Site 0x20a44e (Form.read8 0 (.sib 5 (some 3) 0 (.d32 0xfffffec0))) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.read8_local _ _,by decide +kernel,by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a45a : Site 0x20a45a (Form.inc64 0x48 0xc3) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a45d : Site 0x20a45d (Form.cmp64 0x49 0xdc) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a460 : Site 0x20a460 (Form.jcc 5 0xde) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

def atByte (i : Nat) : Addr := 0x123fd40 + bump i

def Buffer (i : Nat) (bytes : List UInt8) (m : Ram) : Prop :=
  i + bytes.length ≤ 280 ∧
    ∀ j, ∀ h : j < bytes.length, memLoad m (atByte (i+j)) 8 = bytes[j].toBitVec

variable {x : View} {i n : Nat} {ch : UInt8} {bytes : List UInt8} {m r : Ram}
  {w : InitialWorld}

omit [Kernel.Proofs.NetworkConfig] in
theorem area : Inside Inputs 0x123fd40 280 := by direct_guard []

omit [Kernel.Proofs.NetworkConfig] in
theorem Buffer.head (h : Buffer i (ch :: bytes) m) :
    memLoad m (atByte i) 8 = ch.toBitVec :=
  h.2 0 (by simp)

omit [Kernel.Proofs.NetworkConfig] in
theorem Buffer.tail (h : Buffer i (ch :: bytes) m) : Buffer (i+1) bytes m := by
  obtain ⟨size,read⟩ := h
  simp only [List.length_cons] at size
  refine ⟨by omega,?_⟩
  intro j hj
  rw [show i+1+j = i+(j+1) by omega]
  exact read (j+1) (by simpa using hj)

def Retained (w : InitialWorld) (p : Addr) := Wait.Outside w p ∧ ¬ UartMemory p

omit [Kernel.Proofs.NetworkConfig] in
theorem buffer_retained (hw : valid w) {p : Addr} (h : Window 0x123fd40 280 p) :
    Retained w p := by
  have hp : Inputs p := area.2.2 p h.1 h.2
  refine ⟨⟨Inputs.stable hw hp,?_⟩,?_⟩
  · unfold Window at *
    omega
  · change ¬ (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000)
    unfold Window at h
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Buffer.frame (h : Buffer i bytes m) (hw : valid w) (fr : Frame (Retained w) m r) :
    Buffer i bytes r := by
  refine ⟨h.1,?_⟩
  intro j hj
  have inside : Inside (Retained w) 0x123fd40 280 :=
    ⟨by decide,by decide,fun p lo hi => buffer_retained hw ⟨lo,hi⟩⟩
  exact (fr.load (n := 8) (inside.sub (i+j) 1 (by have := h.1; omega))).trans (h.2 j hj)

omit [Kernel.Proofs.NetworkConfig] in
theorem address (base : x.regs[5] = 0x123fe80) (index : x.regs[3] = bump i) :
    x.ea (.sib 5 (some 3) 0 (.d32 0xfffffec0)) 8 = atByte i := by
  change x.regs[5] + (x.regs[3] <<< (0 : Nat)) + 0xfffffffffffffec0#64 = _
  have noShift : (bump i <<< (0 : Nat)) = bump i := by simp
  rw [base,index,noShift,BitVec.add_assoc,BitVec.add_comm (bump i),
    ← BitVec.add_assoc]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem load (pc : x.pc = 0x20a44e) (base : x.regs[5] = 0x123fe80)
    (index : x.regs[3] = bump i) (buf : Buffer i (ch::bytes) x.ram) :
    NicExec.GuardCert 1 x (fun y => y.pc = 0x20a456 ∧ y.regs[0].setWidth 8 = ch.toBitVec ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  have eq := address base index
  refine .issue ip20a44e pc ?_ (fun _ => .nil) (fun _ => ?_)
  · change Inside Inputs (x.ea (.sib 5 (some 3) 0 (.d32 0xfffffec0)) 8) 1
    rw [eq]
    have size := buf.1
    rw [List.length_cons] at size
    exact area.sub i 1 (by omega)
  change NicExec.GuardCert 0 ⟨x.pc + 8,Vector.set x.regs 0
    ((memLoad x.ram (x.ea (.sib 5 (some 3) 0 (.d32 0xfffffec0)) 8) 8).setWidth 64),
    x.flags,x.ram⟩ _
  rw [eq,buf.head,pc]
  refine .done ⟨rfl,by simp,?_,rfl⟩
  intro j hj ne
  simp at ne
  simp [Ne.symm ne]

omit [Kernel.Proofs.NetworkConfig] in
theorem advance (pc : x.pc = 0x20a45a) (index : x.regs[3] = bump i)
    (len : x.regs[12] = bump n) (lt : i < n) (hi : n ≤ 280) :
    NicExec.GuardCert 3 x (fun y => y.pc = (if i+1 = n then 0x20a462 else 0x20a440) ∧
      y.regs[3] = bump (i+1) ∧ KeepsRegs [3] x.regs y.regs ∧ y.ram = x.ram) := by
  apply NicExec.GuardCert.atPc pc
  guard_step ip20a45a with [index,bump_next]
  guard_step ip20a45d with [Form.cmp64,len,index,bump_next]
  console_jcc ip20a460 to 0x20a440 else 0x20a462
  refine .done ⟨?_,?_,?_,rfl⟩
  · exact PrepCopy.forward_branch _ _ lt (by omega)
  · simp
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne]

end Kernel.Proofs.Direct.Console.Tx
