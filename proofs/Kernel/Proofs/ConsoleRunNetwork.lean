import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.ConsoleRunRom
import Kernel.Proofs.ConsoleRunPiece
import Kernel.Proofs.StoreSmall

namespace Kernel.Proofs.Direct.Console.Report
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip20a205 : Site 0x20a205 (Form.storeImm8 0x41 (.base 14 .none) 0x20) :=
  ⟨Form.storeImm8_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.storeImm8_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a2c5 : Site 0x20a2c5 (Form.storeImm8 0x41 (.base 14 .none) 0x20) :=
  ⟨Form.storeImm8_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.storeImm8_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a30d : Site 0x20a30d (Form.storeImm8 0x41 (.base 14 (.d8 0xec)) 0x3a) :=
  ⟨Form.storeImm8_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.storeImm8_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a20f : Site 0x20a20f (Form.add8 0x49 0xc6 5) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.add8_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a2cf : Site 0x20a2cf (Form.add8 0x49 0xc6 21) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.add8_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a213 : Site 0x20a213 (Form.imm32 0xb9 28) :=
  ⟨Form.imm32_ok _ _ (by decide),
    Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a2d3 : Site 0x20a2d3 (Form.imm32 0xb9 28) :=
  ⟨Form.imm32_ok _ _ (by decide),
    Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a319 : Site 0x20a319 (Form.imm32 0xb9 12) :=
  ⟨Form.imm32_ok _ _ (by decide),
    Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a218 : Site 0x20a218 (Form.nop [] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.nop_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a2d8 : Site 0x20a2d8 (Form.nop [] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.nop_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a31e : Site 0x20a31e (Form.nop2) :=
  ⟨Form.nop2_ok,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

structure NumberArgs (pc : Addr) (off : Nat) (sep : UInt8) (ptr : Nat)
    (v : Nat) (shift : Addr) (x y : View) : Prop where
  pcEq : y.pc = pc
  atPtr : y.regs[14] = Tx.atByte ptr
  ax : (y.regs[0].setWidth 32).toNat = v
  cx : y.regs[1] = shift
  keep : KeepsRegs [0,1,14] x.regs y.regs
  piece : Piece off [sep] x.ram y.ram

theorem localArgs [Kernel.Proofs.NetworkConfig] {x : View} (im : Immutable x.ram) (pc : x.pc = 0x20a205) (ptr : x.regs[14] = Tx.atByte 143) :
    NicExec.GuardCert 5 x (NumberArgs 0x20a220 143 0x20 148 Kernel.Proofs.selectedDestination.localIp.toNat 28 x) := by
  apply NicExec.GuardCert.atPc pc
  guard_step ip20a205 with [Form.storeImm8,ptr,Tx.atByte,bump]
  · direct_guard [ptr,Tx.atByte,bump]
  refine .issue ip20a209 rfl ?_ (fun _ => .nil) (fun _ => ?_)
  · change Inside Inputs 0x20c3cc 4
    direct_bounds
  change NicExec.GuardCert 3
    ⟨0x20a20f,x.put 0 ((memLoad (memStore x.ram (Tx.atByte 143) 0x20#8) 0x20c3cc 32).setWidth 64),
      x.flags,memStore x.ram (Tx.atByte 143) 0x20#8⟩ _
  rw [read_past x.ram (Tx.atByte 143) 0x20#8 0x20c3cc 32 (by decide +kernel),
    (localAddress.bytes im).ram rfl]
  direct_regs [Tx.atByte,bump]
  guard_step ip20a20f with [ptr,Tx.atByte,bump]
  console_read ip20a213
  console_read ip20a218
  refine .done ⟨rfl,?_,?_,?_,?_,Piece.single _ _ (by decide)⟩
  · simp <;> rfl
  · simp <;> rfl
  · simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)

theorem peerArgs [Kernel.Proofs.NetworkConfig] {x : View} (im : Immutable x.ram) (pc : x.pc = 0x20a2c5) (ptr : x.regs[14] = Tx.atByte 168) :
    NicExec.GuardCert 5 x (NumberArgs 0x20a2e0 168 0x20 189 Kernel.Proofs.selectedDestination.peerIp.toNat 28 x) := by
  apply NicExec.GuardCert.atPc pc
  guard_step ip20a2c5 with [Form.storeImm8,ptr,Tx.atByte,bump]
  · direct_guard [ptr,Tx.atByte,bump]
  refine .issue ip20a2c9 rfl ?_ (fun _ => .nil) (fun _ => ?_)
  · change Inside Inputs 0x20c3d0 4
    direct_bounds
  change NicExec.GuardCert 3
    ⟨0x20a2cf,x.put 0 ((memLoad (memStore x.ram (Tx.atByte 168) 0x20#8) 0x20c3d0 32).setWidth 64),
      x.flags,memStore x.ram (Tx.atByte 168) 0x20#8⟩ _
  rw [read_past x.ram (Tx.atByte 168) 0x20#8 0x20c3d0 32 (by decide +kernel),
    (peerAddress.bytes im).ram rfl]
  direct_regs [Tx.atByte,bump]
  guard_step ip20a2cf with [ptr,Tx.atByte,bump]
  console_read ip20a2d3
  console_read ip20a2d8
  refine .done ⟨rfl,?_,?_,?_,?_,Piece.single _ _ (by decide)⟩
  · simp <;> rfl
  · simp <;> rfl
  · simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)

theorem portArgs [Kernel.Proofs.NetworkConfig] {x : View} (im : Immutable x.ram) (pc : x.pc = 0x20a30d) (ptr : x.regs[14] = Tx.atByte 197) :
    NicExec.GuardCert 4 x (NumberArgs 0x20a320 177 0x3a 197 Kernel.Proofs.selectedDestination.peerPort.toNat 12 x) := by
  apply NicExec.GuardCert.atPc pc
  guard_step ip20a30d with [Form.storeImm8,ptr,Tx.atByte,bump]
  · direct_guard [ptr,Tx.atByte,bump]
  refine .issue ip20a312 rfl ?_ (fun _ => .nil) (fun _ => ?_)
  · change Inside Inputs 0x20c3d4 2
    direct_bounds
  change NicExec.GuardCert 2
    ⟨0x20a319,x.put 0 ((memLoad (memStore x.ram (Tx.atByte 177) 0x3a#8) 0x20c3d4 16).setWidth 64),
      x.flags,memStore x.ram (Tx.atByte 177) 0x3a#8⟩ _
  rw [read_past x.ram (Tx.atByte 177) 0x3a#8 0x20c3d4 16 (by decide +kernel),
    (peerPort.bytes im).ram rfl]
  direct_regs [Tx.atByte,bump]
  console_read ip20a319
  guard_step ip20a31e with [Form.nop2]
  refine .done ⟨rfl,?_,?_,?_,?_,Piece.single _ _ (by decide)⟩
  · simp [ptr]
  · simp <;> rfl
  · simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)

end Kernel.Proofs.Direct.Console.Report
