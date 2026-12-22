import Kernel.Proofs.Registers
import X86Proofs.Instructions.And.Operation
import X86Proofs.Instructions.Or.Operation

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

inductive ImmMode
  | legacy
  | rex (byte : UInt8)
  | wide (byte : UInt8)

def ImmMode.Valid : ImmMode → Prop
  | .legacy => True
  | .rex r => RexNoWPrefix r.toBitVec
  | .wide r => RexWPrefix r.toBitVec

instance validImmMode (mode : ImmMode) : Decidable mode.Valid := by
  cases mode <;> simp only [ImmMode.Valid,RexNoWPrefix,RexWPrefix] <;> infer_instance

def ImmMode.width : ImmMode → Nat
  | .legacy | .rex _ => 32
  | .wide _ => 64

def ImmMode.code (mode : ImmMode) (bs : List UInt8) : List UInt8 :=
  match mode with
  | .legacy => bs
  | .rex r | .wide r => r :: bs

def ImmMode.rm (mode : ImmMode) (m : UInt8) : BitVec 5 :=
  match mode with
  | .legacy => gprNumber 0 0 (modrmRm m)
  | .rex r | .wide r => rmReg r m

def ImmMode.reg (mode : ImmMode) (m : UInt8) : BitVec 5 :=
  match mode with
  | .legacy => gprNumber 0 0 (modrmReg m)
  | .rex r | .wide r => srcReg r m

def ImmMode.word (mode : ImmMode) (v : Addr) : BitVec mode.width :=
  match mode with
  | .legacy => v.setWidth 32
  | .rex _ => v.setWidth 32
  | .wide _ => v

inductive ImmOp
  | add | bor | band | sub | bxor | cmp

def ImmOp.ext : ImmOp → BitVec 3
  | .add => 0
  | .bor => 1
  | .band => 4
  | .sub => 5
  | .bxor => 6
  | .cmp => 7

def immGroup {n : Nat} (opcode : UInt8) (op : ImmOp)
    (mode : ImmMode) (m : UInt8) (v : BitVec n) : Form :=
  let bs := mode.code (opcode :: m :: immBytes n v)
  let r := mode.rm m
  let read := fun x : View => mode.word (x.reg r)
  let y := v.signExtend mode.width
  match op with
  | .add => alu bs r 0 fun x _ => addSpec (read x) y
  | .bor => alu bs r 1 fun x q => orSpec (oracleBit q) (read x) y
  | .band => alu bs r 1 fun x q => andSpec (oracleBit q) (read x) y
  | .sub => alu bs r 0 fun x _ => subSpec (read x) y
  | .bxor => alu bs r 1 fun x q => xorSpec (oracleBit q) (read x) y
  | .cmp => flagOp bs 0 fun x _ => cmpSpec (read x) y

def imm81 (op : ImmOp) (mode : ImmMode) (m : UInt8) (v : BitVec 32) : Form :=
  immGroup 0x81 op mode m v

def imm83 (op : ImmOp) (mode : ImmMode) (m : UInt8) (v : BitVec 8) : Form :=
  immGroup 0x83 op mode m v

theorem immGroup_local {n} (opcode : UInt8) (op : ImmOp)
    (mode : ImmMode) (m : UInt8) (v : BitVec n) :
    Local (immGroup opcode op mode m v) := by
  cases op <;> exact local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem imm81_local (op mode m v) : Local (imm81 op mode m v) :=
  immGroup_local _ _ _ _ _

theorem imm83_local (op mode m v) : Local (imm83 op mode m v) :=
  immGroup_local _ _ _ _ _

end Kernel.Proofs.Direct.Form
