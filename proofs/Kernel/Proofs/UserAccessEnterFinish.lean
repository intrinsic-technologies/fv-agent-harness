import Kernel.Proofs.UserAccessEnterAccess

namespace Kernel.Proofs.Direct.UserAccess.Enter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open UserInstr.Prefix (SM Variant)
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option pp.maxSteps 350

variable [inst : Bindings] {s : BusCpu} {i : Fin 16} {n : Nat}

def setFrame (n : Nat) (frame sp : Runtime.Bits 64) : SM Unit := do
  Write_RBP (size := n) frame[0 +: n]
  if (← In_64Bit_Mode) then
    Write_RSP (size := 64) sp
  else
    Write_RSP (size := 64) sp[0 +: 64]

theorem Ready.setFrame (h : Ready inst i s) (size : StackSize n) (frame sp : Runtime.Bits 64) :
    StackRun i s (Enter.setFrame n frame sp) := by
  let v : BitVec n := Runtime.BitSlice.get frame 0 n
  let bp := (Operand.reg 5 : Operand n).write s v
  let regs := ((Operand.reg 4 : Operand 64).write bp sp).GPR
  refine ⟨.ok (),regs,s.oracle,[],[],by simp [Confined],fun _ eq => by contradiction,?_⟩
  intro z hz
  have mode := h.mode hz
  have md : In64BitMode ((Operand.reg 5 : Operand n).write z v) :=
    mode.of_cs_lma_eq rfl rfl
  unfold Enter.setFrame
  spec_bind_with (writeFrame z v size)
  spec_bind_with md
  simp only [↓reduceIte]
  refine (writeRSP64_run _ sp).trans ?_
  obtain ⟨_,_,_,_,rfl⟩ := hz
  rfl

def finish (n : Nat) (frame sp : Runtime.Bits 64) (alloc : BitVec 16) : SM Unit := do
  let space ← Std.Bits.Zero_Extend (source_size := 16) alloc 64
  let ptr := sp - space
  Check_Logical_Address_Is_Writable (← get).SS
    (← Std.Bits.Zero_Extend (source_size := 64) ptr[0 +: 64] 64) n .Normal_Alignment
  setFrame n frame ptr

theorem Ready.finish (h : Ready inst i s) (size : StackSize n) (frame sp : Runtime.Bits 64)
    (alloc : BitVec 16) : StackRun i s (Enter.finish n frame sp alloc) := by
  unfold Enter.finish
  rw [stdZeroExtend_eq_pure (n := 16) (target := 64) _ (by decide),pure_bind]
  let ptr := sp - (alloc.setWidth (64 : Int).toNat : Runtime.Bits 64)
  refine stackGet ?_ (by rintro _ ⟨_,_,_,_,rfl⟩; rfl)
  simp only [bitSlice_get_bits_self]
  refine stackStep ptr (fun z _ => zeroExtend_full_run z ptr) ?_
  refine Pass.finish h (h.probe size ptr) ?_
  exact fun _ _ ht => ht.setFrame size frame ptr

end Kernel.Proofs.Direct.UserAccess.Enter
