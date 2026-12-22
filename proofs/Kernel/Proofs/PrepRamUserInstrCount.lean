import Kernel.Proofs.PrepRamUserInstrWrites
import Kernel.Proofs.UserInstrLive

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {a : Int} {s : BusCpu} {i : Fin 16}

theorem stride [inst : Bindings] (d : DecoderState inst i s) : Prelude.UnitStringStride inst := by
  obtain ⟨_,_,_,eq⟩ := d.platform
  rw [eq]
  intro σ t size count pos
  rfl

def count (a : Int) (x : Addr) : Int := Runtime.Unsigned (Runtime.BitSlice.get x 0 a)

theorem count_pos {x : Addr} (ne : (count a x == 0) = false) : 0 < count a x := by
  have nz := beq_eq_false_iff_ne.mp ne
  unfold count at nz ⊢
  rw [unsigned_eq] at nz ⊢
  omega

def decrement (a : Int) : Walk.Action Unit := do
  Write_RCX (size := a) (← Std.Bits.Subtract_int (n := a) (Runtime.BitSlice.get (← RCX) 0 a) 1)

def down (a : Int) (x : Addr) : Addr :=
  if a == 32 then (x.setWidth 32 - 1).setWidth 64 else x - 1

def Change.downCX (d : Change) (a : Int) : Change :=
  {d with regs := Vector.set d.regs (gprIndex 1) (down a d.regs[gprIndex 1])}

theorem subOne (s : BusCpu) (ha : AddressSize a) (x : Runtime.Bits a) :
    (liftM (Std.Bits.Subtract_int (n := a) x 1) : Walk.Action (Runtime.Bits a)).run s =
      (.ok (x - 1),s) := by
  rcases ha with rfl|rfl <;> rfl

theorem zero (s : BusCpu) (ha : AddressSize a) (x : Runtime.Bits a) :
    (liftM (Std.Bits.Is_Zero (size := a) x) : Walk.Action Bool).run s =
      (.ok (x == 0),s) := by
  rcases ha with rfl|rfl <;> rfl

theorem decrement_run (ha : AddressSize a) (s : BusCpu) :
    (decrement a).run s = (.ok (),rcx.write s (down a (rcx.read s))) := by
  unfold decrement
  rw [specM_bind_run _ _ (rcx_run s),specM_bind_run _ _ (subOne s ha _)]
  rcases ha with rfl | rfl
  · rw [bitSliceGet_zero (N := 32) (by decide) (by decide)]
    exact writeRCX32_run s _
  · rw [bitSlice_get_bits_self (w := 64)]
    exact writeRCX64_run s _

theorem downCX_apply (ha : AddressSize a) (d : Change) (z : BusCpu) :
    (decrement a).run (d.apply z) = (.ok (),(d.downCX a).apply z) := by
  rw [decrement_run ha]
  unfold rcx
  rw [Operand.write_reg64,Operand.read_reg64]
  rfl

def remaining (a : Int) (x : Addr) : Bool := !(Runtime.BitSlice.get x 0 a == 0)

def checkCount (a : Int) : Walk.Action Unit := do
  Repeat_String_Operation.assign
    (!(← Std.Bits.Is_Zero (size := a) (Runtime.BitSlice.get (← RCX) 0 a)))

def Change.checked (d : Change) (a : Int) : Change :=
  {d with again := remaining a d.regs[gprIndex 1]}

theorem checkCount_run (ha : AddressSize a) (d : Change) (z : BusCpu) :
    (checkCount a).run (d.apply z) = (.ok (),(d.checked a).apply z) := by
  unfold checkCount
  rw [specM_bind_run _ _ (rcx_run _),specM_bind_run _ _ (zero _ ha _)]
  unfold rcx
  rw [Operand.read_reg64]
  rfl

end Kernel.Proofs.Direct.UserInstr.Strings
