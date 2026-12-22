import Kernel.Proofs.PrepRamUserInstrFrame
import X86Proofs.Program.ReadWrite.String

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def AddressSize (a : Int) : Prop := a = 32 ∨ a = 64

def Size (n : Nat) : Prop := n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64

variable {a : Int} {n : Nat}

theorem Size.width (w : Size n) : Width n := by
  unfold Size at w
  unfold Width
  omega

theorem AddressSize.valid (ha : AddressSize a) : (a == 16 || a == 32 || a == 64) = true := by
  rcases ha with rfl | rfl <;> rfl

theorem AddressSize.le (h : AddressSize a) : decide (a ≤ 64) = true := by
  rcases h with rfl | rfl <;> decide

theorem AddressSize.ge (h : AddressSize a) : decide (0 ≤ a) = true := by
  rcases h with rfl | rfl <;> decide

theorem Size.valid (w : Size n) :
    ((n : Int) == 8 || (n : Int) == 16 || (n : Int) == 32 || (n : Int) == 64) = true := by
  rcases w with rfl | rfl | rfl | rfl <;> rfl

def offset (a : Int) (x : Addr) : Addr :=
  if a == 32 then (x.setWidth 32).setWidth 64 else x

def bump (a : Int) (x : Addr) (k : Int) : Addr :=
  if a == 32 then (x.setWidth 32 + BitVec.ofInt 32 k).setWidth 64 else x + BitVec.ofInt 64 k

def delta (f : Addr) (n : Nat) : Int :=
  if f.extractLsb' 10 1 == 0 then ↑(n/8 : Nat) else -↑(n/8 : Nat)

def addDI (a : Int) (k : Int) : Walk.Action Unit := do
  Write_RDI (size := a) (← Std.Bits.Add_int (n := a) (Runtime.BitSlice.get (← RDI) 0 a) k)

def addSI (a : Int) (k : Int) : Walk.Action Unit := do
  Write_RSI (size := a) (← Std.Bits.Add_int (n := a) (Runtime.BitSlice.get (← RSI) 0 a) k)

def stepDI (s : BusCpu) (a : Int) (k : Int) : BusCpu :=
  rdi.write s (bump a (rdi.read s) k)

def stepSI (s : BusCpu) (a : Int) (k : Int) : BusCpu :=
  rsi.write s (bump a (rsi.read s) k)

def directed (k : Int) (next : Int → Walk.Action Unit) : Walk.Action Unit := do
  if (← RFLAGS.DF) == 0b0 then next k else next (-k)

theorem directed_run (s : BusCpu) (n : Nat) (next : Int → Walk.Action Unit) :
    (directed ↑(n/8 : Nat) next).run s = (next (delta s.RFLAGS n)).run s := by
  unfold directed delta
  rw [specM_bind_run _ _ (show (RFLAGS.DF : Walk.Action (BitVec 1)).run s =
    (.ok (s.RFLAGS.extractLsb' 10 1),s) from rfl)]
  split <;> rfl

theorem extend_run (s : BusCpu) (ha : AddressSize a) (x : Addr) :
    (Std.Bits.Zero_Extend (source_size := a) (Runtime.BitSlice.get x 0 a) 64 :
      Walk.Action Addr).run s = (.ok (offset a x),s) := by
  rcases ha with rfl | rfl
  · rw [bitSliceGet_zero (N := 32) (by decide) (by decide)]
    exact zeroExtend32_run _ _
  · rw [bitSlice_get_bits_self (w := 64)]
    exact zeroExtend64_run _ _

theorem addDI_run (s : BusCpu) (ha : AddressSize a) (k : Int) :
    (addDI a k).run s = (.ok (),stepDI s a k) := by
  unfold addDI
  rw [specM_bind_run _ _ (rdi_run s)]
  rcases ha with rfl | rfl
  · rw [bitSliceGet_zero (N := 32) (by decide) (by decide)]
    refine (specM_bind_run _ _ (addInt32_run _ k s)).trans ?_
    exact writeRDI32_run _ _
  · rw [bitSlice_get_bits_self (w := 64)]
    refine (specM_bind_run _ _ (addInt64_run _ k s)).trans ?_
    exact writeRDI64_run _ _

theorem addSI_run (s : BusCpu) (ha : AddressSize a) (k : Int) :
    (addSI a k).run s = (.ok (),stepSI s a k) := by
  unfold addSI
  rw [specM_bind_run _ _ (rsi_run s)]
  rcases ha with rfl | rfl
  · rw [bitSliceGet_zero (N := 32) (by decide) (by decide)]
    refine (specM_bind_run _ _ (addInt32_run _ k s)).trans ?_
    exact writeRSI32_run _ _
  · rw [bitSlice_get_bits_self (w := 64)]
    refine (specM_bind_run _ _ (addInt64_run _ k s)).trans ?_
    exact writeRSI64_run _ _

theorem es_segment (s : BusCpu) (h : Role s.ES false) (off : Addr) :
    SegmentOK (nullDataSegment s.ES) off off :=
  nullSegment s.ES (by rw [h.code]; rfl) (by rw [h.data]; rfl) (by rw [h.stack]; rfl) off

end Kernel.Proofs.Direct.UserInstr.Strings
