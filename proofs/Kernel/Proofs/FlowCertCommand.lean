import Kernel.Proofs.FlowCertDmaCommand
import Kernel.Proofs.FlowCertAttributes

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def attributeRam (m : Ram) : Ram :=
  memStore (memStore (setupAttributesZeroRam m) 0x123ff1a 8#8) 0x123ff29 1#8

def attributeStack (m : Ram) : Ram := memStore (attributeRam m) 0x123fe88 0x208e96#64

def attributeOutside (p : Addr) := ¬ Window 0x123ff18 64 p ∧ ¬ Window 0x123fe88 8 p

theorem zeroWordAt (m : Ram) (a p : Addr) (lo : a.toNat + 8 ≤ 2^64) :
    peek (memStore m a 0#64) p =
      if a.toNat ≤ p.toNat ∧ p.toNat < a.toNat+8 then some 0 else peek m p := by
  have eq : memStore m a 0#64 = put m a.toNat 8 (storedByte 0#64) := by
    rw [← put_range,BitVec.ofNat_toNat]
    rfl
  rw [eq,peek_put _ _ _ _ _ lo]
  simp [storedByte]

theorem setupAttributesZeroBytes (m : Ram) :
    Bytes (setupAttributesZeroRam m) 0x123ff18 64 (fun _ => 0) := by
  intro i hi
  unfold setupAttributesZeroRam
  simp (disch := decide) only [zeroWordAt,BitVec.reduceToNat]
  rw [addr_nat (by omega)]
  repeat' split
  all_goals first | rfl | omega

theorem writeOne (m : Ram) (a p : Addr) (v : BitVec 8) :
    peek (memStore m a v) p = if a = p then some (UInt8.ofBitVec v) else peek m p := by
  change peek (PhysicalMemory.write m (a + BitVec.ofNat 64 0) (storedByte v 0)) p = _
  rw [peek_write]
  simp [storedByte]

theorem attributeBytes (m : Ram) : Bytes (attributeRam m) 0x123ff18 64 attributeByte := by
  intro i hi
  unfold attributeRam
  rw [writeOne,writeOne,setupAttributesZeroBytes m i hi]
  simp only [addr_eq,BitVec.reduceToNat,addr_nat (by omega : 0x123ff18+i < 2^64),attributeByte]
  repeat' split
  all_goals first | rfl | omega

theorem attributeStackBytes (m : Ram) : Bytes (attributeStack m) 0x123ff18 64 attributeByte := by
  refine (attributeBytes m).frame (P := fun p => Window 0x123ff18 64 p) ?_ (by decide) (fun _ hp => hp)
  refine Frame.afterWrite (attributeRam m) 0x123fe88 0x208e96#64 (Frame.refl _) (by decide) ?_
  intro p hp lo hi
  unfold Window at hp
  simp only [BitVec.reduceToNat] at lo hi
  omega

theorem attributeStackFrame (m : Ram) : Frame attributeOutside m (attributeStack m) := by
  have init : Frame attributeOutside m (setupAttributesZeroRam m) :=
    (setupAttributesZeroFrame m).mono fun _ hp => hp.1
  have one : Frame attributeOutside m (memStore (setupAttributesZeroRam m) 0x123ff1a 8#8) :=
    Frame.afterWrite _ 0x123ff1a 8#8 init (by decide) fun p hp lo hi => hp.1 (by
      simp only [BitVec.reduceToNat] at lo hi
      unfold Window; omega)
  have two : Frame attributeOutside m (attributeRam m) :=
    Frame.afterWrite _ 0x123ff29 1#8 one (by decide) fun p hp lo hi => hp.1 (by
      simp only [BitVec.reduceToNat] at lo hi
      unfold Window; omega)
  exact Frame.afterWrite _ 0x123fe88 0x208e96#64 two (by decide)
    fun _ hp lo hi => hp.2 ⟨lo,hi⟩

theorem attributeReturn (m : Ram) : WordAt (attributeStack m) 0x123fe88 0x208e96 :=
  WordAt.write _ _ _

end Kernel.Proofs.Direct.FlowCert
