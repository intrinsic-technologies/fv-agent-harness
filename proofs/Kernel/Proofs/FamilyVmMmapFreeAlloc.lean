import Kernel.Proofs.FamilyVmMmapFreeMap
import Kernel.Proofs.FamilyVmMmapHugeAlloc
import Kernel.Proofs.FamilyVmMmapFreeHuge

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall Origin)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick StrongTick LaterUser UserResources RowWith
  StrongCosted AnswerStop)
open Kernel.Proofs.Direct.UserAlloc (BrkBounds cursor2M cursor2M_nat hugeUp_nat huge_aligned)
open Kernel.Proofs.Direct.UserImage (hugePages hugePages_bound)
open Kernel.Proofs.Direct.Schedule (cell procTF)
open Kernel.Spec.PageTable (hugeBytes hugePageSize)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {t : TraceStates} {j k : Nat} {ip : Addr} {b : PlatformState}

structure FreeFits (s : Fin 16) (x : View) : Prop where
  len : x.regs[6] ≠ 0
  anon : x.regs[10].setWidth 32 &&& 0x20#32 ≠ 0
  nf : fixedOf x.regs[10] = 0
  big : (0x1fffff#64 : Addr).toNat < x.regs[6].toNat
  fit : ¬ (bump (hugeBytes s)).toNat < x.regs[6].toNat
  room : ¬ (bump (hugeBytes s) + 0x200000000#64).toNat ≤ (0x200000000#64 : Addr).toNat

theorem hugeBytesNat (s : Fin 16) : (bump (hugeBytes s)).toNat = hugeBytes s ∧
    hugeBytes s ≤ 0x800000000 ∧ hugePages s * 0x200000 = hugeBytes s := by
  have hB : hugeBytes s ≤ 32 * 2^30 := Nat.min_le_left _ _
  have al := huge_aligned s
  exact ⟨addr_nat (by omega),by omega,by unfold hugePages hugePageSize; omega⟩

theorem freeFacts {n : Addr} (fit : ¬ (bump (hugeBytes s)).toNat < n.toNat)
    (big : (0x1fffff#64 : Addr).toNat < n.toNat) :
    Direct.UserAlloc.hugeUp n ≠ 0 ∧ 1 ≤ hugePages s := by
  obtain ⟨hbn,hB,hp⟩ := hugeBytesNat s
  rw [hbn] at fit
  have big2 : 0x1fffff < n.toNat := by simpa using big
  refine ⟨?_,by omega⟩
  have hn := hugeUp_nat n (by omega)
  have h1 : (Direct.UserAlloc.hugeUp n).toNat ≠ 0 := by rw [hn]; omega
  intro h0
  apply h1
  rw [h0]
  rfl

def MmapFreeFits (i : Fin 16) (s : TraceStates) (j : Nat) : Prop :=
  MmapFreeBig s j ∧ ¬ (bump (hugeBytes i)).toNat < (regRsi (s j).cpu).toNat ∧
    ¬ (bump (hugeBytes i) + 0x200000000#64).toNat ≤ (0x200000000#64 : Addr).toNat

variable {n : Nat} {i : Fin 16}

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
