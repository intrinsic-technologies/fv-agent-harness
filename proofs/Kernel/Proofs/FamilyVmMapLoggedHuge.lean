import Kernel.Proofs.FamilyVmMapLoggedMac
import Kernel.Proofs.FamilyVmMapLoggedHugeStores
import Kernel.Proofs.HighCertHuge
import Kernel.Proofs.UserImageRunMapHugeValues

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.PageTable
open Kernel.Proofs.Direct
open Kernel.Proofs.Direct.HighCopy
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

theorem hugeCallZero {s : Addr} {x : View} {u : Fin 16} (ip : x.pc = 0x207a2b)
    (sp : x.regs[4] = s+16) (stack : Inside SlotModel.Workspace s 16)
    (stackD : Inside Workspace s 16) (lo : 0x1220000 ≤ (s+8#64).toNat)
    (back : UserRun.SlotBacked x.ram u) {j : Nat} {k : Fin 512}
    (fit : SlotMap.offset2M j k + hugePageSize ≤ hugeBytes u) {i : Nat} (hi : i < 512)
    (arg : x.regs[7] = SlotMap.base2M u j k + bump (4096*i)) :
    let p := SlotMap.base2M u j k + bump (4096*i)
    Cert 1 x (ZeroCalled s 0x207a30 (kva p) p x) := by
  have region := huge_region (P := HighCert.Writable) back fit hi
  refine callZero (mark _ _ SlotModel.HighCopy.ip207a2b rfl unchanged) (by decide +kernel) rfl
    (by decide) ip sp stack stackD lo arg ?_ region.present
  rcases region.mapping with high | ⟨eq,low⟩
  · exact high
  · have := low.1
    unfold kva at eq
    have bad := congrArg BitVec.toNat eq
    rw [BitVec.toNat_add] at bad
    simp only [BitVec.reduceToNat] at bad
    omega

end Kernel.Proofs.Registry.PC.Journal

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable
open Kernel.Proofs.Direct.HighCopy (HugeLoop HugePost kva)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {K : Addr → Prop} {x : View}

theorem hugeStackS : Inside SlotModel.Workspace 0x123fe70#64 16 := by
  first | (slot_guard []; done) | decide

theorem hugeStackD : Inside Kernel.Proofs.Direct.Workspace 0x123fe70#64 16 := by
  first | (slot_guard []; done) | decide

theorem hugeOff (s : Fin 16) {j : Nat} {k : Fin 512}
    (fit : SlotMap.offset2M j k + hugePageSize ≤ hugeBytes s) (ne : s ≠ 0) (t : Nat)
    (ht : t < hugePageSize) :
    ¬ Kernel.Spec.PageTable.privatePage.contains (SlotMap.base2M s j k + bump t) := by
  obtain ⟨_,⟨_,lo,stop⟩,_⟩ := SlotMap.base2M_geometry s fit
  exact Kernel.Proofs.Direct.UserImage.slot_off ne
    (Kernel.Proofs.Direct.HighCert.slotByte (Nat.le_trans (Nat.le_add_right _ _) lo) stop ht)

end Kernel.Proofs.Direct.SlotModel.HighCert
