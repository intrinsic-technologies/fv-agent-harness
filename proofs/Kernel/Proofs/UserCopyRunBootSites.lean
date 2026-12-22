import Kernel.Proofs.UserCopyRunTables
import Kernel.Proofs.LoaderBoundaryDirection

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy
open X86 X86.Machine X86Proofs Kernel.Spec Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 250000

theorem load9 (pc : Addr) (h : pc = 0x207d88 ∨ pc = 0x207e68) :
    PC.Site (Marked Direct.Site) pc (RandomRun.load32X 0x46 1 (.sib 7 (some 9) 0 .none)) :=
  stamp _ _ _ (Direct.UserCopy.load9 pc h) (by rcases h with rfl | rfl <;> rfl)
    (by intro x s; rfl)

theorem invert9 (pc : Addr) (h : pc = 0x207d8c ∨ pc = 0x207e6c) :
    PC.Site (Marked Direct.Site) pc (Direct.UserCopy.not32X 0x41 0xd1) :=
  stamp _ _ _ (Direct.UserCopy.invert9 pc h) (by rcases h with rfl | rfl <;> rfl)
    (by intro x s; rfl)

theorem test9 (pc : Addr) (h : pc = 0x207d8f ∨ pc = 0x207e6f) :
    PC.Site (Marked Direct.Site) pc (PrepMap.test32X 0x44 0xc9) :=
  stamp _ _ _ (Direct.UserCopy.test9 pc h) (by rcases h with rfl | rfl <;> rfl)
    (by intro x s; first | rfl | exact dfBit_store _ x.flags | exact dfBit_clearStatusFlags x.flags)

theorem Leaf.test_mode (pc : Addr) (h : pc = 0x207d52 ∨ pc = 0x207e2f) :
    PC.Site (Marked Direct.Site) pc (PrepMap.test32 0xc9) :=
  stamp _ _ _ (Direct.UserCopy.Leaf.test_mode pc h) (by rcases h with rfl | rfl <;> rfl)
    (by intro x s; first | rfl | exact dfBit_store _ x.flags | exact dfBit_clearStatusFlags x.flags)

theorem Leaf.set_mode (pc : Addr) (h : pc = 0x207d54 ∨ pc = 0x207e31) :
    PC.Site (Marked Direct.Site) pc (PrepCert.Form.setByte 5 0xc1) :=
  stamp _ _ _ (Direct.UserCopy.Leaf.set_mode pc h) (by rcases h with rfl | rfl <;> rfl)
    (by intro x s; rfl)

end Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy
