import Kernel.Proofs.NicBarEarlyRule
import Kernel.Proofs.UserCopyRunBootCheck

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open LoaderBoundary.Direction (Marked)

theorem Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.load9 (pc : Addr) (h : pc = 0x207d88 ∨ pc = 0x207e68) :
    Site (Marked Direct.Site) pc (RandomRun.load32X 0x46 1 (.sib 7 (some 9) 0 .none)) := by
  have site := _root_.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.load9 pc h
  exact ⟨site.original,site.skip,by rcases h with rfl | rfl <;> decide⟩

theorem Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.invert9 (pc : Addr) (h : pc = 0x207d8c ∨ pc = 0x207e6c) :
    Site (Marked Direct.Site) pc (Direct.UserCopy.not32X 0x41 0xd1) := by
  have site := _root_.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.invert9 pc h
  exact ⟨site.original,site.skip,by rcases h with rfl | rfl <;> decide⟩

theorem Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.test9 (pc : Addr) (h : pc = 0x207d8f ∨ pc = 0x207e6f) :
    Site (Marked Direct.Site) pc (PrepMap.test32X 0x44 0xc9) := by
  have site := _root_.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.test9 pc h
  exact ⟨site.original,site.skip,by rcases h with rfl | rfl <;> decide⟩

theorem Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Leaf.test_mode (pc : Addr) (h : pc = 0x207d52 ∨ pc = 0x207e2f) :
    Site (Marked Direct.Site) pc (PrepMap.test32 0xc9) := by
  have site := _root_.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Leaf.test_mode pc h
  exact ⟨site.original,site.skip,by rcases h with rfl | rfl <;> decide⟩

theorem Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Leaf.set_mode (pc : Addr) (h : pc = 0x207d54 ∨ pc = 0x207e31) :
    Site (Marked Direct.Site) pc (PrepCert.Form.setByte 5 0xc1) := by
  have site := _root_.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Leaf.set_mode pc h
  exact ⟨site.original,site.skip,by rcases h with rfl | rfl <;> decide⟩

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Rules.jump
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Bulk.ip205baf
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Bulk.ip205bb2
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Bulk.ip205bba
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Bulk.ip205bbd
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.ip205bf6
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.ip205bfb
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.ip205bfe
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.ip205c02
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.ip205c08
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.ip205c0b
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.ip205c0d
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.ip205c11
end Kernel.Proofs.Direct.NetRun.Early
