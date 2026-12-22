import Kernel.Proofs.EntryRestoreNicWaitStack
import Kernel.Proofs.NicAdminMark

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {x : View} {h : Nat}

theorem spillSaved (x : View) :
    memLoad (Direct.EntryRestore.Nic.Wait.spill 0x123fe48 x) 0x123fe18 64 = x.regs[3] ∧
    memLoad (Direct.EntryRestore.Nic.Wait.spill 0x123fe48 x) 0x123fe20 64 = x.regs[12] ∧
    memLoad (Direct.EntryRestore.Nic.Wait.spill 0x123fe48 x) 0x123fe28 64 = x.regs[13] ∧
    memLoad (Direct.EntryRestore.Nic.Wait.spill 0x123fe48 x) 0x123fe30 64 = x.regs[14] ∧
    memLoad (Direct.EntryRestore.Nic.Wait.spill 0x123fe48 x) 0x123fe38 64 = x.regs[15] ∧
    memLoad (Direct.EntryRestore.Nic.Wait.spill 0x123fe48 x) 0x123fe40 64 = x.regs[5] := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> direct_readback [Direct.EntryRestore.Nic.Wait.spill]

theorem patchKeeps (m : Ram) (h : Nat) (a : Addr) (lo : 0x123fe18 ≤ a.toNat)
    (hi : a.toNat + 8 ≤ 0x123fe90) :
    memLoad (Direct.NicAdmin.Submit.patch m 0x123fe90 h) a 64 = memLoad m a 64 := by
  unfold Direct.NicAdmin.Submit.patch
  rw [read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat,BitVec.reduceAdd]; omega),
    read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega)]

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
