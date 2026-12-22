import Kernel.Proofs.NicExecForms
import Kernel.Proofs.RoleLoaderStatic
import Kernel.Proofs.SlotModelForms

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace LoaderBoundary

def PidBound (m : Ram) : Prop :=
  4 ≤ (memLoad m 0x20d1f4 32).toNat ∧ (memLoad m 0x20d1f4 32).toNat ≤ 0x7fffffff

variable {m t : Ram}

theorem PidBound.boot (h : RoleLoader.Counters m 4) : PidBound m := by
  unfold PidBound
  rw [h.next]
  decide

theorem PidBound.frame (h : PidBound m) (f : Frame (Window 0x20d1f4 4) m t) : PidBound t := by
  have cover : Inside (Window 0x20d1f4 4) 0x20d1f4 4 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  unfold PidBound
  rw [f.load (n := 32) cover]
  exact h

theorem PidBound.increment (h : PidBound m)
    (guard : (memLoad m 0x20d1f4 32).toNat ≤ 0x7ffffffe) :
    PidBound (memStore m 0x20d1f4 (memLoad m 0x20d1f4 32 + 1)) := by
  unfold PidBound at *
  rw [read_back _ _ _ (by decide) (by decide),BitVec.toNat_add]
  simp only [BitVec.reduceToNat]
  omega

end LoaderBoundary

namespace SlotModel
open scoped Kernel.Proofs.Direct.Schedule.SlotMem LeafMem

def Form.legacyStoreImm32 (am : AddrMode) (v : BitVec 32) : Form :=
  {Direct.Form.legacyStoreImm32 am v with
    guard := fun x => Inside Workspace (x.ea am (6+am.tail.length)) 4}

slot_rule Form.legacyStoreImm32_ok
slot_rule Form.legacyStoreImm32_local

namespace LoaderBoundary

theorem nextPid : Inside Workspace 0x20d1f4 4 :=
  ⟨by decide,by decide,fun _ lo hi => .inl
    ⟨Nat.le_trans (by decide) lo,Nat.lt_of_lt_of_le hi (by decide)⟩⟩

theorem ip2014ea : Site 0x2014ea (Form.store32 1 (.rip 0xbd04)) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip201841 : Site 0x201841 (Form.legacyStoreImm32 (.rip 0xb9ad) 0xffffffff) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm32_local _ _,by decide +kernel,by intro s t; rfl⟩

end LoaderBoundary
end SlotModel
end Kernel.Proofs.Direct
