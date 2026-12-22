import Kernel.Proofs.SlotModelDma
import Kernel.Proofs.NicAdminLoadSites
import Kernel.Proofs.NicAdminLoad16

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace NicAdmin
open Kernel.Proofs.Direct.SlotModel.FlowCert
export Kernel.Proofs.Direct.NicAdmin (StableLoad stable load load32 load32X load64 read8X read16 read16X)

def VerifiedLoad (op : Form) : Prop :=
  ∀ [Bindings] (s : BusCpu), CpuInput s → DmaBacked s.external.ram →
    Encoded s.RIP op.bytes → op.guard (project s) → ∀ sample,
    let d := op.eval (project s) sample
    d.write = .none ∧ ∃ t : BusCpu, X86.Machine.step s = some (.next t) ∧
      residue t = record op.bytes.length .load (fun _ => false) (eraseBus s) ∧ Realizes s t d

structure LoadSite (pc : Addr) (op : Form) : Prop where
  checked : VerifiedLoad op
  stable : StableLoad op
  bytes : Encoded pc op.bytes

end NicAdmin

slot_rule NicAdmin.readable
slot_rule NicAdmin.load32_ok
slot_rule NicAdmin.load32X_ok
slot_rule NicAdmin.read8X_ok
slot_rule NicAdmin.read16X_ok

namespace NetRun
open Kernel.Proofs.Direct.SlotModel.NicAdmin

theorem ip20970f : LoadSite 0x20970f (load32 1 (.base 1 (.d32 0x1605000))) :=
  ⟨load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip209744 : LoadSite 0x209744 (read16X 0x45 6 (.sib 13 (some 1) 0 (.d8 6))) :=
  ⟨read16X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip20974a : LoadSite 0x20974a (read16X 0x41 3 (.sib 13 (some 1) 0 (.d8 4))) :=
  ⟨read16X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip209750 : LoadSite 0x209750 (read8X 0x41 1 (.sib 13 (some 1) 0 (.d8 14))) :=
  ⟨read8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip209789 : LoadSite 0x209789 (load32X 0x41 0 (.sib 13 (some 0) 0 (.d8 0))) :=
  ⟨load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

end NetRun
end Kernel.Proofs.Direct.SlotModel
