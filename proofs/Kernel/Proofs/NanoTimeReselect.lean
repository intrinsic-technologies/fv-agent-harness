import Kernel.Proofs.NanoTimeRun

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Direct.Schedule (procTF procTF_inside)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {model b c : PlatformState} {u : Fin 16} {ip id va r ret f : Addr}
variable {i j k q h l a : Nat} {o : StepObs} {m m' : Ram}

structure PreservedSlot (u : Fin 16) (m m' : Ram) : Prop where
  tables : Frame (c6iMetalLayout.slotTables u).contains m m'
  slot : Frame (c6iMetalLayout.slotRange u).contains m m'

theorem PreservedSlot.bytes (p : PreservedSlot u m m') (tree : UserState.Tree m u)
    (data : Timespec e k a u id va m) : Timespec e k a u id va m' := by
  intro d hd
  obtain ⟨pa,addr,byte⟩ := data d hd
  refine ⟨pa,?_,(p.slot pa (userByteAddress_in_slot addr)).trans byte⟩
  have walk : walkUserVa m' (c6iMetalLayout.slotPml4 u) (va.toNat+d) =
      walkUserVa m (c6iMetalLayout.slotPml4 u) (va.toNat+d) :=
    tree.holds.walk_frame p.tables _ _ _ _
  unfold userByteAddress
  rw [walk]
  exact addr

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
