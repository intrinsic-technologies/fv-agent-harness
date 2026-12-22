import Kernel.Proofs.UserFaultLeafLanding

namespace Kernel.Proofs.Registry.PC.FaultLeaf
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct Direct.SlotModel
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem Dispatch.SlotModel.FaultDispatch.Journal.stack {a : Addr} {n : Nat} {v : BitVec n}
    (mac : Separate a (n/8) 0x62a9c6 6) (flag : Separate a (n/8) 0x62a9d8 4)
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids DispatchKeep (Write.store a v).journal := by
  have main : Avoids Keep (Write.store a v).journal :=
    widenFar (FaultFiles.store mac flag (by omega) (by omega)) guardProtected (by omega)
      (by unfold Far; omega)
  have ist : Avoids Trap.Ist (Write.store a v).journal := by
    refine .store main.1 ?_ mac.1
    intro p hp here
    unfold Trap.Ist at here
    unfold Window at hp
    omega
  refine ⟨main.1,?_⟩
  rintro p b h (role | debug)
  · exact main.2 p b h role
  · exact ist.2 p b h debug

fault_leaf SlotModel.FaultDispatch.Journal.dispatch
fault_leaf SlotModel.FaultDispatch.Journal.schedule
fault_leaf SlotModel.ProcessRun.exit_restore_guarded

end Kernel.Proofs.Registry.PC.FaultLeaf
