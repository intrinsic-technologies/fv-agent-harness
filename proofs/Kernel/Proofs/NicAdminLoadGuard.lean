import Kernel.Proofs.NicAdminLoadPlan
import Kernel.Proofs.ByteFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {o : StepObs} {i : Nat}

theorem loadStores (h : LoadCheck w e sig i b c o) :
    ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig i) b) → NmiFrameBytes awsInterruptProfile p := by
  intro p v member
  rcases h with trip | ⟨_,_,load⟩
  · cases trip with
    | enter _ entry =>
      have frame := entry.trip.delivery.stores.mem_iff.mp (List.mem_map_of_mem
        (f := Prod.fst) member)
      obtain ⟨j,hj,hp⟩ := List.mem_map.mp frame
      have bound := List.mem_range.mp hj
      change BitVec.ofNat 64 (0x1208fd8 + j) = p at hp
      rw [← hp,InterruptFrame.inside,addr_nat (by omega)]
      omega
    | leave exit =>
      rw [exit.trip.restore.stores] at member
      exact (List.not_mem_nil member).elim
  · rw [load.stores] at member
    exact (List.not_mem_nil member).elim

end Kernel.Proofs.Direct.NicAdmin
