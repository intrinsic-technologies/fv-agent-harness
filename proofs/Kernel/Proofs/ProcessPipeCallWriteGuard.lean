import Kernel.Proofs.ProcessPipeCallWriteJoin
import Kernel.Proofs.ProcessRingsLocal
import Kernel.Proofs.ProcessRingsKeepZero

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j t : Nat} {a c start : PlatformState} {o : StepObs} {C : Prop}
  {K D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem ParkKeep.writeAvoid (p : Fin 16) : WriteAvoid (NonRow ParkKeep) p :=
  ⟨fun _ hp => hp.1.nmi, fun _ h => ParkKeep.nonRow_count p h, ParkKeep.nonRow_ring p⟩

theorem PhysKeep.writeAvoid (p : Fin 16) : WriteAvoid (NonRow PhysKeep) p :=
  ⟨fun _ hp => hp.1.nmi, fun _ h => PhysKeep.nonRow_count p h, PhysKeep.nonRow_ring p⟩

theorem PhysKeep0.writeAvoid (p : Fin 16) : WriteAvoid (NonRow PhysKeep0) p :=
  ⟨fun _ hp => hp.1.nmi, fun _ h => PhysKeep0.nonRow_count p h, PhysKeep0.nonRow_ring p⟩

variable [Kernel.Proofs.NetworkConfig]

private theorem writeLocal (h : ∃ p, WriteRows p t a c o) :
    LocalRowEdge w e sig j start t a c o := by
  obtain ⟨_,r⟩ := h
  rintro b _ _ k m rfl atA atC
  exact r.edge atA atC

theorem WriteBasic.rows (hw : valid w) (inc : ∀ q, ParkKeep q → K q)
    (h : HighCert.TrapSecure D J w e sig t a c o)
    (step : WriteBasic C K (NonRow K) e sig t a c o) :
    WithRows (TameKcR C (NonRow K) e sig) w e sig j start t a c o := by
  rcases step with ⟨⟨avoid,mx⟩,reads⟩ | ⟨rest,rows⟩
  · exact ⟨⟨⟨fun _ _ mem hp => avoid _ _ mem hp.1,mx⟩,reads⟩,
      LocalRowEdge.ofTrap hw h (fun q _ mem hp => avoid _ _ mem (inc q hp))⟩
  exact ⟨rest,writeLocal rows⟩

theorem WriteSlots.rows (hw : valid w) (inc : ∀ q, ParkKeep q → K q)
    (h : HighCert.TrapSecure D J w e sig t a c o)
    (step : WriteSlots w C K (NonRow K) e sig t a c o) :
    WithRows (TameKcS C (NonRow K) (fun _ => False) (HighCopy.PoolLog w) w e sig)
      w e sig j start t a c o := by
  rcases step with ⟨⟨⟨avoid,mx⟩,reads⟩,slot⟩ | ⟨rest,rows⟩
  · exact ⟨⟨⟨⟨fun _ _ mem hp => avoid _ _ mem hp.1,mx⟩,reads⟩,slot⟩,
      LocalRowEdge.ofTrap hw h (fun q _ mem hp => avoid _ _ mem (inc q hp))⟩
  exact ⟨rest,writeLocal rows⟩

theorem ParkKeep.writeRows (hw : valid w) (h : HighCert.TrapSecure D J w e sig t a c o)
    (step : WriteBasic C ParkKeep (NonRow ParkKeep) e sig t a c o) :
    WithRows (TameKcR C (NonRow ParkKeep) e sig) w e sig j start t a c o :=
  WriteBasic.rows hw (fun _ h => h) h step

theorem PhysKeep.writeRows (hw : valid w) (h : HighCert.TrapSecure D J w e sig t a c o)
    (step : WriteBasic C PhysKeep (NonRow PhysKeep) e sig t a c o) :
    WithRows (TameKcR C (NonRow PhysKeep) e sig) w e sig j start t a c o :=
  WriteBasic.rows hw (fun _ h => h.phys) h step

end Kernel.Proofs.Direct.SlotModel.SysTransition
