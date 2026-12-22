import Kernel.Proofs.ProcessRingsReadPlan
import Kernel.Proofs.ProcessRingsParkStep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {K : Addr → Prop} {J : Addr → UInt8 → Prop}
  {a c start : PlatformState} {o : StepObs} {l t : Nat}

theorem ReadRowCheck.body (s : ReadRowCheck C K J w e sig l start t a c o) :
    CodeCheck (fun _ => False) J w e sig
      (WithRx (TameKcS C (NonRow K) (fun _ => False) J w e sig)) t a c o :=
  ⟨⟨s.1.1,s.1.2.1.1,s.1.2.2⟩,s.2⟩

theorem ReadRowCheck.rows (s : ReadRowCheck C K J w e sig l start t a c o) :
    LocalRowEdge w e sig l start t a c o := s.1.2.1.2

theorem ReadRowCheck.narrow (s : ReadRowCheck C PhysKeep0 J w e sig l start t a c o) :
    ReadRowCheck C PhysKeep J w e sig l start t a c o := by
  obtain ⟨⟨ctl,⟨⟨⟨⟨stores,mx⟩,reads⟩,slot⟩,rows⟩,rx⟩,skip⟩ := s
  exact ⟨⟨ctl,⟨⟨⟨⟨fun p v mem hp => stores p v mem (NonRow.phys0 hp),mx⟩,reads⟩,slot⟩,rows⟩,rx⟩,skip⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
