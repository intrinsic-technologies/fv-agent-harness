import Kernel.Proofs.UserFaultLeafEndpoint
import Kernel.Proofs.UserFaultLeafVisit
import Kernel.Proofs.RunGuardPhysicalTrapEndpoint

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (AtCut PhysicalTick VisitInvariant)
open Kernel.Proofs.Direct.SysTransition.FromTrap (ResumeStep SysretTick)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (SavedReturn)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a c : PlatformState} {start j k cost : Nat} {o : StepObs} {T : Check} {V : Resume.Post}
  {v : Fin 16} {fw : Addr}

structure ReturnFacts (w : InitialWorld) (T : Check) : Prop where
  keeps : ∀ {k a c o}, valid w → T k a c o →
    Frame Registry.PC.ReturnJournal.kept a.cpu.external c.cpu.external
  split : ∀ {k a c o}, valid w → T k a c o →
    c.cpu.CPL = 0 ∨ Frame Inputs a.cpu.external c.cpu.external

theorem SysretTick.stable (s : SysretTick w e sig v fw k a c o) :
    Frame (Resume.StableByte w) a.cpu.external c.cpu.external := by
  obtain ⟨step,_,_,_⟩ := s
  cases step with
  | pause p => exact p.stable
  | sysret _ q =>
    have st : Frame (Resume.StableByte w) (raiseSignal (sig k) a).cpu.external _ :=
      q.serviced.frame.mono fun _ hp => hp.2
    rw [(raised_fields (sig k) a).2.2.2.2.1] at st
    exact st

theorem savedReturnKeeps : ReturnFacts w (SavedReturn w e sig v fw) where
  keeps hw step := by
    rcases step with r | ⟨s,_⟩
    · exact r.2
    · exact (SysretTick.stable s).mono fun _ hp => Inputs.stable hw (returnKeptInput hp)
  split hw step := by
    rcases step with r | ⟨s,_⟩
    · exact .inl (richEnd r.1)
    · exact .inr ((SysretTick.stable s).mono fun _ hp => Inputs.stable hw hp)

theorem freshReturnKeeps : ReturnFacts w (FreshReturn w e sig) where
  keeps hw step := by
    rcases step with r | t
    · exact r.2
    · exact t.stable.mono fun _ hp => Inputs.stable hw (returnKeptInput hp)
  split hw step := by
    rcases step with r | t
    · exact .inl (richEnd r.1)
    · exact .inr (t.stable.mono fun _ hp => Inputs.stable hw hp)

end Kernel.Proofs.Direct.RunGuardCold
