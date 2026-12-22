import Kernel.Proofs.FamilyVectorsPollPhase
import Kernel.Proofs.FamilyVectorsPollWiden
import Kernel.Proofs.FamilyVectorsPollChain
import Kernel.Proofs.SysTransitionTameReads

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {b c : PlatformState} {J : Addr → UInt8 → Prop} {Q R : View → Prop} {Rp : Resume.Post}
  {y : View}

def PollEdge (J : Addr → UInt8 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) : Check := fun k a c o =>
  CodeCheck (fun _ => False) J w e sig (TameKcR True WideKeep e sig) k a c o ∨
  CodeCheck (fun _ => False) J w e sig (TameKc WideKeep e sig) k a c o ∨
  (NetRun.Ready.PhaseEdge w e sig k a c o ∧ RunControl a ∧ Registry.PC.skip a ∧
    (a.cpu.RIP = 0x2096b2 ∨ c.cpu.RIP = 0x2096b2))

def PollTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (base : PlatformState)
    (J : Addr → UInt8 → Prop) : Check := fun k a c o =>
  RunGuardCold.StrongParkTick w e sig base k a c o ∧ PollEdge J w e sig k a c o

end Kernel.Proofs.Direct.SlotModel.SysTransition
