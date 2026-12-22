import Kernel.Proofs.LiveCertificateStep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Live
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {i : Nat} {b : PlatformState} {n : Nat} {x : View} {Q : View → Prop}

theorem pause (he : EnvValid c6iMetalLayout e) (h : Ready w e b) (ip : inText b.cpu.RIP)
    (go : Resume.Eligible sig i b) :
    ∃ c, Resume.Detour e sig (Tracked w e sig) i b (i+2) c ∧ Ready w e c ∧
      Matches (view b) (view c) ∧ Resume.Consumes sig i b (i+2) c := by
  obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness h.cpu.world he h.cpu h.context ip
    h.precise h.dma h.bar go
  exact ⟨c,trip.trip.detour (Tracked.enter trip) (Tracked.leave trip),h.resume trip,
    resumeMatches trip,trip.consumes⟩

end Kernel.Proofs.Direct.Live
