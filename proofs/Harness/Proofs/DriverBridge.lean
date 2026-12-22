import Harness.Proofs.ScheduledWrite

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent
open Disclosure Kernel.Spec Harness.Spec.Runtime
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n i a b : Nat} {log : Pipes.Tape}

namespace Device
variable {σ : Type} {d : Driver σ} {m : Monitor σ} {skip : Nat → Prop}
  {ps qs : List Pulse}

end Device

namespace Device

structure PublicSchedule where
  mac : PacketFilter.MacAddr
  initial : Bus
  report : Report
  stimulus : Nat → Pulse → External
  stores : Nat → Pulse → Stores
  uart : Nat → Pulse → Nat

variable {s : PublicSchedule} {ps : List Pulse}

variable {ρ : Type} {tls : Engine ρ AppInput} {z : ρ} {x y : Session} {other : Pipes.Tape}

end Device
end JobChannel.HTTPS.Agent
