import Kernel.Proofs.NicAdminSubmitArmed
import Kernel.Proofs.NicAdminSubmitAttributes

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry FlowCert
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c x y model : PlatformState} {s a ret : Addr} {i j k : Nat}

structure FirstPoll (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (i : Nat) (b : PlatformState) (j : Nat) (y : PlatformState) : Prop
    extends HostStarted w e sig model i b j y where
  armed : Armed 0 y
  signal : Signalled w e sig 0x123fd58 0x123fe20 0x2099ae 0 hostBytes i b j y

theorem FirstPoll.through (first : FirstPoll w e sig model i b j y)
    (path : Span e sig (PC.protect (PollEdge w e sig)) j y k x) :
    Armed 0 x ∧ ∃ l, j = l+1 ∧ HostWatch w e sig model l k x := by
  obtain ⟨l,eq,watch⟩ := first.toHostStarted.watch
  exact ⟨first.armed.through (w := w) (path.map fun _ _ _ _ _ u => u.1),
    l,eq,watch.through first.ready.cpu.world path⟩

structure SecondPoll (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (s a ret : Addr) (i : Nat) (b : PlatformState) (j : Nat)
    (y : PlatformState) : Prop
    extends Launched w e sig model s a ret 1 attributeBytesArray i b j y where
  armed : Armed 1 y
  signal : Signalled w e sig s a ret 1 attributeBytesArray i b j y
  watch : AttributeWatch w e sig model j y

theorem SecondPoll.through (second : SecondPoll w e sig model s a ret i b j y)
    (path : Span e sig (PC.protect (PollEdge w e sig)) j y k x) :
    Armed 1 x ∧ AttributeWatch w e sig model k x :=
  ⟨second.armed.through (w := w) (path.map fun _ _ _ _ _ u => u.1),
    second.watch.through second.ready.cpu.world path⟩

end Kernel.Proofs.Direct.NicAdmin.Submit
