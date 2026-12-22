import Kernel.Proofs.AssemblyStrongTick
import Kernel.Proofs.SysTransitionSecureGuard
import Kernel.Proofs.SysTransitionStoreTick
import Kernel.Proofs.SlotTameTrack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (ReadsAt guard_at ParkKeep park_before costCarry)
open SlotModel.NanoTime.Sys (WithControl)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k n : Nat} {a c base : PlatformState} {o : StepObs} {D K : Addr → Prop}
  {J : Addr → UInt8 → Prop} {R : Resume.Post}

theorem StrongTick.secure (h : SlotModel.HighCert.KernelSecure D J w e sig k a c o)
    (ctrl : RunControl a) (model : BootPair.ModelReplay w e sig k a)
    (reads : ReadsAt e sig k a) (before : RunMac.BeforeStore e (raiseSignal (sig k) a))
    (copy : RunIngress.CopyRead w e sig base k D) : StrongTick w e sig base k a c o :=
  ⟨⟨⟨⟨h.kernel.priv.1,ctrl,h.run,model,.inl h.live.uart⟩,guard_at h reads⟩,
    NicAdmin.Mac.RestTick.quiet before h.live.quiet.2.2⟩,
    RunIngress.PairedAll.any (.inl (.inr (.inr (.inr (.inr ⟨D,J,h.kernel,copy⟩)))))⟩

def TameKernel (K : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  WithControl (SlotModel.HighCert.KernelCode.Checked (fun _ => False) J w e sig
    (SlotModel.HighCert.TameCheck True K w e sig))

theorem TameKernel.strong (hit : TameKernel K J w e sig k a c o)
    (model : BootPair.ModelReplay w e sig k a) (sub : ∀ p, ParkKeep p → K p)
    (b : PlatformState) : StrongTick w e sig b k a c o := by
  obtain ⟨⟨trace,⟨⟨live,reads⟩,avoid⟩,_,_⟩,ctrl⟩ := hit
  exact StrongTick.secure ⟨trace,live⟩ ctrl model (reads trivial)
    (park_before (fun p v mem hp => avoid p v mem (sub p hp)) trace.replays)
    (fun _ _ no _ => no.elim)

end Kernel.Proofs.Direct.Assembly.Slice
