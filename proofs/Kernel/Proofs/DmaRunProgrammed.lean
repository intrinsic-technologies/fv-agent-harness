import Kernel.Proofs.DmaRunReadyBoot
import Kernel.Proofs.NicBarAenq
import Kernel.Proofs.NicExecDevice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open EgressRun (Registered RegisterStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Primed (x : PlatformState) : Prop where
  dma : x.nic.cfg.dma = c6iMetalLayout.nicDma
  registered : Registered x
  markers : Markers x.cpu.external

def SetupStep (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y o => BootCheck e sig k x y o ∧ RegisterStep e sig k x y o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b x y : PlatformState} {i k j h : Nat} {up : Bool} {o : StepObs} {m : Ram}

theorem SetupStep.quiet (q : NicExec.Quiet w e sig k x y o) : SetupStep e sig k x y o :=
  ⟨.quiet q,register_step (Console.quiet_bar q) q.tracked.quiet.2.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Primed.through (s : Primed x) (path : Span e sig
      (fun n u v ev => SetupStep e sig n u v ev ∧ BootAccess e sig n u v ev) k x j y)
    (bound : y.nic.dev.adminHead ≤ 11) : Primed y := by
  have cfg := path.fold (fun _ z => z.nic.cfg = x.nic.cfg) rfl
    (fun _ _ _ _ prev edge _ => edge.timing.2.2.1.trans prev)
  exact ⟨by rw [cfg,s.dma],s.registered.through path fun h => h.1.2,
    s.markers.through s.dma (path.map fun _ _ _ _ _ h => ⟨h.1.1,h.2⟩) bound⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Primed.online (s : Primed x) (rx : RunService.BootRx e sig b k x)
    (before : EgressRun.BeforeTx e sig b k x)
    (status : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) k true) :
    ReadyBoot e sig b k x :=
  .online rx before status s.markers s.registered

omit [Kernel.Proofs.NetworkConfig] in
theorem Primed.finish (s : Primed x) (path : Span e sig
      (fun n u v ev => SetupStep e sig n u v ev ∧ BootAccess e sig n u v ev) k x j y)
    (rx : RunService.BootRx e sig b j y) (before : EgressRun.BeforeTx e sig b j y)
    (status : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) j true) :
    ReadyBoot e sig b j y := by
  obtain ⟨_,_,_,_,_,_,_,head,_⟩ := (status.controller rfl).live
  rw [before.state] at head
  exact (s.through path (Nat.le_of_eq head)).online rx before status

end Kernel.Proofs.Direct.DmaRun
