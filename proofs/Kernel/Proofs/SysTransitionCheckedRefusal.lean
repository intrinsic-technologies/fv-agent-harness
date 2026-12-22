import Kernel.Proofs.SysTransitionHistoryRefusal
import Kernel.Proofs.ProcessRunExecService
import Kernel.Proofs.AssemblySliceCost
import Kernel.Proofs.AssemblySliceLater
import Kernel.Proofs.FlowCertAssemblyPeerState
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.History
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

theorem queuedHeld {w : InitialWorld} {e : PlatformEnv} {s : TraceStates} {j : Nat}
    {i v : Fin 16} {r : Addr} {d : PlatformState}
    (q : Queued w e s j i r d) (ne : v ≠ i) :
    Frame (Kernel.Proofs.Direct.SlotModel.Schedule.HeldBytes v)
      (s j).cpu.external d.cpu.external := by
  apply q.frame.mono
  intro a ha
  refine ⟨ha.input,?_⟩
  have different : v.val ≠ i.val := fun eq => ne (Fin.ext eq)
  unfold Kernel.Proofs.Direct.SlotModel.Schedule.HeldBytes Kernel.Proofs.Direct.BootPT.area
    Kernel.Proofs.Direct.Window at ha
  unfold OutsideCall Kernel.Proofs.Direct.Schedule.OutsideTF Kernel.Proofs.Direct.Window
  rw [Kernel.Proofs.Direct.Schedule.procTF_nat] at ha ⊢
  omega

theorem queuedPeer {w : InitialWorld} {e : PlatformEnv} {s : TraceStates} {j : Nat}
    {i : Fin 16} {r : Addr} {d : PlatformState}
    (h : Assembly.Slice.PeerState i (s j)) (q : Queued w e s j i r d) :
    Assembly.Slice.PeerState i d := by
  refine h.transfer (q.owner.trans h.owned) ((q.mode i).trans h.mode)
    ⟨(q.controlWord i 728 (.inl rfl)).trans h.active.root,?_,h.active.fx.frame (q.fx i)⟩
    (fun v ne => ⟨queuedHeld q ne,q.fx v,fun off word => q.controlWord v off word⟩)
  rw [q.controlWord i 736 (.inr rfl)]
  exact h.active.fsLow

end Kernel.Proofs.Direct.SlotModel.SysTransition.History
