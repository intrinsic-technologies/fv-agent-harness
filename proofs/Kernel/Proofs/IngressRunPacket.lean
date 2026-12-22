import Kernel.Proofs.IngressRunEither
import Kernel.Proofs.RunServiceCopy
import Kernel.Proofs.HighCertKernelPlan
import Kernel.Proofs.RunServiceCpuFrame
import Kernel.Proofs.RunServiceSpan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PacketFilter
open RunService (Reading Held Payload)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {boot x y : PlatformState}
  {i rank : Nat} {pkt : RxCompletion} {live : List RxCompletion} {m : Ram}
  {cfg : FilterConfig} {f : ByteArray}

abbrev readOnly : Addr → UInt8 → Prop := fun _ _ => False

abbrev CheckedCall (pkt : RxCompletion) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) :=
  SlotModel.HighCert.KernelSecure (RxPost.Buffer pkt.id) readOnly w e sig

theorem packetPolicy :
    HighCert.Policy e sig
      (SlotModel.HighCert.Trace (RxPost.Buffer pkt.id) readOnly w e sig)
      (RxPost.Buffer pkt.id) (fun j z =>
        Reading e sig boot rank pkt live j z ∧ Frame (Held pkt) m z.cpu.external) := by
  rintro k a b o ⟨active,keep⟩ trace
  have hw : valid w := by
    cases trace with
    | issue step => exact step.ready.world
    | enter ready _ _ | leave ready _ _ => exact ready.world
  obtain ⟨ram,eq,cpu⟩ := RunService.cpu_frame (D := NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) trace.replays
    (fun _ _ hit nic => trace.journal hit (SlotModel.Workspace.device hw nic)
      (fun saved => InterruptFrame.off_nic hw saved nic))
  obtain ⟨post,held⟩ := active.edge trace.edge (.ofNic hw trace.quiet.1.2.2 eq cpu)
  have frame := held pkt List.mem_cons_self
  refine ⟨⟨post,keep.trans frame⟩,?_⟩
  intro n ret p hp
  rw [← Option.some.inj (eq.symm.trans ret)]
  exact (frame p (.inr hp.2)).trans
    (cpu p (.inl (RunService.region_dma (RunService.buffer_region hp.2)))).symm

structure ScheduledExit (cfg : FilterConfig) (f : ByteArray) (w : InitialWorld) (e : PlatformEnv)
    (x y : PlatformState) : Prop where
  ready : SlotModel.HighCert.Ready w e y
  state : SlotModel.KernelState y
  kept : SlotModel.Kept x y
  data : SlotModel.DataKept x y
  stable : Frame (Resume.StableByte w) x.cpu.external y.cpu.external
  result : Exit cfg f (view x) (view y)

end Kernel.Proofs.Direct.IngressFilter
