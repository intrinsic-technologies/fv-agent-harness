import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.ConsoleRunFifo
import Kernel.Proofs.ConsoleSafetyLog

namespace Kernel.Proofs.Direct.Console
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {state : TraceStates} {obs : TraceEvents} {k : Nat} {online : Bool}

structure Status (state : TraceStates) (obs : TraceEvents) (k : Nat) (online : Bool) : Prop where
  published : PublishedStatus state obs k online
  pending : online = true → PendingHistory state obs k

theorem Status.succ (h : Status state obs k online)
    (flag : ramReadU32 (state (k+1)).cpu.external KernelLinkMap.pinned.nicOnlineFlag =
      ramReadU32 (state k).cpu.external KernelLinkMap.pinned.nicOnlineFlag)
    (live : Online (state k) → Online (state (k+1)) ∧ LinkStep (state k) (state (k+1)) (obs k)) :
    Status state obs (k+1) online := by
  have next := flag.trans h.published.1
  cases online with
  | false =>
    refine ⟨⟨next,⟨fun no => by contradiction,fun pair => ?_⟩⟩,fun no => by contradiction⟩
    have bad : (1 : UInt32) = 0 := pair.1.1.symm.trans next
    contradiction
  | true =>
    obtain ⟨onl,observed⟩ := h.published.2.mp rfl
    obtain ⟨onl',step⟩ := live onl
    have dis := onl.2
    obtain ⟨_,_,_,_,_,_,_,_,_,before,_⟩ := dis
    refine ⟨⟨next,⟨fun _ => ⟨onl',?_⟩,fun _ => rfl⟩⟩,
      fun _ => (h.pending rfl).succ before step⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,disabled,groups,_⟩ := onl'.2
    exact observed_succ (h.pending rfl) observed disabled groups step

variable [Kernel.Proofs.NetworkConfig]

theorem Status.anchor {w : InitialWorld} {e : PlatformEnv} {hv : Bool} {count : Nat}
    (h : Status state obs k online)
    (pc : (state k).cpu.RIP = KernelLinkMap.pinned.bootReportEntryPc)
    (ring : (state k).cpu.CPL = 0)
    (countAt : count = (ramReadU16 (state k).cpu.external KernelLinkMap.pinned.adminCountAddr).toNat)
    (bound : count ≤ 11) (cpu : Hypervisor e hv) :
    Anchor Kernel.Proofs.selectedDestination w e state obs k (bootReport Kernel.Proofs.selectedDestination w.deviceMac hv online count) :=
  ⟨hv,online,count,pc,ring,countAt,bound,h.published,cpu,rfl⟩

end Kernel.Proofs.Direct.Console
