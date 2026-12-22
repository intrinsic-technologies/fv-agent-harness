import Kernel.Proofs.ProcessOutWriteNoFile
import Kernel.Proofs.ProcessOutWriteSpan
import Kernel.Proofs.RunServiceCpuFrame
import Kernel.Proofs.HighCopyPool

namespace Kernel.Proofs.Direct.ProcessOutside.NoFile
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.HighCert (TrapSecure)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a c : PlatformState}
  {k : Nat} {o : StepObs} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {i : Fin 16} {fd : Addr} {m n : Ram}

theorem channels (old : NoFile m i fd) (same : FsRun.SameChannels m n) : NoFile n i fd := by
  intro d k arg num kind
  obtain ⟨slot,tag,_⟩ := sameDescription same i d k
  exact old d k arg (slot.trans num) (tag.trans kind)

theorem frame (old : NoFile m i fd) (fr : Frame FsRun.TableBytes m n) : NoFile n i fd :=
  old.channels (FsRun.TableBytes.channels fr)

variable [Kernel.Proofs.NetworkConfig]

theorem widen (step : TrapSecure D (fun _ _ => False) w e sig k a c o) :
    TrapSecure D J w e sig k a c o := by
  cases step with
  | pause p => exact .pause p
  | issue h live =>
    obtain ⟨t,issued,served⟩ := h.bus
    refine .issue ⟨h.ready,h.clear,?_,h.ip,h.same,h.guard,t,
      ⟨issued.uniform,issued.allowed,fun p v mem low => (issued.recorded p v mem low).elim,
        issued.raw⟩,served⟩ live
    cases h.site with
    | direct site => exact .direct site
    | memory site log => exact .memory site fun s p v mem low => (log s p v mem low).elim
    | dma site log => exact .dma site fun s p v mem low => (log s p v mem low).elim

theorem pool (hw : valid w) (step : TrapSecure D (fun _ _ => False) w e sig k a c o) :
    Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external := by
  have avoid : SlotModel.SysTransition.StoresAvoid c6iMetalLayout.ramfsPool.contains e sig k a := by
    intro p v mem hp
    have bound : 0x100000000 ≤ p.toNat ∧ p.toNat < 47 * 2^30 := hp
    apply step.journal mem
    · intro ws
      have := SlotModel.Workspace.bounds ws
      omega
    rw [InterruptFrame.inside]
    omega
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays avoid
  exact fr.trans (device_frame_on step.edge ret step.dma (SlotModel.SysTransition.trap_bar step)
    (Direct.HighCopy.PoolBacked.off_nic hw))

end Kernel.Proofs.Direct.ProcessOutside.NoFile
