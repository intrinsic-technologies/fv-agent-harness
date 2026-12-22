import Kernel.Proofs.DmaRunOrderService
import Kernel.Proofs.PortCodecResetPC
import Kernel.Proofs.FlowCertAssemblyReset

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x : PlatformState}
  {k p n : Nat}

theorem past_reset_at (hb : Booted pin w e b)
    (seen : ∃ u ≤ k, (traceWith e sig b u).cpu.CPL = 3) :
    PastReset (traceWith e sig b k).nic.dev := by
  obtain ⟨u,le,user⟩ := seen
  have earlier : ∃ j ≤ u, PortCodec.AtResetPC w e sig b j (traceWith e sig b j) := by
    apply Classical.byContradiction
    intro later
    have priv := (PortCodec.beforeResetPC (sig := sig) (k := u) hb
      (fun j hj atJ => later ⟨j,hj,atJ⟩)).2.1.1
    rw [user] at priv
    contradiction
  obtain ⟨j,lo,reset⟩ := earlier
  apply PastReset.later _ hb (Nat.le_trans lo le)
  obtain ⟨⟨_,_,_,_,_,_,_,post,_⟩,_,_,_,_,_,_,offline⟩ := reset
  rcases (FlowCert.resetCases post).2 with ⟨_,_,_,start⟩ | ⟨_,report⟩
  · rw [start.device.dev]
    exact ⟨fun _ => rfl,(fun h => by cases h),fun _ => rfl⟩
  · rw [offline report.pc]
    exact ⟨(fun h => by cases h),(fun h => by cases h),fun _ => rfl⟩

theorem ordered_sq (hb : Booted pin w e b) (atK : traceWith e sig b k = x)
    (seen : ∃ u ≤ k, (traceWith e sig b u).cpu.CPL = 3)
    (groups : (traceWith e sig b k).nic.dev.ctrl.groups = 0)
    (phase : EgressRun.OnTx x.nic.dev p n) (head : x.nic.dev.adminHead = 11)
    (awake : x.nic.dev.resetting = false) : Ordered x.nic.dev := by
  have after := past_reset_at hb seen
  rw [atK] at after groups
  exact after.ordered groups phase head awake

end Kernel.Proofs.Direct.DmaRun
