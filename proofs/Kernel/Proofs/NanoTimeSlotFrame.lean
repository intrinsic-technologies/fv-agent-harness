import Kernel.Proofs.SlotModelPlan
import Kernel.Proofs.UserRunBacking

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NanoTime
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j : Nat}
variable {b c : PlatformState}

def outside (w : InitialWorld) (p : Addr) := Resume.StableByte w p ∧ ¬ Workspace p

theorem checked_frame (path : Span e sig (Checked w e sig) i b j c)
    (start : b.cpu.Event_Blocked.NMI_BLOCKED = false)
    (finish : c.cpu.Event_Blocked.NMI_BLOCKED = false) :
    Frame (outside w) b.cpu.external c.cpu.external := by
  let kept := fun t : PlatformState => Frame (outside w) b.cpu.external t.cpu.external
  let inv := fun (k : Nat) (a : PlatformState) =>
    (a.cpu.Event_Blocked.NMI_BLOCKED = false → kept a) ∧
    (a.cpu.Event_Blocked.NMI_BLOCKED = true → ∀ z o, Edge e sig k a z o → kept z)
  have init : inv i b := ⟨fun _ => .refl _,fun h => by rw [start] at h; contradiction⟩
  suffices inv j c from this.1 finish
  apply path.fold inv init
  rintro k a d o ih edge (pause | ⟨op,ret⟩)
  · cases pause with
    | enter p =>
      refine ⟨fun free => by rw [p.trip.block.2] at free; contradiction,?_⟩
      intro _ z r next
      obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (p.trip.leave.symm.trans next)
      exact (ih.1 p.trip.block.1).trans (p.trip.restore.frame.mono fun _ hp => hp.1)
    | leave p =>
      exact ⟨fun _ => ih.2 p.trip.block.2 _ _ edge,
        fun h => by rw [p.trip.restore.unblocked] at h; contradiction⟩
  · obtain ⟨t,issue,svc⟩ := ret.bus
    have cpu := issue.frame
    rw [(raised_fields (sig k) a).2.2.2.2.1] at cpu
    have ready := issue.ready (ret.before.raise (sig k)) svc
    refine ⟨fun _ => ?_,fun h => by rw [ready.free] at h; contradiction⟩
    exact (ih.1 ret.before.free).trans ((cpu.mono fun _ hp => hp.2).trans
      (svc.frame.mono fun _ hp => hp.1.2))

omit [Kernel.Proofs.NetworkConfig] in
theorem slot_outside (hw : valid w) (u : Fin 16) (p : Addr)
    (slot : (c6iMetalLayout.slotRange u).contains p) : outside w p := by
  have low := Nat.le_trans (c6iMetalLayout_slotBounds u).1 slot.1
  refine ⟨⟨?_,fun dma => RunSecurity.nic_outside_slot hw
    (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid dma) u slot⟩,?_⟩
  · rw [InterruptFrame.inside]
    omega
  · intro ws
    have := Workspace.bounds ws
    omega

theorem slot_frame (path : Span e sig (Checked w e sig) i b j c)
    (hb : Ready w e b) (hc : Ready w e c) (u : Fin 16) :
    Frame (c6iMetalLayout.slotRange u).contains b.cpu.external c.cpu.external :=
  (checked_frame path hb.free hc.free).mono (slot_outside hb.world u)

theorem slot_backed (path : Span e sig (Checked w e sig) i b j c)
    (hb : Ready w e b) (hc : Ready w e c) {u : Fin 16}
    (backed : UserRun.SlotBacked b.cpu.external u) : UserRun.SlotBacked c.cpu.external u :=
  backed.frame (slot_frame path hb hc u)

end Kernel.Proofs.Direct.SlotModel.NanoTime
