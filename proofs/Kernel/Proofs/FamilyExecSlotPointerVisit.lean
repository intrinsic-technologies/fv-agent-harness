import Kernel.Proofs.FamilyExecSlotPointer
import Kernel.Proofs.FamilyPathsVisitTicks
import Kernel.Proofs.FamilyPathsSlotGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveBytes PassiveEffects VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a c : PlatformState} {k : Nat} {o : StepObs}

theorem ExecPtrTickS.frame (hw : valid w)
    (h : ExecPtrTickS True (fun _ => False) (fun _ _ => False) w e sig k a c o) :
    Frame PassiveBytes a.cpu.external c.cpu.external := by
  have step := h.1.1.1
  have avoid : SysTransition.StoresAvoid PassiveBytes e sig k a :=
    fun p v mem hp => h.1.1.2.1.1.2 p v mem (SysTransition.PhysKeep.slot (.inr hp))
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays avoid
  refine fr.trans (device_frame_on step.edge ret step.trace.dma
    (SysTransition.trace_bar step.trace) ?_)
  intro p hp nic
  have := hp.bounds
  exact SlotModel.Workspace.device hw nic (.inl (by omega))

theorem ExecPtrTickS.ioStores
    (h : ExecPtrTickS True (fun _ => False) (fun _ _ => False) w e sig k a c o) (s : TraceStates) :
    Transport.ioStores Direct.FsRun.lm pin s k (storesAt e (raiseSignal (sig k) a)) := by
  intro p v mem
  have miss : ¬ (0x1604000 ≤ p.toNat ∧ p.toNat < 0x1630000) := by
    intro inside
    have away : ¬ SlotModel.Workspace p := fun ws => by have := ws.bounds; omega
    exact (h.1.1.1.trace.journal mem away
      (by rw [InterruptFrame.inside]; omega)).elim away id
  refine ⟨fun lo hi => False.elim (miss ?_),fun lo hi => False.elim (miss ?_),
    fun lo hi => False.elim (miss ?_)⟩
  · change 0x1604000 ≤ p.toNat at lo
    change p.toNat < 0x1605000 at hi
    omega
  · change 0x1620000 ≤ p.toNat at lo
    change p.toNat < 0x1630000 at hi
    omega
  · change 0x1606000 ≤ p.toNat at lo
    change p.toNat < 0x1607000 at hi
    omega

theorem ExecPtrTickS.effects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hit : ExecPtrTickS True (fun _ => False) (fun _ _ => False) w e sig k
      (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (park : RunGuardCold.ParkTick w e sig b k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k)) :
    PassiveEffects VisitInvariant w e sig b k := by
  have step := hit.1.1.1
  have fr := ExecPtrTickS.frame hb.1 hit
  have roles := fr.mono (Q := Direct.ProcessRun.RoleBytes) fun _ hp => .inl (.inr hp)
  have pid := fr.mono (Q := Window 0x20d1f4 4) fun _ hp => .inr (.inl hp)
  have clock := fr.mono (Q := NanoTime.Sys.clockBytes) fun _ hp => .inr (.inr (.inl hp))
  exact ⟨⟨SysTransition.receiveCopy_of_safe hit.2,
    .inr (.inr ⟨Direct.NetRun.kernel_gap step.priv.1,
      fun _ => SlotEdgeK.protected hb rfl edge hit.1.1.2.2 trivial⟩),
    ExecPtrTickS.ioStores hit _,(fr.mono fun _ hp => .inr (.inr (.inr hp))),
    (SysTransition.NoRowChange.fileCopy hb.1 step
      (fun p v mem hp => hit.1.1.2.1.1.2 p v mem (SysTransition.PhysKeep.slot (.inl hp)))).actual⟩,
    clock,roles,pid,
    VisitInvariant.ordinary hb edge park.2.2.2.2.1 park.2.1 step.priv.2 roles pid clock⟩

end Kernel.Proofs.Direct.SlotModel.HighCert
