import Kernel.Proofs.ProcessRingsFilesystem
import Kernel.Proofs.FamilyPathsSegments
import Kernel.Proofs.AssemblyVisitInvariant
import Kernel.Proofs.NicAdminMacPhysKeep
import Kernel.Proofs.SysTransitionCopyOutEntry
import Kernel.Proofs.NicAdminMacTrackSlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveBytes PassiveEffects VisitInvariant Leaf)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a c : PlatformState} {k : Nat} {o : StepObs}

abbrev CopyTrackS (w : InitialWorld) :=
  HighCert.ATrackS w True StackCopy.PhysKeep (fun _ => False) (fun _ _ => False)

def CopyTickS (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => CopyTickX w e sig k a c o ∧
    ∀ {b}, Booted pin w e b → traceWith e sig b k = a →
      Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) a)

def CallTickS (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => CopyTickS w e sig k a c o ∨ WalkTickX w e sig k a c o

theorem CallTickS.toX (hit : CallTickS w e sig k a c o) : CallTickX w e sig k a c o :=
  hit.imp And.left id

theorem CopyTickS.frame (hw : valid w) (h : CopyTickS w e sig k a c o) :
    Frame PassiveBytes a.cpu.external c.cpu.external := by
  have step := h.1.1.1.1
  have avoid : SysTransition.StoresAvoid PassiveBytes e sig k a :=
    fun p v mem hp => h.1.1.1.2.1.2 p v mem (SysTransition.PhysKeep.slot (.inr hp))
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays avoid
  refine fr.trans (device_frame_on step.edge ret step.trace.dma
    (SysTransition.trace_bar step.trace) ?_)
  intro p hp nic
  have := hp.bounds
  exact SlotModel.Workspace.device hw nic (.inl (by omega))

theorem CopyTickS.ioStores (h : CopyTickS w e sig k a c o) (s : TraceStates) :
    Transport.ioStores Direct.FsRun.lm pin s k (storesAt e (raiseSignal (sig k) a)) := by
  intro p v mem
  have miss : ¬ (0x1604000 ≤ p.toNat ∧ p.toNat < 0x1630000) := by
    intro inside
    exact h.1.1.1.1.trace.journal mem (fun ws => by have := ws.bounds; omega)
      (by rw [InterruptFrame.inside]; omega)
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

theorem CallTickS.effects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hit : CallTickS w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (park : RunGuardCold.ParkTick w e sig b k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k)) :
    PassiveEffects VisitInvariant w e sig b k := by
  rcases hit with h | walk
  · have step := h.1.1.1.1
    have fr := h.frame hb.1
    have roles := fr.mono (Q := Direct.ProcessRun.RoleBytes) fun _ hp => .inl (.inr hp)
    have pid := fr.mono (Q := Window 0x20d1f4 4) fun _ hp => .inr (.inl hp)
    have clock := fr.mono (Q := NanoTime.Sys.clockBytes) fun _ hp => .inr (.inr (.inl hp))
    exact ⟨⟨SysTransition.receiveCopy_of_safe h.1.2,
      .inr (.inr ⟨Direct.NetRun.kernel_gap step.priv.1,fun _ => h.2 hb rfl⟩),
      h.ioStores _,(fr.mono fun _ hp => .inr (.inr (.inr hp))),
      (SysTransition.NoRowChange.fileCopy hb.1 step (fun p v mem hp =>
        h.1.1.1.2.1.2 p v mem (SysTransition.PhysKeep.slot (.inl hp)))).actual⟩,clock,roles,pid,
      VisitInvariant.ordinary hb edge park.2.2.2.2.1 park.2.1 step.priv.2 roles pid clock⟩
  exact Leaf.visitEffects hb edge walk

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
