import Kernel.Proofs.RunGuardPhysicalGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (DormantFds PassiveBytes)
open SlotModel.Kill (Family)
open SlotModel.EgressRun.Filter (Template)
open SlotModel.ProcessRun (fdBytes)
open SlotModel.SysTransition (ReturnChecked)
open Schedule.UserReturn (IretCheck)
open SlotModel.FaultDispatch.PrepCleanup.Physical (CleanupEvent)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y : PlatformState} {j k : Nat} {i : Fin 16} {o : StepObs}

inductive RankedLast (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (x y : PlatformState) (o : StepObs) : Prop where
  | saved {i : Fin 16} {f : Addr} :
      ReturnLog.Tagged w e sig 0x207159 (Registry.PC.protect (ReturnChecked w e sig i f)) k x y o →
      y.cpu.CPL = 3 → RankedLast w e sig k x y o
  | fresh : ReturnLog.Tagged w e sig 0x2071c6 (Schedule.Logged e sig (IretCheck w e sig)) k x y o →
      y.cpu.CPL = 3 → RankedLast w e sig k x y o

theorem RankedLast.tick (h : RankedLast w e sig k x y o) : RankedTick w e sig k x y o := by
  cases h with
  | @saved i f t _ => exact .saved (i := i) (f := f) (.inr t)
  | fresh t _ => exact .fresh (.inr t)

theorem RankedLast.stable (h : RankedLast w e sig k x y o) :
    Frame (Resume.StableByte w) x.cpu.external y.cpu.external := by
  cases h with
  | saved t _ | fresh t _ => exact t.2.stable

theorem cleanupKernelEnd (h : CleanupEvent w e sig k x y o) : y.cpu.CPL = 0 := by
  cases h with
  | event t => exact t.event.priv.2
  | switch t => exact t.root.1.1.1.priv.2
  | clear t => exact t.detail.control.1.1.1.1.priv.2

theorem ReclaimEvent.kernelEnd (h : ReclaimEvent w e sig i k x y o) : y.cpu.CPL = 0 := by
  cases h with
  | journal t => exact t.kernel.priv.2
  | release t => exact t.control.1.1.1.1.priv.2
  | unmap t => exact cleanupKernelEnd t
  | orphan t => exact t.detail.kernel.priv.2

theorem RankedTick.classify (h : RankedTick w e sig k x y o) :
    y.cpu.CPL = 0 ∨ RankedLast w e sig k x y o := by
  cases h with
  | @saved i f t =>
    rcases t with j | last
    · exact .inl j.kernel.priv.2
    rcases last.2.stores with irq | done
    · exact .inl irq.priv.2
    exact .inr (.saved (i := i) (f := f) last done.2)
  | fresh t =>
    rcases t with j | last
    · exact .inl j.kernel.priv.2
    rcases last.2.stores with irq | done
    · exact .inl irq.priv.2
    exact .inr (.fresh last done.2)
  | reclaim t => exact .inl t.kernelEnd
  | scan t => exact .inl t.kernel.priv.2
  | retry t => exact .inl t.root.1.1.1.priv.2
  | install t => exact .inl t.1.1.1.check.priv.2

structure RankedTransfer (x y : PlatformState) : Prop where
  filter : Frame (Window 0x62a9c0 22) x.cpu.external y.cpu.external
  online : ¬ Tx.nicOffline KernelLinkMap.pinned y → ¬ Tx.nicOffline KernelLinkMap.pinned x
  dormant : DormantFds x.cpu.external → DormantFds y.cpu.external
  family : Family x.cpu.external → Family y.cpu.external

theorem RankedLast.transfer (h : RankedLast w e sig k x y o)
    (hb : Booted pin w e b) (actual : traceWith e sig b k = x) (edge : Edge e sig k x y o) :
    RankedTransfer x y := by
  have cpu := (h.tick.checks (b := b) hb.1 hb.2.1 edge).2
  have stable : Frame Inputs x.cpu.external y.cpu.external :=
    h.stable.mono fun _ hp => Inputs.stable hb.1 hp
  have pass : Frame PassiveBytes x.cpu.external y.cpu.external :=
    stable.mono fun _ hp => hp.input
  have roles := pass.mono (Q := ProcessRun.RoleBytes) fun _ hp => .inl (.inr hp)
  have counter := pass.mono (Q := Window 0x20d1f4 4) fun _ hp => .inr (.inl hp)
  refine ⟨?_,?_,fun old => old.frame roles ?_,fun old => old.frame roles counter⟩
  · apply stable.mono
    intro p hp
    unfold Window at hp
    exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)
  · have dma := (DmaRun.config hb sig k).1
    change (raiseSignal (sig k) (traceWith e sig b k)).nic.cfg.dma = c6iMetalLayout.nicDma at dma
    rw [(raised_fields _ _).1,actual] at dma
    exact fun up down => up (cpu.offline edge dma down)
  · intro v
    apply stable.mono
    intro p hp
    unfold fdBytes Window at hp
    have := v.isLt
    exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)

end Kernel.Proofs.Direct.RunGuardCold
