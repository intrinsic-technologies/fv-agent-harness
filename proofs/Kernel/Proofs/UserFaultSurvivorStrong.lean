import Kernel.Proofs.UserFaultSurvivorRestoreReturns
import Kernel.Proofs.AssemblyStrongTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (modeAddr LoadSite LoadTarget)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtBadExit CanResume FastResult procWord badExitCost)
open Kernel.Proofs.Direct.UserRun (UserMemory)
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j k l : Nat}
  {a c b x f : PlatformState} {o : StepObs} {v : Fin 16} {fs ret fw : Addr}

theorem strongOf {base : PlatformState} (chk : Assembly.Slice.CheckedTick w e sig base j a c o)
    (before : RunMac.BeforeStore e (raiseSignal (sig j) a)) (quiet : o.mmioWrites = [])
    (paired : RunIngress.PairedAll w e sig base j a c o) : StrongTick w e sig base j a c o :=
  ⟨⟨chk,.inl ⟨before,quiet⟩⟩,paired⟩

theorem PrepCleanup.RichStep.strong (r : PrepCleanup.RichStep w e sig j a c o)
    (base : PlatformState) : StrongTick w e sig base j a c o :=
  strongOf (dispatchCheckedTick r.1.1.1 r.1.1.2) r.1.2.2 r.1.1.1.live.quiet.2.2
    (RunIngress.PairedAll.trapExit (i := 0) (f := 0) (.inl r.1.1.1))

theorem InstallTick.strong (h : InstallTick w e sig j a c o) (edge : Edge e sig j a c o)
    (base : PlatformState) : StrongTick w e sig base j a c o := by
  have chk := h.checked (base := base) edge
  rcases h.1.1 with ⟨d,_⟩ | ⟨step,_⟩
  · exact strongOf chk h.1.2.2 d.toStartCheck.launch.live.quiet.2.2
      (RunIngress.PairedAll.any (Or.inr (Or.inr (Or.inl d))))
  · exact strongOf chk h.1.2.2 step.live.quiet.2.2
      (RunIngress.PairedAll.trapExit (i := 0) (f := 0) (.inl step))

theorem PrepCleanup.RootRich.strong (r : PrepCleanup.RootRich w e sig (some v) j a c o)
    (base : PlatformState) : StrongTick w e sig base j a c o := by
  have chk : Assembly.Slice.CheckedTick w e sig base j a c o := rootStepChecked r.1.1
  have paired : RunIngress.PairedAll w e sig base j a c o :=
    RunIngress.PairedAll.any (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨some v,r.1.1.1⟩))))))))
  rcases r.1.1.1 with s | s
  · exact strongOf chk r.1.2.2 s.live.quiet.2.2 paired
  · exact strongOf chk r.1.2.2 s.control.live.quiet.2.2 paired

theorem RestoreTick.strong (h : RestoreTick w e sig v j a c o) (edge : Edge e sig j a c o)
    (base : PlatformState) : StrongTick w e sig base j a c o := by
  rcases h with i | r
  · exact i.strong edge base
  · exact r.strong base

theorem SavedStep.strong (h : SavedStep w e sig v fw j a c o) (base : PlatformState) :
    StrongTick w e sig base j a c o := by
  have chk := h.checked base
  rcases h with r | s | x
  · exact r.strong base
  · have before : RunMac.BeforeStore e (raiseSignal (sig j) a) := by
      obtain ⟨step,_,_,_⟩ := s
      have log := step.replays
      cases step with
      | pause p => exact p.beforeStore
      | sysret pre q => exact NicAdmin.Mac.noStores log q.bus.stores
    exact strongOf chk before s.step.live.quiet.2.2
      (RunIngress.PairedAll.trapExit (i := v) (f := fw) (.inr s.step))
  · have before : RunMac.BeforeStore e (raiseSignal (sig j) a) := by
      have log := x.1.1.replays
      rcases x.1.1 with kc | ret
      · exact (NicAdmin.Mac.ordinary kc x.1.2.safe).1
      · cases ret with
        | pause p => exact NicAdmin.Mac.pause p
        | sysret pre q => exact NicAdmin.Mac.noStores log q.bus.stores
    exact strongOf chk before x.1.1.live.quiet.2.2 (RunIngress.PairedAll.any (RunIngress.PairedAny.exit x.1.1))

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
