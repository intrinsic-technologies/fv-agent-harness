import Kernel.Proofs.ScheduleRunParkCarry
import Kernel.Proofs.ScheduleRunParkProgress
import Kernel.Proofs.AssemblyParkLoop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (UserResources PeerReply CheckedTick)
open Schedule (Logged StartDetail)
open SlotModel.Schedule (stateWord ScanFrame RetryStart switchRetry roundSlot slot_different)
open SlotModel.SysTransition (slotNum slotWord)
open SlotModel.FaultDispatch (idle_scan)
open ProcessRun (field field_load lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {u : Option (Fin 16)} {ret r : Addr} {i v : Fin 16}
  {k l t d first n : Nat} {flag idle : Bool}

theorem AnswerReady.waitingScan (p : AnswerReady w e sig b (UserResources w) i r k x) :
    WaitingScan w e sig b k x (some i) 0x2070b2 := by
  have word := (by decide +kernel : ∀ j : Fin 16,
    (slotNum j).setWidth 32 = slotWord (some j)) i
  have live : field x i lm.procStateOff = 1 :=
    UInt32.toBitVec_inj.mp ((field_load x i (off := 688) (by decide)).symm.trans p.runnable)
  have sel := p.selected
  refine ⟨p.boot,p.covered,p.actual,p.edges,p.seen,sel.ready,.inl ⟨.inl rfl,sel.kernel⟩,
    sel.root,⟨p.active.trans word,p.peers.active.root,Schedule.installed_of_image sel.image _⟩,
    p.peers.owned.trans word,?_,sel.system,sel.image,sel.off,p.data,p.conditions.prior,
    fun _ _ => p.conditions.mxcsr,p.registered,p.common,p.resources,?_⟩
  · intro j eq
    obtain rfl := Option.some.inj eq
    exact .inl live
  intro j hj
  by_cases eq : j = i
  · subst j
    exact ⟨p.peers.active,p.caller⟩
  exact p.peers.peer j eq hj

theorem RetrySource.waitingScan (p : RetrySource w e sig b (UserResources w) k x) :
    WaitingScan w e sig b k x none 0x2071d0 :=
  ⟨p.boot,p.covered,p.actual,p.edges,p.seen,p.ready,.inl ⟨.inr ⟨rfl,rfl⟩,p.kernel⟩,
    p.cr3,p.root,p.unowned,fun _ eq => by contradiction,p.system,p.image,p.off,p.data,
    p.prior,fun _ eq => by contradiction,p.registered,p.common,p.resources,p.peers⟩

end Kernel.Proofs.Direct.RunGuardCold
