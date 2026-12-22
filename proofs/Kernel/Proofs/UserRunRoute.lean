import Kernel.Proofs.RunGuardOrigin
import Kernel.Proofs.UserRunMappedRing
import Kernel.Proofs.UserRunDirect

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (AtDispatchEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b x : PlatformState} {i : Fin 16} {ip : Addr} {later : Invariant}

theorem Route.ringCases (driver : Assembly.Driver (Route later))
    (p : RunSecurity.At Assembly.ExecutionInvariant w e sig b k x) (user : x.cpu.CPL = 3)
    (active : c6iMetalLayout.activeSlotOfCR3 x.cpu.CR3 = some i) :
    RunSecurity.RingContract w e sig b k x i awsInterruptProfile ∨
      (Assembly.Here w e sig b k x ∧ Assembly.User w e sig b k x i ∧
        UserRun.Remaining i e (raiseSignal (sig k) x) ∧
        ¬ userMappedByte x.cpu.external x.cpu.RIP.toNat 0xb8 i ∧
        ¬ (userMappedByte x.cpu.external x.cpu.RIP.toNat 0x0f i ∧
           userMappedByte x.cpu.external (x.cpu.RIP + 1).toNat 5 i) ∧
        ((i = 0 ∧ Assembly.Chosen FirstStop w e sig b k x ∧ ¬ RequestBytes x) ∨
          later w e sig b k x)) := by
  rcases Assembly.localRingCases p user active with ⟨ring,_⟩ | ⟨rem,mov,call⟩
  · exact .inl ring
  obtain ⟨here,s,_⟩ := driver.userAt p user
  refine .inr ⟨here,Assembly.userSlot p user active,rem,mov,call,?_⟩
  cases s with
  | paging pg =>
    have bad := pg.atCold.reached.hb.core.priv.symm.trans user
    contradiction
  | first start =>
    have eq := Option.some.inj (active.symm.trans start.1.cpu.ready.slot.active)
    subst i
    exact .inl ⟨rfl,start,fun code => mov code.1⟩
  | running src code =>
    have eq := Option.some.inj (active.symm.trans src.user.cpu.ready.slot.active)
    subst i
    exact False.elim (code.elim (fun h => mov h.1) (fun h => call h.2))
  | handler _ _ _ trip =>
    rw [trip.landing.1] at user
    contradiction
  | issued h =>
    have bad := h.issued.call.landed.core.priv.symm.trans user
    contradiction
  | next h => exact .inr h

end Kernel.Proofs.Direct.RunGuardCold
