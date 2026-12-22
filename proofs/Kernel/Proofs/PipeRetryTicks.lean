import Kernel.Proofs.PipeRetryHandler

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution
open ProcessPipeCall SlotModel SlotModel.SysTransition
open SlotModel.Schedule (roundSlot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

def ParkRetention : Prop :=
  ∀ {w e sig k a c o base J},
    SlotModel.HighCert.TrapSecure (fun _ => False) J w e sig k a c o → valid w →
    StoresAvoid (NonRow ParkKeep) e sig k a → Registry.PC.skip a →
    (FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR) →
    (∀ p v, J p v → ¬ Direct.HighCert.Dma p) → (∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) →
    ParkStep w e sig base k a c o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {idle flag wr : Bool} {first n d t m : Nat} {P : Check} {Q : Resume.Post}

def WithPark (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (P : Check) : Check :=
  fun v y z o => P v y z o ∧ RunGuardCold.ParkTick w e sig b v y z o

theorem parkPlan (keep : ParkRetention)
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag d x t a)
    (path : Resume.PlanCost e sig P m t a Q)
    (raw : ∀ v y z o, P v y z o →
      CodeCheck (fun _ => False) (handlerStores w (roundSlot first n) wr) w e sig
        (WithRx (TameKcR (roundSlot first n ≠ 0) (NonRow PhysKeep) e sig)) v y z o) :
    Resume.PlanCost e sig (WithPark w e sig b P) m t a Q := by
  have hw := h.facts.boot.1
  have dma : ∀ p v, handlerStores w (roundSlot first n) wr p v → ¬ Direct.HighCert.Dma p := by
    cases wr with
    | false => exact slotStores_dma
    | true => exact fun _ v hp => PoolLog.not_dma (v := v) hp
  have nic : ∀ p v, handlerStores w (roundSlot first n) wr p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
    cases wr with
    | false => exact slotStores_nic hw
    | true => exact fun _ v hp => PoolLog.not_nic hw (v := v) hp
  have carried := SlotModel.SysTransition.costCarry
    (X := fun v y _ _ => BootPair.ModelReplay w e sig v y ∧ y.cpu.CR3 = a.cpu.CR3)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = a.cpu.CR3)
    path ⟨h.facts.available,rfl⟩ (fun _ chk cur => by
      have step := (raw _ _ _ _ chk).control.1
      exact ⟨⟨step.modelReplay cur.1,cur.2⟩,step.retain cur.1,step.kept.root.trans cur.2⟩)
  refine (carried.weaken (S := Q) fun done => done.1).map ?_
  rintro v y z o _ ⟨hit,replay,root⟩
  have chk := raw _ _ _ _ hit
  have step := chk.control.1
  have avoid : StoresAvoid (NonRow ParkKeep) e sig v y :=
    fun q value mem hp => chk.check.1.1.1 q value mem ⟨ParkKeep.phys hp.1,hp.2⟩
  have parked := keep (base := b) step hw avoid chk.skip chk.check.1.1.2 dma nic
  have reads : ReadsAt e sig v y := by
    by_cases zero : roundSlot first n = 0
    · exact reads_service fun i act => ParkHandler.serviceRoot h zero i (by
        rw [(SlotModel.Kept.raise y (sig v)).root,root] at act
        exact act)
    exact chk.check.1.2 zero
  exact ⟨hit,⟨⟨step.priv.1,chk.control.2,step.run,replay,.inl step.live.uart⟩,
    trap_guard_at step reads⟩,parked.rest,parked.roles,parked.skip,parked.cpu,parked.channel⟩

end Kernel.Proofs.Direct.PipeRetry
