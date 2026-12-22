import Kernel.Proofs.ProcessOutScheduleFrames
import Kernel.Proofs.ScheduleRunQueueRetryIO
import Kernel.Proofs.ProcessRingsParkStep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Read
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunGuardCold (ParkHandler ParkReturn)
open SlotModel.SysTransition
open SlotModel.Schedule (roundSlot retrySp)
open SlotModel.VectorIO (readvLowFrame readvHighFrame readvPreserved readvEffects readvRetryReturn area_highV)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a c : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {idle flag : Bool} {first n k j l : Nat}

theorem park (h : ParkHandler w e sig b u ret idle first n flag k x j a)
    (path : Span e sig (Tick w e sig (roundSlot first n ≠ 0) (roundSlot first n)) j a l c) :
    Span e sig (ParkRich w e sig b) j a l c := by
  have hw := h.facts.boot.1
  suffices restricted w c.cpu.external ∧ c.cpu.CR3 = a.cpu.CR3 ∧
      Span e sig (ParkRich w e sig b) j a l c from this.2.2
  refine path.fold (fun r y => restricted w y.cpu.external ∧ y.cpu.CR3 = a.cpu.CR3 ∧
    Span e sig (ParkRich w e sig b) j a r y) ⟨h.facts.available,rfl,.zero _ _⟩ ?_
  rintro r d y o ⟨mem,root,prior⟩ edge ⟨raw,_⟩
  have hit := CodeCheck.dropSlot raw
  have secure := hit.1.1.1
  have read : ReadsAt e sig r d := by
    by_cases zero : roundSlot first n = 0
    · apply reads_service
      intro v act
      rw [(SlotModel.Kept.raise d (sig r)).root,root] at act
      exact SlotModel.SysTransition.ParkHandler.serviceRoot h zero v act
    exact hit.1.2.1.2 zero
  exact ⟨secure.retain mem,secure.kept.root.trans root,prior.snoc edge
    ⟨⟨⟨secure.priv.1,hit.1.1.2,secure.run,secure.modelReplay mem,.inl secure.live.uart⟩,
        trap_guard_at secure read⟩,
      NonRow.parkStep secure hw
        (fun p v mem hp => hit.1.2.1.1.1 p v mem (NonRow.phys0 (NonRow.phys hp)))
        hit.2 hit.1.2.1.1.2
        slotStores_dma (slotStores_nic hw)⟩⟩

theorem secureSpan {C : Prop} {i : Fin 16}
    (path : Span e sig (Tick w e sig C i) j a l c) :
    Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
      (SlotModel.UserCopy.Bulk.slotStores true i) w e sig) j a l c :=
  path.map fun _ _ _ _ _ hit => hit.1.1.1.1

theorem scalarFrames (reads : ScalarPlan) : FramedRetry Fields 0 := by
  intro w e sig b u ret idle first n flag k x j a h nr
  have st := retrySp_cases idle
  obtain ⟨ready,call,stk,ctx,fs,arg⟩ := SlotModel.SysTransition.ParkHandler.readEntry h nr
  obtain ⟨m,pos,plan⟩ := reads (C := roundSlot first n ≠ 0) (sig := sig) (j := j)
    h.facts.boot.2.1 ready h.facts.segments id call stk ctx fs arg (by decide) (parkCode h.facts)
  refine ⟨m,pos,(plan.history.map (Q := KeptTick Fields) fun _ _ _ _ _ hit => hit.2).weaken ?_⟩
  rintro l c ⟨path,elapsed,res,kc⟩
  have rich := park h path
  have secure := secureSpan path
  have low := readLowFrame st res
  have high := readHighFrame st res
  exact ParkReturn.ofEffects h.facts (rich.map fun _ _ _ _ _ hit => hit.tick) elapsed
    (readRetryReturn st h.facts.back res) (SlotModel.HighCert.TrapSecure.priorBlock secure h.facts.prior)
    (ParkRich.mxcsr rich) (fun v _ => readPreserved low high v) (fun v => .inl (readState low v))
    (readEffects h.facts st secure res)
    (readOrigin h.facts res kc fun p hp => high p (area_high hp))

theorem vectorFrames (reads : VectorPlan) : FramedRetry Fields 2 := by
  intro w e sig b u ret idle first n flag k x j a h nr
  have st := retrySp_cases idle
  obtain ⟨ready,call,env,fs,pool⟩ := SlotModel.VectorIO.ParkHandler.readvEntry h nr
  obtain ⟨m,pos,plan⟩ := reads (C := roundSlot first n ≠ 0) (sig := sig) (j := j)
    h.facts.boot.2.1 call env id ready h.facts.segments fs pool (parkCode h.facts)
  refine ⟨m,pos,(plan.history.map (Q := KeptTick Fields) fun _ _ _ _ _ hit => hit.2).weaken ?_⟩
  rintro l c ⟨path,elapsed,res,kc⟩
  have rich := park h path
  have secure := secureSpan path
  have low := readvLowFrame st res
  have high := readvHighFrame st res
  exact ParkReturn.ofEffects h.facts (rich.map fun _ _ _ _ _ hit => hit.tick) elapsed
    (readvRetryReturn st h.facts.back (SlotModel.VectorIO.TrapResult.done res))
    (SlotModel.HighCert.TrapSecure.priorBlock secure h.facts.prior) (ParkRich.mxcsr rich)
    (fun v _ => readvPreserved low high v) (fun v => .inl (readState low v))
    (readvEffects h.facts st secure res)
    (readOrigin h.facts res kc fun p hp => high p (area_highV hp))

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Read
