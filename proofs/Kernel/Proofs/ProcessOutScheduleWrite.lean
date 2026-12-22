import Kernel.Proofs.ProcessOutSchedulePlan
import Kernel.Proofs.ProcessOutVectorPlan
import Kernel.Proofs.FamilyVectorIOParkTyped
import Kernel.Proofs.ScheduleRunQueueRetryIO
import Kernel.Proofs.ProcessRingsParkStep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunGuardCold (ParkHandler ParkReturn)
open SlotModel.SysTransition
open SlotModel.Schedule (roundSlot retrySp)
open SlotModel.VectorIO.Writev (writevKeptFrame writevRetryReturn)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a c : PlatformState} {u : Option (Fin 16)} {ret nr : Addr}
  {idle flag : Bool} {first n k j l m : Nat}

theorem writeSpan (h : ParkHandler w e sig b u ret idle first n flag k x j a)
    (path : Span e sig (WriteCheck w e sig (roundSlot first n ≠ 0)) j a l c) :
    Span e sig (ParkRich w e sig b) j a l c := by
  have hw := h.facts.boot.1
  suffices restricted w c.cpu.external ∧ c.cpu.CR3 = a.cpu.CR3 ∧
      Span e sig (ParkRich w e sig b) j a l c from this.2.2
  refine path.fold (fun r y => restricted w y.cpu.external ∧ y.cpu.CR3 = a.cpu.CR3 ∧
    Span e sig (ParkRich w e sig b) j a r y) ⟨h.facts.available,rfl,.zero _ _⟩ ?_
  rintro r d y o ⟨mem,root,prior⟩ edge ⟨hit,_⟩
  have secure := hit.1.1.1
  have read : ReadsAt e sig r d := by
    by_cases zero : roundSlot first n = 0
    · apply reads_service
      intro v act
      rw [(SlotModel.Kept.raise d (sig r)).root,root] at act
      exact SlotModel.SysTransition.ParkHandler.serviceRoot h zero v act
    exact hit.1.2.2 zero
  exact ⟨secure.retain mem,secure.kept.root.trans root,prior.snoc edge
    ⟨⟨⟨secure.priv.1,hit.1.1.2,secure.run,secure.modelReplay mem,.inl secure.live.uart⟩,
        trap_guard_at secure read⟩,
      NonRow.parkStep secure hw hit.1.2.1.1 hit.2 hit.1.2.1.2
        (fun _ _ hp => PoolLog.not_dma hp) (fun _ _ hp => PoolLog.not_nic hw hp)⟩⟩

theorem finishWrite {Q : View → Prop}
    (h : ParkHandler w e sig b u ret idle first n flag k x j a)
    (path : Span e sig (WriteCheck w e sig (roundSlot first n ≠ 0)) j a l c)
    (elapsed : j + m ≤ l) (res : SlotModel.HighCert.TrapResult (fun _ => False) w e a Q c)
    (kc : Direct.SysTransition.kernelCode c.cpu.CS)
    (out : SlotModel.FaultDispatch.RetryReturn w e (retrySp idle) a c)
    (fr : Frame WriteInputs a.cpu.external c.cpu.external)
    (driver : Frame RunService.DriverWord a.cpu.external c.cpu.external)
    (tab : FsRun.RuntimeTables w c.cpu.external)
    (ch : FsRun.SameChannels a.cpu.external c.cpu.external) :
    ParkReturn w e sig b u ret idle flag nr j a m l c := by
  have rich := writeSpan h path
  have secure : Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
      (SlotModel.HighCopy.PoolLog w) w e sig) j a l c :=
    path.map fun _ _ _ _ _ hit => hit.1.1.1.1
  have low := writeLowFrame fr
  have boot := writeBootFrame fr
  exact ParkReturn.ofEffects h.facts (rich.map fun _ _ _ _ _ hit => hit.tick) elapsed out
    (SlotModel.HighCert.TrapSecure.priorBlock secure h.facts.prior) (ParkRich.mxcsr rich)
    (fun v _ => peerFrameOf low boot v) (fun v => .inl (readState low v))
    (parkEffectsOf h.facts secure res.2.2.1 res.2.2.2.2.2.1 low boot driver tab ch)
    (readOrigin h.facts res kc boot)

variable (targets : ∀ {w e sig b u ret idle first n flag k x j a},
  ParkHandler w e sig b u ret idle first n flag k x j a →
  WriteTargets a.cpu.external (roundSlot first n))

include targets in
theorem scalarRetry (writes : WritePlan) : RetryCut 1 := by
  intro w e sig b u ret idle first n flag k x j a t h nr _ le
  obtain ⟨ready,src⟩ := SlotModel.SysTransition.ParkHandler.writeEntry h nr
  obtain ⟨m,pos,plan⟩ := writes (sig := sig) (k := j) (C := roundSlot first n ≠ 0)
    h.facts.boot.2.1 ready.world id src (targets h) ready h.facts.segments (parkCode h.facts)
  rcases throughPlan plan (fun _ hit => hit.2) h.facts.actual h.facts.covered le with
    done | ⟨l,c,elapsed,hi,keep,path,_,⟨res,kc⟩,_⟩
  · exact .inl done
  refine .inr ⟨m,l,c,by omega,hi,keep,finishWrite h path elapsed res kc
    (writeRetryReturn (retrySp_cases idle) h.facts.back src res)
    (writeKeptFrame src res) (writeDriverFrame src res) ?_ ?_⟩
  · obtain ⟨y,out,rel,_⟩ := res.2.2.2.2.2.2
    exact (out.tables src).1.frame (rel.mem.mono fun _ hp =>
      Direct.HighCert.Support.inputs _ (FsRun.Records.input hp))
  obtain ⟨y,out,rel,_⟩ := res.2.2.2.2.2.2
  exact (out.tables src).2.trans (FsRun.TableBytes.channels (rel.mem.mono fun _ hp =>
    Direct.HighCert.Support.inputs _ (FsRun.Records.input (FsRun.TableBytes.records hp))))

include targets in
theorem vectorRetry (writes : VectorPlan) : RetryCut 3 := by
  intro w e sig b u ret idle first n flag k x j a t h nr _ le
  obtain ⟨ready,call,env,deep,fs,io⟩ := SlotModel.VectorIO.Writev.ParkHandler.writevEntry h nr
  obtain ⟨m,pos,plan⟩ := writes (sig := sig) (j := j) (C := roundSlot first n ≠ 0)
    h.facts.boot.2.1 call env deep id (targets h) ready h.facts.segments fs io (parkCode h.facts)
  rcases throughPlan plan (fun _ hit => hit.2) h.facts.actual h.facts.covered le with
    done | ⟨l,c,elapsed,hi,keep,path,_,res,kc⟩
  · exact .inl done
  obtain ⟨y,out,rel,_⟩ := res.2.2.2.2.2.2
  have mem : Frame Inputs y.ram (view c).ram :=
    rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp
  have driver : Frame RunService.DriverWord a.cpu.external c.cpu.external :=
    (out.drv.mono fun _ hp => by
      have r := hp.range
      exact ⟨r.1,r.2⟩).trans (mem.mono fun _ hp => hp.input)
  exact .inr ⟨m,l,c,by omega,hi,keep,finishWrite h path elapsed res kc
    (writevRetryReturn (retrySp_cases idle) h.facts.back res) (writevKeptFrame res) driver
    (out.tables.frame (mem.mono fun _ hp => FsRun.Records.input hp))
    (out.chan.trans (FsRun.TableBytes.channels (mem.mono fun _ hp =>
      FsRun.Records.input (FsRun.TableBytes.records hp))))⟩

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
