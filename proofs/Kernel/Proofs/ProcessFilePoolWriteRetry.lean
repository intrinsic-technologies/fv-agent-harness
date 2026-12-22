import Kernel.Proofs.ProcessFilePoolScheduler
import Kernel.Proofs.ProcessFilePoolWritePhysical
import Kernel.Proofs.ProcessFileSparseSegment
import Kernel.Proofs.FamilyVectorIOParkTyped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool.Writes
open ProcessFiles.WriteLeaf (writeSegmentAt)
open ProcessOutside.ScheduleProof (RetryCutOf)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open RunGuardCold (ParkHandler ParkReturn)
open SlotModel.SysTransition
open SlotModel.Schedule (roundSlot retrySp)
open SlotModel.VectorIO.Writev (writevKeptFrame writevRetryReturn)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a c : PlatformState} {u : Option (Fin 16)} {ret nr : Addr}
  {idle flag : Bool} {first n k j l m : Nat} {P : Ram → Prop}

private theorem retryReturn {Q : View → Prop}
    (h : ParkHandler w e sig b u ret idle first n flag k x j a)
    (elapsed : j + m ≤ l)
    (steps : Span e sig (ParkPaired w e sig b) j a l c)
    (secure : Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
      (SlotModel.HighCopy.PoolLog w) w e sig) j a l c)
    (mx : FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR)
    (res : SlotModel.HighCert.TrapResult (fun _ => False) w e a Q c)
    (kc : Direct.SysTransition.kernelCode c.cpu.CS)
    (out : SlotModel.FaultDispatch.RetryReturn w e (retrySp idle) a c)
    (fr : Frame WriteInputs a.cpu.external c.cpu.external)
    (driver : Frame RunService.DriverWord a.cpu.external c.cpu.external)
    (tab : FsRun.RuntimeTables w c.cpu.external)
    (ch : FsRun.SameChannels a.cpu.external c.cpu.external) :
    ParkReturn w e sig b u ret idle flag nr j a m l c := by
  have low := writeLowFrame fr
  have boot := writeBootFrame fr
  exact ParkReturn.ofEffects h.facts (steps.map fun _ _ _ _ _ hit => ParkRich.tick hit.1)
    elapsed out (SlotModel.HighCert.TrapSecure.priorBlock secure h.facts.prior) mx
    (fun v _ => peerFrameOf low boot v) (fun v => .inl (readState low v))
    (parkEffectsOf h.facts secure res.2.2.1 res.2.2.2.2.2.1 low boot driver tab ch)
    (readOrigin h.facts res kc boot)

private theorem saved {C : Prop} (path : Span e sig (policy.check w e sig C) j a l c)
    (eq : traceWith e sig b j = a) (cov : CoveredPrefix e sig b j) :
    Surviving (traceWith e sig b) j l := by
  obtain ⟨_,_,ticks⟩ := path.traced eq cov
  apply WhileLive.surviving
  intro _ fd o inode held
  exact IdentityByte.keeps (fun r lo hi => (ticks r lo hi).2) held

theorem scalarRetry : RetryCutOf Surviving atUser 1 := by
  intro w e sig b u ret idle first n flag k x j a t h nr cov le user
  obtain ⟨ready,src⟩ := SlotModel.SysTransition.ParkHandler.writeEntry h nr
  obtain ⟨m,pos,path⟩ := scalar (sig := sig) (k := j) (C := roundSlot first n ≠ 0)
    h.facts.boot.2.1 ready.world id src trivial ready h.facts.segments (parkCode h.facts)
  have normal := path.path.history.map
    (Q := ProcessOutside.OutSeg w e sig (roundSlot first n ≠ 0) (SlotModel.HighCopy.PoolLog w))
    fun _ _ _ _ _ hit => hit.1
  obtain ⟨l,hi,long,steps,secure,mx,history,_,⟨res,kc⟩,_⟩ :=
    writeSegmentAt normal h.facts.available (SlotModel.SysTransition.ParkHandler.serviceRoot h)
      ready.world h.facts.actual cov le user
  have carries := saved history h.facts.actual (cov.mono le)
  rcases Nat.eq_or_lt_of_le hi with rfl | before
  · exact .inl carries
  refine .inr ⟨m,l,traceWith e sig b l,by omega,before,carries,retryReturn h long steps secure mx res kc
    (writeRetryReturn (retrySp_cases idle) h.facts.back src res)
    (writeKeptFrame src res) (writeDriverFrame src res) ?_ ?_⟩
  · obtain ⟨y,out,rel,_⟩ := res.2.2.2.2.2.2
    exact (out.tables src).1.frame (rel.mem.mono fun _ hp =>
      Direct.HighCert.Support.inputs _ (FsRun.Records.input hp))
  obtain ⟨y,out,rel,_⟩ := res.2.2.2.2.2.2
  exact (out.tables src).2.trans (FsRun.TableBytes.channels (rel.mem.mono fun _ hp =>
    Direct.HighCert.Support.inputs _ (FsRun.Records.input (FsRun.TableBytes.records hp))))

theorem vectorRetry : RetryCutOf Surviving atUser 3 := by
  intro w e sig b u ret idle first n flag k x j a t h nr cov le user
  obtain ⟨ready,call,env,deep,fs,io⟩ := SlotModel.VectorIO.Writev.ParkHandler.writevEntry h nr
  obtain ⟨m,pos,path⟩ := vector (sig := sig) (j := j) (C := roundSlot first n ≠ 0)
    h.facts.boot.2.1 call env deep id trivial ready h.facts.segments fs io (parkCode h.facts)
  have normal := path.path.history.map
    (Q := ProcessOutside.OutSeg w e sig (roundSlot first n ≠ 0) (SlotModel.HighCopy.PoolLog w))
    fun _ _ _ _ _ hit => hit.1
  obtain ⟨l,hi,long,steps,secure,mx,history,_,⟨res,kc⟩,_⟩ :=
    writeSegmentAt normal h.facts.available (SlotModel.SysTransition.ParkHandler.serviceRoot h)
      ready.world h.facts.actual cov le user
  have carries := saved history h.facts.actual (cov.mono le)
  rcases Nat.eq_or_lt_of_le hi with rfl | before
  · exact .inl carries
  obtain ⟨y,out,rel,_⟩ := res.2.2.2.2.2.2
  have mem : Frame Inputs y.ram (view (traceWith e sig b l)).ram :=
    rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp
  have driver : Frame RunService.DriverWord a.cpu.external (traceWith e sig b l).cpu.external :=
    fun p hp => (mem p hp.input).trans (out.drv p hp.range)
  exact .inr ⟨m,l,traceWith e sig b l,by omega,before,carries,retryReturn h long steps secure mx res kc
    (writevRetryReturn (retrySp_cases idle) h.facts.back res) (writevKeptFrame res) driver
    (out.tables.frame (mem.mono fun _ hp => FsRun.Records.input hp))
    (out.chan.trans (FsRun.TableBytes.channels (mem.mono fun _ hp =>
      FsRun.Records.input (FsRun.TableBytes.records hp))))⟩

end Kernel.Proofs.Direct.ProcessFilePool.Writes
