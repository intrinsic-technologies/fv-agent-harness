import Kernel.Proofs.ProcessFileSparseSegment
import Kernel.Proofs.ProcessFilesWriteLeafPlan
import Kernel.Proofs.ProcessFileRegularSchedule
import Kernel.Proofs.ProcessOutVectorInvariant
import Kernel.Proofs.FamilyVectorIOParkTyped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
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

theorem scalarRetryOf (writes : ProcessOutside.ScalarMoves (fun m r => P m → P r)) :
    Regular.RetryRow P 1 := by
  intro w e sig b u ret idle first n flag k x j a t h nr cov le user
  obtain ⟨ready,src⟩ := SlotModel.SysTransition.ParkHandler.writeEntry h nr
  obtain ⟨m,pos,path⟩ := writes (sig := sig) (k := j) (C := roundSlot first n ≠ 0)
    h.facts.boot.2.1 ready.world id src ready h.facts.segments (parkCode h.facts)
  obtain ⟨l,hi,long,steps,secure,mx,⟨res,kc⟩,keep⟩ :=
    writeSegmentAt path h.facts.available (SlotModel.SysTransition.ParkHandler.serviceRoot h)
      ready.world h.facts.actual cov le user
  have carries : Regular.Carries P (traceWith e sig b) j l := by
    unfold Regular.Carries
    rw [h.facts.actual]
    exact keep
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

theorem scalarRetry (moves : MovePlan)
    (keep : ∀ {m r}, P m → RamfsInv FsRun.poolWords m → Moved m r → P r) :
    Regular.RetryRow P 1 := by
  apply scalarRetryOf
  intro w e sig a i s ret k C he hw Ci src ready seg kc
  obtain ⟨n,pos,path⟩ := moves (C := C) (sig := sig) (k := k) he hw Ci src ready seg kc
  exact ⟨n,pos,path.weaken fun h => ⟨h.1,fun old => keep old src.tables.boot.fs h.2⟩⟩

theorem vectorRetry (writes : ProcessOutside.VectorMoves P) : Regular.RetryRow P 3 := by
  intro w e sig b u ret idle first n flag k x j a t h nr cov le user
  obtain ⟨ready,call,env,deep,fs,io⟩ := SlotModel.VectorIO.Writev.ParkHandler.writevEntry h nr
  obtain ⟨m,pos,path⟩ := writes (sig := sig) (j := j) (C := roundSlot first n ≠ 0)
    h.facts.boot.2.1 call env deep id ready h.facts.segments fs io (parkCode h.facts)
  obtain ⟨l,hi,long,steps,secure,mx,⟨res,kc⟩,keep⟩ :=
    writeSegmentAt path h.facts.available (SlotModel.SysTransition.ParkHandler.serviceRoot h)
      ready.world h.facts.actual cov le user
  have carries : Regular.Carries P (traceWith e sig b) j l := by
    unfold Regular.Carries
    rw [h.facts.actual]
    exact keep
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

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
