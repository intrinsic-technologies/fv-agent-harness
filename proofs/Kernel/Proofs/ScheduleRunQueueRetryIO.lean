import Kernel.Proofs.AssemblyRetryCarry
import Kernel.Proofs.FamilyVectorsPollReap
import Kernel.Proofs.FamilyWait4SlotKeep
import Kernel.Proofs.SysTransitionWriteParkTypedServiceAccess
import Kernel.Proofs.FamilyVectorIOReadParkServiceAccess
import Kernel.Proofs.FamilyVectorIOWriteFilter
import Kernel.Proofs.ScheduleRunParkLocalLoad
import Kernel.Proofs.SysTransitionParkTypedServiceAccess

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.NetRun.DenialVisit (VisitInvariant AtCut WaitSlotAt ServiceCut)
open Kernel.Proofs.Direct.RunGuardCold (ParkHandler ParkReturn PhysicalParkTick ReapStable)
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def RetryAtIO (nr : Addr) : Prop :=
  ∀ {w e sig b start u ret idle first n flag k x j a},
    AtCut VisitInvariant w e sig b start j a →
    ParkHandler w e sig b u ret idle first n flag k x j a →
    RunGuardCold.ParkPrefix first n x.cpu.external →
    procWord (roundSlot first n) x.cpu.external 14 = nr →
    WaitSlotAt (roundSlot first n) a →
    (roundSlot first n = 0 → nr.toNat ∈ [0,1,2,3,30] →
      Transport.blockedRetry FsRun.lm pin (traceWith e sig b) j) →
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (PhysicalParkTick VisitInvariant w e sig b) m j a
      (fun l y => ParkReturn w e sig b u ret idle flag nr j a m l y ∧ RetryMemory a y ∧
        Frame (Window 0x62a9e4 8) a.cpu.external y.cpu.external)

theorem RetryAtIO.ioOf {nr : Addr} (Jf : InitialWorld → Fin 16 → Addr → UInt8 → Prop)
    (nic : ∀ {w : InitialWorld} {i : Fin 16}, valid w → ∀ p v, Jf w i p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
    (mem : nr.toNat ∈ [0,1,2,3,30])
    (plan : ∀ {w e sig b u ret idle first n flag k x j a},
      RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a →
      procWord (roundSlot first n) x.cpu.external 14 = nr →
      ∃ m, 0 < m ∧ Resume.PlanCost e sig
        (VecParkTickS0 w e sig b (roundSlot first n) (Jf w (roundSlot first n)) j a) m j a
        (fun l y => ParkReturn w e sig b u ret idle flag nr j a m l y ∧
          Frame ReapStable a.cpu.external y.cpu.external ∧ Frame (Window 0x62a9e4 8) a.cpu.external y.cpu.external)) :
    RetryAtIO nr := by
  intro w e sig b start u ret idle first n flag k x j a cut h prev nrEq _ service
  obtain ⟨m,pos,pl⟩ := plan h nrEq
  have act := cut.actual
  subst a
  have keep := pl.weaken (S := fun l y => ParkReturn w e sig b u ret idle flag nr j (traceWith e sig b j) m l y ∧
      RetryMemory (traceWith e sig b j) y ∧
        Frame (Window 0x62a9e4 8) (traceWith e sig b j).cpu.external y.cpu.external)
    fun out => ⟨out.1,RetryMemory.ofFrame out.2.1,out.2.2⟩
  refine ⟨m,pos,(parkPhysicalRows cut.boot cut.covered
    (fun _ le inside => .inr ⟨w,u,ret,idle,first,n,flag,k,x,j,_,h,prev,le,inside⟩)
    h.facts.common.device h.facts.registered
    cut.balance (cut.extra h.facts.seen).calibrated cut.held keep
    (fun hit => ⟨CodeCheck.dropReadsX (CodeCheck.dropSlot (ReadRowCheck.body
      (ReadRowCheck.narrow hit.1.1))),hit.2⟩)
    (fun hit => ReadRowCheck.rows hit.1.1) (nic cut.boot.1)
    (fun cov span edge hit => ?_)).map fun _ _ _ _ _ hit => ⟨hit.1,hit.2.2.1⟩⟩
  by_cases zero : roundSlot first n = 0
  · exact .inr (.inl (NetRun.ServiceRetry.ofSpan h zero (.inl prev) span
      fun path => (vecSlot0Blocked h (service zero mem) path).2.2))
  · have back := spanBacked (fun hit => (CodeCheck.control (ReadRowCheck.body hit.1.1)).1) span
      h.facts.back
    exact edgeAccess ((CodeCheck.control (ReadRowCheck.body hit.1.1)).1.priv.1)
      (SlotEdge.protected cut.boot rfl edge (CodeCheck.slotEdge (ReadRowCheck.body hit.1.1)) zero back)

variable {mm nn : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem txOfReadHigh (high : Frame ReadKeptHigh mm nn) : Frame (Window 0x62a9e4 8) mm nn :=
  high.mono fun p hp => by
    unfold Window at hp
    exact ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),by omega,by omega,by omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem txOfReadvHigh (high : Frame VectorIO.ReadvKeptHigh mm nn) : Frame (Window 0x62a9e4 8) mm nn :=
  high.mono fun p hp => by
    unfold Window at hp
    exact ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),by omega,by omega,by omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem txOfFilter (fr : Frame DwordCompare.Write.FilterDriverWindow mm nn) :
    Frame (Window 0x62a9e4 8) mm nn :=
  fr.mono fun p hp => by
    unfold Window at hp
    exact ⟨by omega,by omega⟩

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j : Nat} {a b c : PlatformState} {i : Fin 16} {s ret : Addr} {D : Addr → Prop}

theorem readParkCaseTypedS0IO {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n k : Nat}
    {x : PlatformState} (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (Schedule.roundSlot first n) x.cpu.external 14 = 0) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig
      (VecParkTickS0 w e sig b (Schedule.roundSlot first n)
        (UserCopy.Bulk.slotStores true (Schedule.roundSlot first n)) j a) m j a
      (fun l y => RunGuardCold.ParkReturn w e sig b u ret idle flag 0 j a m l y ∧
        Frame RunGuardCold.ReapStable a.cpu.external y.cpu.external ∧ Frame (Window 0x62a9e4 8) a.cpu.external y.cpu.external) := by
  have st := retrySp_cases idle
  obtain ⟨ready,call,stk,ctx,fs,arg⟩ := ParkHandler.readEntry h nr
  have kc0 := parkCode h.facts
  obtain ⟨m,pos,plan⟩ := readTrapPlanXKS0 (C := Schedule.roundSlot first n ≠ 0) (sig := sig) (j := j)
    h.facts.boot.2.1 ready h.facts.segments id call stk ctx fs arg (by decide) kc0
  have lifted := vecStrongS0 h ready.world slotStores_dma (slotStores_nic ready.world) rfl plan
  refine ⟨m,pos,lifted.history.weaken ?_⟩
  rintro l c ⟨path,_,⟨secure,mx⟩,elapsed,res,kc⟩
  have low := readLowFrame st res
  have high := readHighFrame st res
  refine ⟨RunGuardCold.ParkReturn.ofEffects h.facts (path.map fun _ _ _ _ _ hit => hit.2.1) elapsed
    (readRetryReturn st h.facts.back res) (HighCert.TrapSecure.priorBlock secure h.facts.prior) mx
    (fun v _ => readPreserved low high v) (fun v => .inl (readState low v))
    (readEffects h.facts st secure res)
    (readOrigin h.facts res kc fun p hp => high p (area_high hp)),readReapOfFrames low high,txOfReadHigh high⟩

theorem writeParkCaseTypedS0IO {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n k : Nat}
    {x : PlatformState} (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (Schedule.roundSlot first n) x.cpu.external 14 = 1) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig
      (VecParkTickS0 w e sig b (Schedule.roundSlot first n) (HighCopy.PoolLog w) j a) m j a
      (fun l y => RunGuardCold.ParkReturn w e sig b u ret idle flag 1 j a m l y ∧
        Frame RunGuardCold.ReapStable a.cpu.external y.cpu.external ∧ Frame (Window 0x62a9e4 8) a.cpu.external y.cpu.external) := by
  have st := retrySp_cases idle
  obtain ⟨ready,src⟩ := ParkHandler.writeEntry h nr
  have hw := ready.world
  have kc0 := parkCode h.facts
  obtain ⟨m,pos,plan⟩ := writeTrapPlanSK0 (C := Schedule.roundSlot first n ≠ 0) (sig := sig) (k := j)
    h.facts.boot.2.1 hw id src ready h.facts.segments kc0
  have lifted := vecStrongS0 h hw (fun _ _ hp => PoolLog.not_dma hp) (fun _ _ hp => PoolLog.not_nic hw hp)
    rfl plan
  refine ⟨m,pos,lifted.history.weaken ?_⟩
  rintro l c ⟨path,_,⟨secure,mx⟩,elapsed,res,kc⟩
  have fr := writeKeptFrame src res
  have low := writeLowFrame fr
  have boot := writeBootFrame fr
  have driver := writeDriverFrame src res
  have kb : Kept a c := res.2.2.1
  have backing : Direct.HighCert.Backing a.cpu.external c.cpu.external := res.2.2.2.2.2.1
  obtain ⟨y,out,rel,_⟩ := res.2.2.2.2.2.2
  have mem : Frame Inputs y.ram (view c).ram :=
    rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp
  have tab : FsRun.RuntimeTables w c.cpu.external :=
    (out.tables src).1.frame (mem.mono fun _ hp => FsRun.Records.input hp)
  have ch : FsRun.SameChannels a.cpu.external c.cpu.external :=
    (out.tables src).2.trans
      (FsRun.TableBytes.channels (mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp)))
  refine ⟨RunGuardCold.ParkReturn.ofEffects h.facts (path.map fun _ _ _ _ _ hit => hit.2.1) elapsed
    (writeRetryReturn st h.facts.back src res) (HighCert.TrapSecure.priorBlock secure h.facts.prior) mx
    (fun v _ => peerFrameOf low boot v) (fun v => .inl (readState low v))
    (parkEffectsOf h.facts secure kb backing low boot driver tab ch)
    (readOrigin h.facts res kc boot),
    reapOfFrames low ((writeFilterFrame src res).mono fun q hq => by
      unfold Window at hq
      exact ⟨hq.1,by omega⟩),
    txOfFilter (writeFilterFrame src res)⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool}
  {first n k j : Nat}

theorem readvParkCaseS0IO
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : SysTransition.procWord (Schedule.roundSlot first n) x.cpu.external 14 = 2) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig
      (SysTransition.VecParkTickS0 w e sig b (Schedule.roundSlot first n)
        (UserCopy.Bulk.slotStores true (Schedule.roundSlot first n)) j a) m j a
      (fun l y => RunGuardCold.ParkReturn w e sig b u ret idle flag 2 j a m l y ∧
        Frame RunGuardCold.ReapStable a.cpu.external y.cpu.external ∧ Frame (Window 0x62a9e4 8) a.cpu.external y.cpu.external) := by
  have st := SysTransition.retrySp_cases idle
  have hw := (ParkHandler.readvEntry h nr).1.world
  obtain ⟨m,pos,typed⟩ := readvParkTypedS0 h nr
  have plan := SysTransition.vecStrongS0 h hw SysTransition.slotStores_dma
    (SysTransition.slotStores_nic hw) rfl typed
  refine ⟨m,pos,plan.history.weaken ?_⟩
  rintro l c ⟨path,_,⟨secure,mx⟩,elapsed,res,kc⟩
  have low := readvLowFrame st res
  have high := readvHighFrame st res
  have filter : Frame (Window 0x62a9c0 22) a.cpu.external c.cpu.external :=
    high.mono fun p hp => by
      have inp := (RunGuardCold.ReapStable.input (.inl hp))
      unfold Window at hp
      exact ⟨inp,by omega,by omega,by omega⟩
  exact ⟨RunGuardCold.ParkReturn.ofEffects h.facts (path.map fun _ _ _ _ _ hit => hit.2.1) elapsed
    (readvRetryReturn st h.facts.back (TrapResult.done res))
    (HighCert.TrapSecure.priorBlock secure h.facts.prior) mx
    (fun v _ => readvPreserved low high v) (fun v => .inl (SysTransition.readState low v))
    (readvEffects h.facts st secure res)
    (SysTransition.readOrigin h.facts res kc fun p hp => high p (area_highV hp)),
    SysTransition.reapOfFrames low filter,SysTransition.txOfReadvHigh high⟩

end Kernel.Proofs.Direct.SlotModel.VectorIO

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool}
  {first n k j : Nat}

theorem writevTxFrameF {t : Addr} {c : PlatformState}
    (res : HighCert.TrapResult (fun _ => False) w e a (WritevDoneF w t ret (view a)) c) :
    Frame (Window 0x62a9e4 8) a.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,_,_,_,y,out,rel,_⟩ := res
  have sub {p : Addr} (hp : Window 0x62a9e4 8 p) : DwordCompare.Write.FilterDriverWindow p := by
    unfold Window at hp
    unfold DwordCompare.Write.FilterDriverWindow
    exact ⟨by omega,by omega⟩
  exact (out.drv.mono fun _ hp => sub hp).trans
    (rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ (driverInF (sub hp)))

theorem writevParkCaseS0IO
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : SysTransition.procWord (Schedule.roundSlot first n) x.cpu.external 14 = 3) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig
      (SysTransition.VecParkTickS0 w e sig b (Schedule.roundSlot first n) (HighCopy.PoolLog w) j a) m j a
      (fun l y => RunGuardCold.ParkReturn w e sig b u ret idle flag 3 j a m l y ∧
        Frame RunGuardCold.ReapStable a.cpu.external y.cpu.external ∧ Frame (Window 0x62a9e4 8) a.cpu.external y.cpu.external) := by
  have st := SysTransition.retrySp_cases idle
  have hw := (ParkHandler.writevEntry h nr).1.world
  obtain ⟨m,pos,typed⟩ :=
    RxLocalF.Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocalS0.Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocal0.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.writevParkTypedOf
      writeFileCallsPhys h nr
  have plan := SysTransition.vecStrongS0 h hw (fun _ _ hp => SysTransition.PoolLog.not_dma hp)
    (fun _ _ hp => SysTransition.PoolLog.not_nic hw hp) rfl typed
  refine ⟨m,pos,plan.history.weaken ?_⟩
  rintro l c ⟨path,_,⟨secure,mx⟩,elapsed,res,kc⟩
  have fr := RxLocalF.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.writevKeptFrame res
  have low := SysTransition.writeLowFrame fr
  have boot := SysTransition.writeBootFrame fr
  have driver := writevDriverFrameF res
  have filter := writevFilterFrameF res
  have kb : Kept a c := res.2.2.1
  have backing : Direct.HighCert.Backing a.cpu.external c.cpu.external := res.2.2.2.2.2.1
  obtain ⟨y,out,rel,_⟩ := res.2.2.2.2.2.2
  have mem : Frame Inputs y.ram (view c).ram :=
    rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp
  have tab : Direct.FsRun.RuntimeTables w c.cpu.external :=
    out.tables.frame (mem.mono fun _ hp => Direct.FsRun.Records.input hp)
  have ch : Direct.FsRun.SameChannels a.cpu.external c.cpu.external :=
    out.chan.trans (Direct.FsRun.TableBytes.channels (mem.mono fun _ hp =>
      Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp)))
  exact ⟨RunGuardCold.ParkReturn.ofEffects h.facts (path.map fun _ _ _ _ _ hit => hit.2.1) elapsed
    (RxLocalF.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.writevRetryReturn st h.facts.back res)
    (HighCert.TrapSecure.priorBlock secure h.facts.prior) mx
    (fun v _ => SysTransition.peerFrameOf low boot v) (fun v => .inl (SysTransition.readState low v))
    (SysTransition.parkEffectsOf h.facts secure kb backing low boot driver tab ch)
    (SysTransition.readOrigin h.facts res kc boot),SysTransition.reapOfFrames low filter,writevTxFrameF res⟩

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false

theorem RetryAtIO.read : RetryAtIO 0 :=
  RetryAtIO.ioOf (fun _ i => UserCopy.Bulk.slotStores true i)
    (fun hw => slotStores_nic hw) (by decide) (fun h nr => readParkCaseTypedS0IO h nr)

theorem RetryAtIO.write : RetryAtIO 1 :=
  RetryAtIO.ioOf (fun w _ => HighCopy.PoolLog w)
    (fun hw _ _ hp => PoolLog.not_nic hw hp) (by decide) (fun h nr => writeParkCaseTypedS0IO h nr)

theorem RetryAtIO.readv : RetryAtIO 2 :=
  RetryAtIO.ioOf (fun _ i => UserCopy.Bulk.slotStores true i)
    (fun hw => slotStores_nic hw) (by decide) (fun h nr => VectorIO.readvParkCaseS0IO h nr)

theorem RetryAtIO.writev : RetryAtIO 3 :=
  RetryAtIO.ioOf (fun w _ => HighCopy.PoolLog w)
    (fun hw _ _ hp => PoolLog.not_nic hw hp) (by decide)
    (fun h nr => VectorIO.Writev.writevParkCaseS0IO h nr)

end Kernel.Proofs.Direct.SlotModel.SysTransition
