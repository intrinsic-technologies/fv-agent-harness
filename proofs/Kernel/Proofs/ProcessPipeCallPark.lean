import Kernel.Proofs.ProcessPipeCallFrame
import Kernel.Proofs.ScheduleRunQueueRetryIO

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {i v : Fin 16} {sp ret : Addr}
  {x y : View} {a c : PlatformState} {D : Addr → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem readPeer (st : SysRead.Stack sp) (res : SysRead.Post i sp ret x y) (ne : v ≠ i) :
    Frame (UserState.Reads v) x.ram y.ram := by
  have outside (q : Addr) (hp : UserState.Reads v q) : SysRead.outside sp i q := by
    refine ⟨?_,fun h => hp.visible (.inl (.inr (.inr (.inr ⟨i,ne.symm,h⟩))))⟩
    have lo := st.lo
    have hi := st.hi
    have := hp.bounds
    unfold SysRead.stable Window
    omega
  cases res.effect with
  | stopped h => exact h.frame.mono fun q hp => (outside q hp).1
  | @regular j _ _ _ h =>
    refine h.frame.mono fun q hp => ⟨outside q hp,?_⟩
    have := hp.bounds
    have bounds := Direct.FsRecovery.reference_nat j.isLt
    have field : (openFileAddr .pinned j.val+16).toNat =
        (openFileAddr .pinned j.val).toNat+16 := addr_sum _ 16 (by omega)
    unfold Window
    omega
  | @pipe _ p _ _ _ _ h =>
    refine h.frame.mono fun q hp => ⟨outside q hp,?_⟩
    have := hp.bounds
    unfold Window
    rw [PrepCopy.Pipe.head_nat]
    omega

structure AttemptFrame (i : Fin 16) (a c : PlatformState) : Prop where
  blocked : c.cpu.GPR[0] = kBlock → Frame (UserState.Reads i) a.cpu.external c.cpu.external
  peer : ∀ v, v ≠ i → Frame (UserState.Reads v) a.cpu.external c.cpu.external

theorem readAttemptFrame (hw : valid w) (st : SysRead.Stack sp)
    (res : HighCert.TrapResult D w e a (SysRead.Post i sp ret (view a)) c) :
    AttemptFrame i a c := by
  refine ⟨fun block => readBlocked hw st res block i,?_⟩
  intro v ne
  obtain ⟨_,_,_,_,_,_,z,out,_,stable⟩ := res
  exact (readPeer st out ne).trans (UserImage.reads_frame hw stable v)

theorem writeAttemptFrame (hw : valid w)
    (src : DwordCompare.Write.Source w i sp ret (view a))
    (res : HighCert.TrapResult D w e a (DwordCompare.Write.RawPost w (view a) i sp ret) c) :
    AttemptFrame i a c :=
  ⟨fun _ => writeFrame hw src res i,fun v _ => writeFrame hw src res v⟩

end Kernel.Proofs.Direct.ProcessPipeCall

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessPipeCall (AttemptFrame readAttemptFrame writeAttemptFrame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j : Nat} {a b : PlatformState}

theorem readParkFrames {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n k : Nat}
    {x : PlatformState} (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (Schedule.roundSlot first n) x.cpu.external 14 = 0) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig
      (VecParkTickS0 w e sig b (Schedule.roundSlot first n)
        (UserCopy.Bulk.slotStores true (Schedule.roundSlot first n)) j a) m j a
      (fun l y => RunGuardCold.ParkReturn w e sig b u ret idle flag 0 j a m l y ∧
        Frame RunGuardCold.ReapStable a.cpu.external y.cpu.external ∧
        Frame (Window 0x62a9e4 8) a.cpu.external y.cpu.external ∧
        AttemptFrame (Schedule.roundSlot first n) a y ∧
        HighCert.TrapResult (fun _ => False) w e a (SysRead.Post
          (Schedule.roundSlot first n) (Schedule.retrySp idle - 56) 0x20858a (view a)) y) := by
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
    (readOrigin h.facts res kc fun p hp => high p (area_high hp)),readReapOfFrames low high,txOfReadHigh high,
    readAttemptFrame ready.world stk res,res⟩

theorem writeParkFrames {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n k : Nat}
    {x : PlatformState} (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (Schedule.roundSlot first n) x.cpu.external 14 = 1) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig
      (VecParkTickS0 w e sig b (Schedule.roundSlot first n) (HighCopy.PoolLog w) j a) m j a
      (fun l y => RunGuardCold.ParkReturn w e sig b u ret idle flag 1 j a m l y ∧
        Frame RunGuardCold.ReapStable a.cpu.external y.cpu.external ∧
        Frame (Window 0x62a9e4 8) a.cpu.external y.cpu.external ∧
        AttemptFrame (Schedule.roundSlot first n) a y ∧
        HighCert.TrapResult (fun _ => False) w e a (DwordCompare.Write.RawPost
          w (view a) (Schedule.roundSlot first n) (Schedule.retrySp idle - 104) 0x20858a) y) := by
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
    txOfFilter (writeFilterFrame src res),writeAttemptFrame hw src res,res⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
