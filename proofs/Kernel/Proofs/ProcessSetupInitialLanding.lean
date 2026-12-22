import Kernel.Proofs.ProcessSetupInitialScan
import Kernel.Proofs.ProcessSetupInitialVisit
import Kernel.Proofs.ProcessSwitchTrapFresh
import Kernel.Proofs.FsRunLaunch

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open RunGuardCold.ReturnLog (TransferVisit)
open SlotModel.Schedule (ChangeBytes InstallBytes)
open SlotModel.ProcessRun.Orphan (frame_live)
open ProcessSwitch (WaitingFresh PreservedSlots Frames)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {ret ip sp : Addr} {k l : Nat}

private theorem metadataChange (o : Fin 16) {p : Addr} (hp : FsRun.Metadata p) :
    ChangeBytes o p := by
  refine ⟨FsRun.Records.input (FsRun.TableBytes.records (.inl hp)),?_,?_,?_,?_⟩
  all_goals unfold FsRun.Metadata Window at hp
  · unfold Window; omega
  · unfold Window; omega
  · unfold Window; omega
  unfold FxState.Save.region Window
  rw [FxState.slot_nat]
  omega

variable [Kernel.Proofs.NetworkConfig]

private theorem transferInitial (init : ProcessFiles.Initial x.cpu.external)
    (out : TransferVisit w e sig 1 ret ip sp k x l y) :
    ProcessFiles.Initial y.cpu.external := by
  obtain ⟨_,_,_,_,_,_,restore,pop,_,_,land,_⟩ := out
  have fr := (FsRun.TableBytes.popped restore pop).trans
    (land.entered.frame.mono fun _ hp => hp.records.input)
  exact init.metadata (fr.mono fun _ hp => .inl hp)

private theorem trapInitial (init : ProcessFiles.Initial x.cpu.external)
    (out : FreshTrapVisit w e sig 1 ret ip sp k x l y) :
    ProcessFiles.Initial y.cpu.external := by
  obtain ⟨_,_,_,_,_,_,_,_,_,restore,pop,_,_,_,entered,_⟩ := out
  have fr := (FsRun.TableBytes.popped restore pop).trans
    (entered.frame.mono fun _ hp => hp.records.input)
  exact init.metadata (fr.mono fun _ hp => .inl hp)

private theorem trapLanding (p : ParkFacts w e sig b none ret false k x)
    (allowed : ret = 0x20749b ∨ ret = 0x2071d0) (ctx : SlotModel.FaultDispatch.Context w e x)
    (pick : ParkChoice 1 ret (view x)) (pending : ToolsPending x)
    (s : WaitingFresh 1 ip sp x x) (low : ip.toNat < 2^47) (high : sp.toNat < 2^47)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ d, k ≤ d ∧ d ≤ l ∧ ProcessView.User (traceWith e sig b) d 1 ∧
      ProcessFiles.Initial (traceWith e sig b d).cpu.external := by
  obtain ⟨n,cost,plan⟩ := (p.scan p.clearOwner).loadTrace allowed ctx pick pending.ready
  have log := plan.map (Q := ParkScanTick w e sig (some 0)) fun _ _ _ _ _ step => .inl step
  obtain ⟨q,z,lo,hi,path,_,pre,ctx',loc,word,active,_⟩ :=
    ProcessSwitch.byUser log (fun tick => tick.root.1.1.1.priv.1) p.actual p.covered le user
  obtain ⟨d,c,bound,lt,point⟩ := ProcessSwitch.trapInstall pre.state ctx' loc word active hi user
  have fr := pre.frame.mono (Q := ParkOutside) fun _ hp => ParkOutside.idle hp
  have before : PreservedSlots x z :=
    ⟨ParkOutside.peer fr,(Frames.scan p.boot.1 path fr 1).reads⟩
  have kept := before.trans (ProcessSwitch.trapPreserved p.boot.1 point)
  have wait : WaitingFresh 1 ip sp x c := s.peer (kept.peer 1) (kept.reads 1)
  have init : ProcessFiles.Initial c.cpu.external :=
    (pending.records (y := z) (ParkOutside.records fr)).initial.metadata
      (point.reached.loaded.frame.mono fun _ hp => (metadataChange 0 hp).install)
  obtain ⟨r,a,lower,upper,atA,out⟩ :=
    ProcessSwitch.freshTrapLanding point pre.state allowed wait.context low high (Nat.le_of_lt lt) user
  refine ⟨r,by omega,upper,?_⟩
  unfold ProcessView.User
  rw [atA]
  exact ⟨⟨out.atUser.ready.slot.user.cpl,out.atUser.ready.slot.active⟩,trapInitial init out⟩

theorem scheduleTools : ScheduleTools := by
  intro w e sig b k j l h cut
  obtain ⟨t,a,kt,tl,pending,u,ret,p,pick⟩ := h.picked cut
  have live := (frame_live (c := a) (.refl _) 1).mpr (.inl pending.ready)
  cases (p.peers 1 live).2 with
  | saved _ saved => exact absurd (saved.mode.symm.trans pending.mode) (by decide)
  | blocked bad _ _ => exact absurd (bad.symm.trans pending.ready) (by decide)
  | @fresh ip sp run ctx low high =>
    have s : WaitingFresh 1 ip sp a a := ⟨ctx,run,.refl _⟩
    rcases p.origin with ⟨allowed,kernel⟩ | ⟨rfl,allowed,trap⟩
    · obtain ⟨o,d,z,lo,hi,path,out⟩ :=
        ProcessSwitch.installByUser p kernel (allowed.imp_right And.right) pick run tl h.user.1
      have init : ProcessFiles.Initial z.cpu.external :=
        pending.initial.metadata (out.frame.mono fun _ hp => metadataChange o hp)
      have wait := s.installed out path
      obtain ⟨r,c,lower,upper,atC,transfer,cpu,_⟩ :=
        ProcessSwitch.freshLanding out.landing wait.context low high (Nat.le_of_lt hi) h.user.1
      refine ⟨r,by omega,upper,?_⟩
      unfold ProcessView.User
      rw [atC]
      exact ⟨⟨cpu.ready.slot.user.cpl,cpu.ready.slot.active⟩,transferInitial init transfer⟩
    obtain ⟨r,lower,upper,facts⟩ := trapLanding p allowed trap pick pending s low high tl h.user.1
    exact ⟨r,Nat.le_trans kt lower,upper,facts⟩

end Kernel.Proofs.Direct.ProcessSetup
