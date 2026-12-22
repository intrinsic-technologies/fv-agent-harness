import Kernel.Proofs.ProcessSwitchScan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (roundSlot Rechecked stateWord WakeOutside wake_outside)
open SlotModel.SysTransition (procWord)
open SlotModel.ProcessRun.Orphan (frame_live)
open Assembly.Slice (PeerFrame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a y z : PlatformState} {u : Option (Fin 16)} {ret ip result sp : Addr}
  {j k l m n first q t : Nat} {idle flag : Bool} {i v : Fin 16} {status : BitVec 32}

theorem advanceReads (hw : valid w) (path : Span e sig (ParkAdvanceTick v w e sig) k x l y)
    (outside : Frame (WakeOutside v) x.cpu.external y.cpu.external) (p : Fin 16) :
    Frame (UserState.Reads p) x.cpu.external y.cpu.external := by
  rintro r (slot | page | desc)
  · refine path.fold (fun _ c => peek c.cpu.external r = peek x.cpu.external r) rfl ?_
    rintro _ _ _ _ prev _ (⟨_,scan⟩ | wake)
    · rcases scan.root.1.1.1 with trap | sw
      · exact (trap.slot hw p r slot).trans prev
      exact (sw.stable r (SlotModel.NanoTime.slot_outside hw p r slot).1).trans prev
    exact (wake.step.1.slot hw p r slot).trans prev
  · exact ParkWake.boot outside r page.1
  have tables : UserRun.TableFrame x y := by
    refine path.fold (fun _ c => UserRun.TableFrame x c) (Frame.refl _) ?_
    rintro _ _ _ _ prev _ (⟨_,scan⟩ | wake)
    · rcases scan.root.1.1.1 with trap | sw
      · exact prev.trans trap.descriptors
      exact prev.trans (UserRun.TableFrame.stable hw sw.stable)
    exact prev.trans wake.step.1.descriptors
  exact tables.fields r desc

theorem advancePeers (h : ParkHandler w e sig b u ret idle first n flag k x t a)
    (prev : ParkPrefix first n x.cpu.external)
    (out : ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
      t a m l y) :
    ParkTraceCosted (roundSlot first n) w e sig (fun r c =>
      ParkFacts w e sig b u ret false r c ∧ Rechecked idle first n ret 0x2085f0 (view c) ∧
      NoRunBefore first n c.cpu.external ∧ Frames (roundSlot first n) y c ∧
      ∀ p, p ≠ roundSlot first n → PeerFrame p y.cpu.external c.cpu.external) l y := by
  have plan := (h.restoreTrace prev out).map (Q := ParkAdvanceTick (roundSlot first n) w e sig)
    fun _ _ _ _ _ step => .inl ⟨u,step⟩
  refine parkTraceAfter plan (by split <;> decide) ?_
  rintro r d ⟨path,_,restore,facts,_,_,_⟩
  have outside : Frame ParkOutside y.cpu.external d.cpu.external :=
    restore.frame.mono fun _ hp => ParkOutside.retry idle hp
  have kept := Frames.scan h.facts.boot.1 path outside (roundSlot first n)
  refine ⟨_,(facts.checkWakeTrace restore.cursor restore.pc restore.sp).history.weaken ?_⟩
  rintro s c ⟨tail,_,after,fr,hit⟩
  have write : Frame (WakeOutside (roundSlot first n)) d.cpu.external c.cpu.external := by
    split at fr
    · exact wake_outside fr
    exact fr.mono fun _ hp => hp.1
  have moved : Frames (roundSlot first n) d c :=
    ⟨fun _ ne => (ParkWake.other write ne).held,advanceReads facts.boot.1 tail write⟩
  have all := kept.trans moved
  exact ⟨after,hit,beforeRescan h prev out all,all,
    fun p ne => (ParkOutside.peer outside p).trans (ParkWake.other write ne)⟩

theorem retryDispatchReads (h : ParkHandler w e sig b u ret idle first n flag k x t a)
    (p : Fin 16) : Frame (UserState.Reads p) x.cpu.external a.cpu.external := by
  have fr : Frame ParkOutside x.cpu.external a.cpu.external :=
    h.outside.mono fun _ hp => ParkOutside.dispatch idle hp
  have steps := h.dispatch.map (Q := Schedule.TrapSwitchCheck w e sig none)
    fun _ _ _ _ _ step => (parkDispatchRoot step).1.1.1
  rintro r (slot | page | desc)
  · refine steps.fold (fun _ c => peek c.cpu.external r = peek x.cpu.external r) rfl ?_
    rintro _ _ _ _ prev _ (trap | sw)
    · exact (trap.slot h.facts.boot.1 p r slot).trans prev
    exact (sw.stable r (SlotModel.NanoTime.slot_outside (w := w) h.facts.boot.1 p r slot).1).trans prev
  · exact (ParkOutside.peer fr p).held r (.inl page.1)
  exact (parkRootTables steps).fields r desc

theorem retryPeerFrame (h : ParkHandler w e sig b u ret idle first n flag k x t a)
    (out : ParkReturn w e sig b u ret idle flag result t a m l y)
    (live : stateWord x.cpu.external i = 1 ∨ stateWord x.cpu.external i = 2) :
    PeerFrame i x.cpu.external y.cpu.external := by
  have fr : Frame ParkOutside x.cpu.external a.cpu.external :=
    h.outside.mono fun _ hp => ParkOutside.dispatch idle hp
  apply (ParkOutside.peer fr i).trans
  apply out.preserved
  apply (frame_live (c := a) (.refl _) i).mpr
  change stateWord a.cpu.external i = 1 ∨ stateWord a.cpu.external i = 2
  rw [ParkOutside.state fr]
  exact live

end Kernel.Proofs.Direct.ProcessSwitch
