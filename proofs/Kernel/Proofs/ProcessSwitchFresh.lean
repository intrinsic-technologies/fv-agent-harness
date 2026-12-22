import Kernel.Proofs.ProcessSwitchFrame
import Kernel.Proofs.FlowCertAssemblyPeerSelect
import Kernel.Proofs.RoleLoaderFaultFreshPeers
import Kernel.Proofs.VisitClockCallEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.Schedule (Restored Popped flagsRam PeerChanged stateWord)
open SlotModel.SysTransition (heldOther heldIret)
open Assembly.Slice (PeerFrame SavedVisit)
open RunGuardCold (FreshTrapVisit)
open RunGuardCold.ReturnLog (TransferVisit)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y z : PlatformState} {i u v : Fin 16} {k l n : Nat} {ip sp ret fs : Addr}

def FreshReturn (i : Fin 16) (ip sp : Addr) (y : PlatformState) : Prop :=
  ∃ (x v u : View) (ret : Addr), RoleLoader.Context x.ram i ip sp ∧
    Restored i ret x v ∧ Popped (flagsRam v.ram) u ∧ Schedule.UserReturn.Entered i u ip sp y

structure WaitingFresh (i : Fin 16) (ip sp : Addr) (a x : PlatformState) : Prop where
  context : RoleLoader.Context x.cpu.external i ip sp
  ready : stateWord x.cpu.external i = 1
  reads : Frame (UserState.Reads i) a.cpu.external x.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem WaitingFresh.peer (p : WaitingFresh i ip sp a x)
    (fr : PeerFrame i x.cpu.external y.cpu.external)
    (reads : Frame (UserState.Reads i) x.cpu.external y.cpu.external) :
    WaitingFresh i ip sp a y :=
  ⟨fr.context p.context,fr.state.trans p.ready,p.reads.trans reads⟩

theorem WaitingFresh.user (p : WaitingFresh i ip sp a x)
    (src : Assembly.User w e sig b k x u)
    (path : Span e sig (UserRun.UserEdge w e sig b u) k x l y) (ne : i ≠ u) :
    WaitingFresh i ip sp a y :=
  p.peer (PeerFrame.user src path ne)
    (path.fold (fun _ z => Frame (UserState.Reads i) x.cpu.external z.cpu.external)
      (.refl _) fun _ _ _ _ old _ tick => old.trans (tick.peerReads ne))

omit [Kernel.Proofs.NetworkConfig] in
private theorem iretFrames {c d : View}
    (restore : Restored i ret (view x) c) (pop : Popped (flagsRam c.ram) d)
    (entered : Schedule.UserReturn.Entered i d ip sp y)
    (tables : UserRun.TableFrame x y)
    (slots : ∀ v, Frame (c6iMetalLayout.slotRange v).contains x.cpu.external y.cpu.external) :
    Frames i x y := by
  refine ⟨fun v ne => ((heldOther restore (Ne.symm ne)).trans (heldIret pop v)).trans
    (entered.frame.mono fun _ hp => hp.input),?_⟩
  intro v
  rintro q (slot | page | desc)
  · exact slots v q slot
  · exact (entered.frame q (Inputs.tables page.1)).trans
      (((heldIret pop v) q (.inl page.1)).trans (restore.tables q page.1))
  exact tables.fields q desc

theorem Frames.transferVisit (out : TransferVisit w e sig i ret ip sp k x l y) :
    Frames i x y := by
  obtain ⟨_,c,_,_,path,sel,restore,pop,_,_,land,_⟩ := out
  have hw := sel.ready.world
  refine iretFrames restore pop land.entered
    ((UserRun.TableFrame.block path).trans (UserRun.TableFrame.stable hw land.stable)) ?_
  intro v
  exact (path.fold (fun _ z => Frame (c6iMetalLayout.slotRange v).contains
    x.cpu.external z.cpu.external) (.refl _) fun _ _ _ _ fr _ tick =>
      fr.trans ((SlotModel.ClockRow.checkedOutside tick).mono (SlotModel.NanoTime.slot_outside hw v))).trans
    (land.stable.mono fun q hp => (SlotModel.NanoTime.slot_outside hw v q hp).1)

theorem Frames.trapVisit (hw : valid w) (out : FreshTrapVisit w e sig i ret ip sp k x l y) :
    Frames i x y := by
  have tables := out.tables
  obtain ⟨_,_,_,_,path,_,_,_,_,restore,pop,_,_,_,entered,_,_,_,stable,_⟩ := out
  refine iretFrames restore pop entered tables ?_
  intro v
  have steps := path.map (Q := SlotModel.Trap.Checked w e sig) fun _ _ _ _ _ hit => hit.1.1.1
  exact (steps.fold (fun _ z => Frame (c6iMetalLayout.slotRange v).contains
    x.cpu.external z.cpu.external) (.refl _) fun _ _ _ _ fr _ tick => fr.trans (tick.slot hw v)).trans
    (stable.mono fun q hp => (SlotModel.NanoTime.slot_outside hw v q hp).1)

theorem WaitingFresh.arrived (p : WaitingFresh i ip sp a x)
    (focus : UserState.Focus i a.cpu.external) (hw : valid w)
    (out : TransferVisit w e sig i ret ip sp k x l y ∨
      FreshTrapVisit w e sig i ret ip sp k x l y) :
    FreshReturn i ip sp y ∧ ProcessView.Unchanged i a y ∧ Frames i x y := by
  have frames : Frames i x y := out.elim Frames.transferVisit (Frames.trapVisit hw)
  refine ⟨?_,unchanged focus (p.reads.trans (frames.reads i)),frames⟩
  rcases out with ⟨_,_,c,d,_,_,restore,pop,_,_,land,_⟩ |
    ⟨_,_,c,d,_,_,_,_,_,restore,pop,_,_,_,entered,_⟩
  · exact ⟨view x,c,d,ret,p.context,restore,pop,land.entered⟩
  exact ⟨view x,c,d,ret,p.context,restore,pop,entered⟩

end Kernel.Proofs.Direct.ProcessSwitch
