import Kernel.Proofs.FamilyWait4FreshRow
import Kernel.Proofs.AssemblyVisitSeek
import Kernel.Proofs.ProcessRunDriverReplay

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait.Checked Safe.routeWait4
slot_driver_framed_in Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait.Checked
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait Safe.routeWait4

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait.Checked Safe.tail208412
slot_driver_framed_in Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait.Checked
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait Safe.tail208412

slot_driver_checked_in Kernel.Proofs.Direct.RunGuardCold.Fresh
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait.Checked routedWait4
slot_driver_framed_in Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait.Checked
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait routedWait4

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit
open Assembly.Slice (LaterUser)
open SlotModel.SysTransition (AtDispatchEntry GuardBytes WaitDone Kept0)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c d : PlatformState} {j k l : Nat} {i : Fin 16} {ip : Addr} {x y : View}

def ReplyFrame (c d : PlatformState) : Prop :=
  ∀ v, (view c).regs[15] = SlotModel.Schedule.stride v → Frame (FreshKeep v) c.cpu.external d.cpu.external

theorem stride_injective {v : Fin 16}
    (eq : SlotModel.Schedule.stride i = SlotModel.Schedule.stride v) : i = v := by
  have tf := (SlotModel.Schedule.restore_addr i).symm.trans
    ((congrArg (fun s : Addr => s + 0x20d410#64) eq).trans (SlotModel.Schedule.restore_addr v))
  have same := congrArg BitVec.toNat tf
  rw [Schedule.procTF_nat,Schedule.procTF_nat] at same
  apply Fin.ext
  omega

theorem replyFrame (r : SlotModel.SysTransition.Reply i (view c))
    (ram : x.ram = memStore (view c).ram (SlotModel.SysTransition.raxCell i) (view c).regs[0])
    (mt : Matches x (view d)) : ReplyFrame c d := by
  intro v stride
  have same := stride_injective (r.stride.symm.trans stride)
  subst v
  refine Frame.trans (m' := x.ram) ?_ (mt.mem.mono fun _ hp => hp.1)
  rw [ram]
  have ra := SlotModel.SysTransition.rax_nat i
  have tf := Schedule.procTF_nat i
  have hi := i.isLt
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro q hq lo hi'
  have out := hq.2.1.1
  unfold Schedule.OutsideTF Window at out
  rw [tf] at out
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem answerTransfer
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (nr : regRax (traceWith e sig b j).cpu = 24)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (fresh : SlotModel.SysTransition.Fresh i (view a) y)
    (hd : SlotModel.SysTransition.Handler y 24 0x200cae x) (mt : Matches x (view h))
    (res : SlotModel.HighCert.TrapResult (fun _ => False) w e h
      (fun y => ∃ z : View, WaitDone 0x123ff18
        (Direct.HighCert.mask w (view h)) i z ∧ Direct.HighCert.Shadow w z y) c)
    (save : ReplyFrame c d) (act : traceWith e sig b l = d) (priv : d.cpu.CPL = 0) :
    Transfer (traceWith e sig b) j l := by
  have before : Frame (FreshKeep i) (traceWith e sig b j).cpu.external h.cpu.external :=
    (ent.frame.mono fun _ hp => hp.1).trans
      ((toEntry fresh hd mt).mono fun _ hp => ⟨hp.1,hp.2.1⟩)
  obtain ⟨_,_,_,_,_,_,_,⟨z,done,sh⟩,rel,stable⟩ := res
  have actual : Frame (Kept0 0x123ff18 h.cpu.external) h.cpu.external c.cpu.external :=
    SlotModel.SysTransition.waitActual ent.selected.ready.world (.inl rfl) done sh stable
  obtain ⟨rv,m,ret⟩ := SlotModel.SysTransition.WaitDone.returned done
  have stride : (view c).regs[15] = SlotModel.Schedule.stride i := by
    rw [rel.regs,sh.regs,ret.r15]
    show (view h).regs[15] = _
    rw [mt.regs,hd.keep 15 (by decide) (by decide)]
    exact fresh.stride
  have after := save i stride
  rintro v (refused | ⟨wait,other⟩) _
  · have bad := refused.2.2
    rw [nr] at bad
    exact absurd bad (by decide)
  have ne : v ≠ i := by
    rintro rfl
    exact other ⟨src.user.cpu.ready.slot.user.cpl,src.user.cpu.ready.slot.active⟩
  have old : SlotModel.Schedule.stateWord h.cpu.external v = 1 :=
    (SlotModel.Kill.role_words ((FreshKeep.guards before).mono fun _ hp => .inr hp) v).1.trans wait.1
  have live : Transport.live ProcessRun.lm h v :=
    .inl (UInt32.toBitVec_inj.mp
      ((ProcessRun.field_load h v (off := 688) (by decide)).symm.trans old))
  have keep := SlotModel.SysTransition.waitPeer (.inl rfl) actual live
  have state : SlotModel.Schedule.stateWord d.cpu.external v = 1 :=
    (SlotModel.Kill.role_words ((FreshKeep.guards after).mono fun _ hp => .inr hp) v).1.trans
      (keep.state.trans old)
  rw [act]
  refine ⟨fun active => ?_,fun _ => ⟨state,
    wait.2.held ((FreshKeep.held before ne).trans (keep.held.trans (FreshKeep.held after ne)))⟩⟩
  have bad := active.1
  rw [priv] at bad
  contradiction

theorem blockTransfer
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (nr : regRax (traceWith e sig b j).cpu = 24)
    (rp : Replied w e sig b j i ip l c) (act : traceWith e sig b l = c) :
    Transfer (traceWith e sig b) j l := by
  obtain ⟨_,_,_,ent,_,_,keep,_⟩ := rp.route
  have fr : Frame (FreshKeep i) (traceWith e sig b j).cpu.external c.cpu.external :=
    (ent.frame.mono fun _ hp => hp.1).trans keep
  exact transferHeld src (by rw [nr]; decide) act rp.ready.core.priv
    ((FreshKeep.guards fr).mono fun _ hp => .inr hp) (fun _ ne => FreshKeep.held fr ne)

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait
