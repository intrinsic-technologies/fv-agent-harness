import Kernel.Proofs.VisitFstatOut
import Kernel.Proofs.ProcessRunDriverReplay
import Kernel.Proofs.AssemblyDriverFramedRule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked
abbrev Proof := SysTransition.Driver.Checked.Safe.Proof
end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Framed
abbrev Proof := SysTransition.Driver.Framed.Safe.Proof
end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Framed

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked Safe.routeFstat
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked Safe.tail2084e0
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked Safe.check_runnable
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked Safe.check_block
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked Safe.result_store
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked Safe.unwind
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked Safe.Reply.nonblocking
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked fstatAbove
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked fstatSlot
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked FileRefused.schedule
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked fstatAboveAnswer
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked fstatSlotAnswer

slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Framed Safe.routeFstat
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Framed Safe.tail2084e0
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Framed Safe.check_runnable
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Framed Safe.check_block
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Framed Safe.result_store
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Framed Safe.unwind
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Framed Safe.Reply.nonblocking
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Framed fstatAbove
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Framed fstatSlot
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Framed FileRefused.schedule
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Framed fstatAboveAnswer
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.Framed fstatSlotAnswer

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep Origin Fresh
  ScheduledAnswer number popped_keep)
set_option autoImplicit false
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {s : TraceStates}
  {b : PlatformState} {i : Fin 16} {ip r : Addr} {j m n : Nat} {x : View}

theorem routedFstat (o : Origin s j i ip x) (nr : regRax (s j).cpu = 7) :
    SysTransition.Driver.Framed.Safe.Proof 183 x (fun u =>
      ∃ y, Fresh i x y ∧ SysTransition.Handler y (regRax (s j).cpu).toNat 0x200cae u) := by
  apply AvoidCert.bind (k := 21) (SysTransition.Driver.Framed.LoaderBoundary.protectedOrigin o)
  intro y f
  have num := (f.user _ o.regs).1.trans nr
  have route : SysTransition.Driver.Framed.Safe.Route 0x2082af 0x2084e0 (number y) 10 :=
    num.symm ▸ Framed.Safe.routeFstat
  apply AvoidCert.bind (k := 2)
    (SysTransition.Driver.Framed.Safe.select f.toCaller (by rw [num]; decide) route)
  intro z h
  apply (Framed.Safe.tail2084e0 h.pc (h.toArgs.toHeld.stack f.toCaller)).weaken
  rintro u ⟨pc,regs,mem,_⟩
  have keep : KeepsRegs [0,1,2,6,8,9] y.regs u.regs := regs ▸ h.toArgs.restored
  have sp := keep 4 (by decide) (by decide)
  have stable (t : Nat) (ht : t < 32) (other : t ∉ [4,5]) : u.regs[t] = z.regs[t] := by
    rw [regs]
    exact popped_keep z t ht other
  refine ⟨y,f,?_,?_,keep,mem.trans h.mem,?_⟩
  · rw [nr]
    exact pc
  · intro low
    refine ⟨keep 7 (by decide) (by decide),(stable 6 (by decide) (by decide)).trans h.toArgs.first,
      (stable 2 (by decide) (by decide)).trans h.toArgs.second,
      (stable 1 (by decide) (by decide)).trans h.toArgs.third,?_,sp,rfl⟩
    intro mm
    change number y = 19 at mm
    exact False.elim ((show (7 : Addr) ≠ 19 by decide) (num.symm.trans mm))
  · rw [sp,mem,h.mem,f.toCaller.returnWord]

theorem fileFramed (h : IssuedCall w e sig b j i n ip)
    (answer : ∀ {k a}, AtDispatchEntry w e sig b j i ip k a →
      SysTransition.Driver.Framed.Safe.Proof m (view a) (FileAnswer i (view a) r)) :
    ∃ cost, m ≤ cost ∧
      Resume.PlanCost e sig (SysTransition.Driver.Framed.Prefix w e sig) cost (j+1)
        (traceWith e sig b (j+1)) (FileVisit w e sig b j n i ip r) := by
  obtain ⟨cost,_,first⟩ := h.entryDriverChecked
  refine ⟨cost+m,by omega,?_⟩
  apply (first.history.map (Q := SysTransition.Driver.Framed.Prefix w e sig)
    (fun _ _ _ _ _ hit => .inl hit)).bind
  rintro k a ⟨pre0,_,src⟩
  have pre := pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1
  have plan := SysTransition.Driver.Framed.follow (k := k) (sig := sig) h.env src.selected
    (answer src) (.refl _)
  apply (plan.history.map (Q := SysTransition.Driver.Framed.Prefix w e sig)
    (fun _ _ _ _ _ hit => .inr hit)).weaken
  rintro l d ⟨hist,_,sel,_,data,v,out,mt⟩
  have path := SysTransition.Driver.Framed.Step.path hist
  have atSched := out.serviced src.origin mt
  have ans : ScheduledAnswer w e (traceWith e sig b) j i r d := by
    refine ⟨sel,data.ordinary src.data,atSched.toAtSchedule,?_,atSched.guards⟩
    intro t ht
    have word := atSched.words t ht
    rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from src.regs] at word
    exact word
  obtain ⟨cov,eq,_⟩ := path.traced src.state src.covered
  refine ⟨h,cov,eq,?_,ans,SysTransition.History.Step.conditions path src.conditions
      sel.ready sel.kernel,?_⟩
  · exact pre.trans (path.map fun _ _ _ _ _ hit => .inr hit)
  · intro p hp
    exact (mt.mem p hp.2).trans ((out.frame p hp.1).trans (src.frame p hp.2))

theorem fstatBadFramed (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 7) (bad : Assembly.Slice.FamilyFiles.FstatBad (traceWith e sig b) j i) :
    ∃ c, 0 < c ∧
      Resume.PlanCost e sig (SysTransition.Driver.Framed.Prefix w e sig) c (j+1)
        (traceWith e sig b (j+1)) (FileVisit w e sig b j n i ip 0xfffffffffffffff7) := by
  rcases bad with big | ⟨small,slot⟩
  · obtain ⟨c,sz,plan⟩ := fileFramed call
      (fun ent => Framed.fstatAboveAnswer ent.origin nr big)
    exact ⟨c,by omega,plan⟩
  · obtain ⟨c,sz,plan⟩ := fileFramed call
      (fun ent => Framed.fstatSlotAnswer ent.origin nr small (slotBad ent small slot))
    exact ⟨c,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit
