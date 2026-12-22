import Kernel.Proofs.ProcessSwitchClear
import Kernel.Proofs.ProcessSwitchRetry
import Kernel.Proofs.ProcessSwitchBoundary
import Kernel.Proofs.ProcessSwitchFrame
import Kernel.Proofs.UserFaultQueueLoad
import Kernel.Proofs.UserFaultLeafReturnVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold (WaitingScan)
open SlotModel.FaultDispatch (SavedStep RestorePoint)
open SlotModel.SysTransition (procWord FastResult CanResume)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y : PlatformState} {i v : Fin 16} {j k l m q t : Nat}
  {ip result ret fw : Addr}

theorem savedReads (hw : valid w) (path : Span e sig (SavedStep w e sig i fw) k x t y)
    (out : FastResult w x i ret (view x) y) (v : Fin 16) :
    Frame (UserState.Reads v) x.cpu.external y.cpu.external := by
  obtain ⟨_,restore,keep⟩ := out.copied hw
  rintro p (slot | page | desc)
  · refine path.fold (fun _ c => peek c.cpu.external p = peek x.cpu.external p) rfl ?_
    rintro _ _ _ _ prev _ (trap | last | exit)
    · exact (trap.1.1.1.slot hw v p slot).trans prev
    · exact (RunGuardCold.SysretTick.stable last p
        (SlotModel.NanoTime.slot_outside hw v p slot).1).trans prev
    exact (exit.1.1.slot hw v p slot).trans prev
  · exact (keep p (Inputs.tables page.1)).trans (restore.tables p page.1)
  have tables := path.fold (fun _ c => UserRun.TableFrame x c) (Frame.refl _)
    fun _ _ _ _ prev _ hit => prev.trans hit.tables
  exact tables.fields p desc

theorem SavedIssue.restorePlan (s : SavedIssue w e sig b j i ip result 1 x)
    (p : RestorePoint w e sig b m a i ret k x)
    (h : WaitingScan w e sig b m a none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (ok : CanResume i x.cpu.external) :
    Resume.PlanCost e sig (SavedStep w e sig i (procWord i x.cpu.external 19)) 153 k x
      (fun t y => FastResult w x i ret (view x) y ∧ UserRun.AtUser w sig t i y) := by
  have loaded := p.reached.loaded
  rcases loaded.ctx.ss with kss | ⟨_,null⟩
  · have sel : SlotModel.Trap.Selected w e i x :=
      ⟨loaded.ctx.ready,loaded.ctx.segments,loaded.ctx.system,loaded.ctx.image,loaded.root,
        p.reached.memory,loaded.ctx.busOff⟩
    have ks : SlotModel.KernelState x := ⟨.inl loaded.ctx.cs,kss,loaded.ctx.data⟩
    have plan := RunGuardCold.ReturnLog.savedAtFiltered (k := k) (sig := sig)
      (sel.toSlot ks) h.boot.2.1 (loaded.reloadReturn allowed p.word s.mode ok)
      loaded.ordinary p.reached.mxcsr p.prior p.reached.gdt
    exact plan.map fun _ _ _ _ _ hit =>
      .inr (.inr (RunGuardCold.ReturnLog.Saved.record h.boot.1 hit))
  have plan := loaded.savedNullReturn (l := k) (sig := sig) h.boot.2.1 allowed p.word s.mode ok
    p.reached.memory p.reached.mxcsr p.prior p.reached.gdt null
  exact plan.map fun _ _ _ _ _ hit => SlotModel.FaultDispatch.SavedPhys.typed hit.phys

theorem Waiting.restoreState (s : Waiting w e sig b j i ip result 1 q x)
    (p : RestorePoint w e sig b m a i ret k x)
    (h : WaitingScan w e sig b m a none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (ok : CanResume i x.cpu.external)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ t y, k + 153 ≤ t ∧ t ≤ l ∧ Returned w e sig b j i ip result t y ∧
      Frames i x y ∧ Frame (UserState.Reads i) (traceWith e sig b q).cpu.external y.cpu.external ∧
      FastResult w x i ret (view x) y ∧ FetchClear y := by
  have hw := h.boot.1
  obtain ⟨t,y,lo,hi,path,actual,out,atUser⟩ := byUser (s.saved.restorePlan p h allowed ok)
    (fun hit => (SavedStep.guarded hw hit).priv) p.actual p.covered le user
  have reads := savedReads hw path out
  obtain ⟨r,fr⟩ := s.saved.finishFast hw actual (path.traced p.actual p.covered).1 reads out atUser
  exact ⟨t,y,lo,hi,r,fr,s.reads.trans (reads i),out,
    savedClear path p.reached.loaded.ctx.ready.core.priv atUser.ready.slot.user.cpl⟩

end Kernel.Proofs.Direct.ProcessSwitch
