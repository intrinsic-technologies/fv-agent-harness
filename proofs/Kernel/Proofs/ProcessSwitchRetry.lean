import Kernel.Proofs.ProcessSwitchPick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (roundSlot retryCheckCost retryWrite Rechecked wakeRam)
open SlotModel.SysTransition (procWord)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y z : PlatformState} {i v : Fin 16} {j k l m n q t first : Nat}
  {ip result ret : Addr} {status : BitVec 32} {idle flag : Bool} {u : Option (Fin 16)}

structure Waiting (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip result : Addr)
    (status : BitVec 32) (q : Nat) (x : PlatformState) : Prop where
  saved : SavedIssue w e sig b j i ip result status x
  reads : Frame (UserState.Reads i) (traceWith e sig b q).cpu.external x.cpu.external

theorem Waiting.user (old : Waiting w e sig b j i ip result status q x)
    (src : Assembly.User w e sig b k x v)
    (path : Span e sig (UserRun.UserEdge w e sig b v) k x l y) (ne : i ≠ v) :
    Waiting w e sig b j i ip result status q y :=
  ⟨old.saved.held (Assembly.Slice.PeerFrame.user src path ne).held,
    path.fold (fun _ c => Frame (UserState.Reads i)
      (traceWith e sig b q).cpu.external c.cpu.external)
      old.reads fun _ _ _ _ prev _ tick => prev.trans (tick.peerReads ne)⟩

theorem Waiting.dispatch (old : Waiting w e sig b j i ip result status q x)
    (h : ParkHandler w e sig b u ret idle first n flag k x t a) :
    Waiting w e sig b j i ip result status q a := by
  have fr : Frame ParkOutside x.cpu.external a.cpu.external :=
    h.outside.mono fun _ hp => ParkOutside.dispatch idle hp
  refine ⟨old.saved.held (ParkOutside.peer fr i).held,old.reads.trans ?_⟩
  have steps := h.dispatch.map (Q := Schedule.TrapSwitchCheck w e sig none)
    fun _ _ _ _ _ step => (parkDispatchRoot step).1.1.1
  rintro p (slot | page | desc)
  · refine steps.fold (fun _ c => peek c.cpu.external p = peek x.cpu.external p) rfl ?_
    rintro _ _ _ _ prev _ (trap | sw)
    · exact (trap.slot h.facts.boot.1 i p slot).trans prev
    exact (sw.stable p (SlotModel.NanoTime.slot_outside (w := w) h.facts.boot.1 i p slot).1).trans prev
  · exact (ParkOutside.peer fr i).held p (.inl page.1)
  exact (parkRootTables steps).fields p desc

theorem Waiting.retry (old : Waiting w e sig b j (roundSlot first n) ip result 2 q x)
    (h : ParkHandler w e sig b u ret idle first n flag k x t a)
    (prev : ParkPrefix first n x.cpu.external)
    (out : ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
      t a m l y)
    (blocked : y.cpu.GPR[0] = kBlock →
      Frame (UserState.Reads (roundSlot first n)) a.cpu.external y.cpu.external) :
    ParkTraceCosted (roundSlot first n) w e sig (fun r c =>
      ParkFacts w e sig b u ret false r c ∧
      Rechecked idle first n ret 0x2085f0 (view c) ∧
      Frames (roundSlot first n) y c ∧
      if y.cpu.GPR[0] = kBlock then
        Waiting w e sig b j (roundSlot first n) ip result 2 q c
      else Waiting w e sig b j (roundSlot first n) ip y.cpu.GPR[0] 1 l c) l y := by
  have plan := (h.restoreTrace prev out).map (Q := ParkAdvanceTick (roundSlot first n) w e sig)
    fun _ _ _ _ _ step => .inl ⟨u,step⟩
  refine parkTraceAfter plan (by split <;> decide) ?_
  rintro r z ⟨path,_,restore,facts,_,_,_⟩
  have kept := Frames.scan h.facts.boot.1 path
    (restore.frame.mono fun _ hp => ParkOutside.retry idle hp) (roundSlot first n)
  have s := old.saved.retry h out restore
  refine ⟨_,(s.checkWakeTrace facts restore.cursor restore.pc restore.sp).weaken ?_⟩
  rintro d c ⟨after,hit,fr,post⟩
  have all := kept.trans fr
  refine ⟨after,hit,all,?_⟩
  by_cases block : y.cpu.GPR[0] = kBlock
  · have no : ¬ retryWrite z.cpu.external (roundSlot first n) z.cpu.GPR[0] :=
      fun yes => yes.2 (restore.result.trans block)
    rw [ite_eq_right no] at post
    rw [ite_eq_left block]
    exact ⟨post.2,((old.dispatch h).reads.trans (blocked block)).trans (all.reads _)⟩
  have yes : retryWrite z.cpu.external (roundSlot first n) z.cpu.GPR[0] :=
    ⟨s.state,fun eq => block (restore.result.symm.trans eq)⟩
  rw [ite_eq_left yes,restore.result] at post
  rw [ite_eq_right block]
  refine ⟨post.2,?_⟩
  rw [out.facts.actual]
  exact all.reads _

end Kernel.Proofs.Direct.ProcessSwitch
