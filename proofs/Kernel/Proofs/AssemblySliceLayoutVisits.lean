import Kernel.Proofs.AssemblySliceLayoutFirst
import Kernel.Proofs.FlowCertAssemblyPeerReply
import Kernel.Proofs.FsRecoverySysClosePlan
import Kernel.Proofs.RunGuardRecurringOrphan

namespace Kernel.Proofs.Direct.BootLayout
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (Reentered SavedVisit Completed ControllerArrival LaterUser)
open SlotModel.Schedule (ChangeBytes Restored Popped flagsRam)
open SlotModel.SysTransition (PidVisit OutsideCall)
open ProcessRun (fieldAddr)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e source : PlatformEnv} {sig : SignalSchedule}
  {b start x y z : PlatformState} {k l j t n : Nat} {i u v : Fin 16}
  {ip entry sp ret addr p : Addr} {m r : Ram}

def ExitBytes (p : Addr) : Prop :=
  Region p ∨ ∃ s : Fin 16, Window (0x20d210 + 912*s.val + 724) 4 p

theorem ExitBytes.records (h : ExitBytes p) : FsRun.Records p := by
  unfold FsRun.Records
  rcases h with h | ⟨s,h⟩
  · unfold Region Window at h
    omega
  · unfold Window at h
    omega

theorem ExitBytes.away (h : ExitBytes p) (i : Fin 16) :
    p.toNat < 0x20d210 + 912*i.val ∨ 0x20d210 + 912*i.val + 724 ≤ p.toNat := by
  rcases h with h | ⟨s,h⟩
  · unfold Region Window at h
    omega
  · unfold Window at h
    by_cases eq : s.val = i.val <;> omega

theorem ExitBytes.call (h : ExitBytes p) (i : Fin 16) : OutsideCall i p := by
  have := h.away i
  have := h.records.2
  unfold OutsideCall Schedule.OutsideTF Window
  rw [Schedule.procTF_nat]
  omega

theorem ExitBytes.restore (h : ExitBytes p) (i : Fin 16) :
    SlotModel.Schedule.OutsideRestore i p := by
  have := h.away i
  have := h.records.2
  unfold SlotModel.Schedule.OutsideRestore Schedule.OutsideTF Window Schedule.stackTF
  rw [SlotModel.Schedule.mode_nat]
  simp only [BitVec.reduceToNat]
  omega

theorem ExitBytes.change (h : ExitBytes p) (i : Fin 16) : ChangeBytes i p := by
  have := h.away i
  refine ⟨h.records.input,?_⟩
  unfold FxState.Save.region Window
  rw [FxState.slot_nat]
  rcases h with h | ⟨s,h⟩
  · unfold Region Window at h
    omega
  · unfold Window at h
    omega

theorem cwd (fr : Frame ExitBytes m r) (i : Fin 16) :
    memLoad r (fieldAddr i 724) 32 = memLoad m (fieldAddr i 724) 32 := by
  apply fr.load
  unfold Inside
  rw [ProcessRun.field_nat i (by decide)]
  exact ⟨by omega,by omega,fun _ lo hi => .inr ⟨i,lo,hi⟩⟩

theorem popped {a c d : View} (rest : Restored i ret a c) (pop : Popped (flagsRam c.ram) d) :
    Frame ExitBytes a.ram d.ram := by
  rw [pop.ram,flagsRam]
  refine Frame.afterWrite _ _ _ (rest.frame.mono fun _ hp => hp.restore i) (by decide) ?_
  intro q h lo _
  have := h.records.2
  change 0x123ffe8 ≤ q.toNat at lo
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem userFrame (path : Span e sig (UserRun.UserEdge w e sig b i) k x j y) :
    Frame ExitBytes x.cpu.external y.cpu.external :=
  path.fold (fun _ s => Frame ExitBytes x.cpu.external s.cpu.external) (.refl _)
    (fun _ _ _ _ prev _ step => prev.trans (step.frame.mono fun _ hp => hp.records.user_stable i))

theorem pidFrame (prior : Span e sig (UserRun.UserEdge w e sig b i) k x j (traceWith e sig b j))
    (pid : PidVisit w e sig b j n i ip l y) :
    Frame ExitBytes x.cpu.external y.cpu.external :=
  (userFrame prior).trans (pid.queued.frame.mono fun _ hp => ⟨hp.records.input,hp.call i⟩)

theorem fresh (out : Reentered w e sig b j n i ip entry sp l y)
    (prior : Span e sig (UserRun.UserEdge w e sig b i) k x j (traceWith e sig b j)) :
    Frame ExitBytes x.cpu.external y.cpu.external := by
  obtain ⟨_,_,pid,visit,_⟩ := out
  obtain ⟨_,cov,atL⟩ := pid.index
  obtain ⟨_,_,_,_,_,changed,land⟩ := visit.split.visit.traced atL cov
  obtain ⟨_,_,_,_,_,_,rest,pop,_,_,back,_⟩ := land
  have fr := (pidFrame prior pid).trans (changed.frame.mono fun _ hp => hp.change i)
  exact (fr.trans (popped rest pop)).trans (back.entered.frame.mono fun _ hp => hp.records.input)

end Kernel.Proofs.Direct.BootLayout
