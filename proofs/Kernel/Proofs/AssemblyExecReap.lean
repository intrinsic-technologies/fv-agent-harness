import Kernel.Proofs.AssemblyExecFailure
import Kernel.Proofs.VisitExitGroupTail

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d f : PlatformState} {k j t n l : Nat} {i : Fin 16} {ip : Addr} {o : StepObs}
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Direct.RunGuardCold (ExitReapTick ParkLocal ParkSlot ReapMemory)
open Kernel.Proofs.Direct.SlotModel.SysTransition (SavedFrame)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan
variable {z : PlatformState} {start : Nat}

theorem ExecOrphan.returnPark (h : ExecOrphan w e sig i l f t z)
    (v : ExecFailed w e sig b i j a l f) (hb : Booted pin w e b)
    (words : ExecReplyWords i a.cpu.external) (cut : CommitInput w e sig b k i ip j a)
    (at0 : AtCut VisitInvariant w e sig b start t z)
    (seen : ∃ q ≤ t, (traceWith e sig b q).cpu.CPL = 3)
    (origin : ServiceOrigin w e sig b t z)
    (roles : Direct.ProcessRun.Roles (traceWith e sig b) t)
    (cleanup : Span e sig (ExecCleanupTickS w e sig f i) l f t z)
    (prior : ParkLocal (traceWith e sig b) l f) :
    PhysicalPlan VisitInvariant w e sig b (fun n d => ExecReturned w e sig i f t z n d ∧
      Span e sig (RunService.GuardedCpu w e sig) l f n d ∧ ParkLocal (traceWith e sig b) n d) t z := by
  have scanP := (h.scanPlanS v hb cut).map (Q := RunGuardCold.ExitReapTick w e sig)
    fun _ _ _ _ _ hit => .kernel hit
  have lifted := ProcessExit.VisitExitGroup.reapPlanOrigin at0 seen origin roles scanP.history
  obtain ⟨m,pos,plan⟩ := ProcessExit.bindPositive (S := fun n d => ExecReturned w e sig i f t z n d ∧
      Span e sig (RunService.GuardedCpu w e sig) l f n d ∧ ParkLocal (traceWith e sig b) n d)
      lifted.history fun {s u} out => by
    obtain ⟨span1,lo1,reapSpan,_,scan⟩ := out
    have cutS := at0.advanceSeen seen span1
    have seenS : ∃ q ≤ s, (traceWith e sig b q).cpu.CPL = 3 := by
      obtain ⟨q,le,cpl⟩ := seen
      exact ⟨q,by omega,cpl⟩
    have guardS := reapSpan.map (Q := RunService.GuardedCpu w e sig)
      fun _ _ _ _ e' st => (st.checks (b := b) hb.1 e').2
    obtain ⟨i0,z0,dev,reg,cv,prev⟩ := origin
    have originS : ServiceOrigin w e sig b s u := ⟨i0,z0,dev,reg,cv,prev.trans guardS⟩
    have code := scan.restore h (words.keep v.reply)
    have plan := Avoid.followOther (i := s)
      (Direct.NetRun.DenialVisit.Widen.input (fun _ hp => Journal.kept_input hp))
      (kernelHandler (sig := sig) hb.2.1) scan.ready scan.kernel code (.refl _)
    have atS := cutS.actual
    subst atS
    have lifted2 := originS.leaves hb cutS.covered cutS.balance (cutS.extra seenS).calibrated
      cutS.held plan.history
    refine ⟨26,by omega,lifted2.history.weaken ?_⟩
    rintro n d ⟨span2,_,tail,len,ready,seg,keep,data,_,y,⟨sch,mem⟩,mt⟩
    have fr := mt.mem
    rw [mem] at fr
    have back : ExecReturned w e sig i f t z n d :=
      ⟨⟨s,_,scan,tail,len,fr⟩,scan.kept.trans keep,scan.data.trans data,ready,seg,
        mt.pc.trans sch.pc,by rw [mt.regs,sch.sp],by rw [mt.regs,sch.tf],
        (mt.mem.load (by direct_bounds)).trans sch.ret⟩
    have reap := (cleanup.map (Q := ExitReapTick w e sig) fun _ _ _ _ _ tick =>
      tick.elim (fun st => .release st) (fun st => .unmap st)).trans reapSpan
    have guard := reap.map (Q := RunService.GuardedCpu w e sig)
      fun _ _ _ _ edge st => (st.checks (b := b) hb.1 edge).2
    have guarded := guard.trans (tail.map fun _ _ _ _ _ st => (Leaf.checked (b := b) hb.1 st).2)
    have saved : Frame (SavedFrame 0) f.cpu.external (traceWith e sig b s).cpu.external :=
      RunGuardCold.serviceSavedOrphan execExitStack h.entry scan.mem
    have svc := ExitReapTick.service reap hb.1 v.state v.covered prior.1 saved
    have slot : ParkSlot 0 (traceWith e sig b s) d :=
      ⟨Occupied.framedState fr 0,fr.mono fun _ hp => SavedFrame.input hp⟩
    have wait := svc.wait.kernel cutS.covered rfl span2 ready.core.priv fun st => slot.service st
    have rf : Frame Direct.ProcessRun.RoleBytes (traceWith e sig b s).cpu.external d.cpu.external :=
      fr.mono fun q hq => by
        obtain ⟨r,win⟩ := hq
        have := r.isLt
        unfold Window at win
        exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)
    have endpt := (ReapMemory.orphan execExitStack h.entry (scan.mem.trans fr)).endpoint
      hb v.state guarded
    refine ⟨back,guarded,⟨wait,?_⟩,prior.2.after endpt⟩
    rw [(span2.traced rfl cutS.covered).2.1]
    exact svc.parent.frame rf
  exact ⟨_,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
