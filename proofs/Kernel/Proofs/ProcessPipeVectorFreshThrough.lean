import Kernel.Proofs.ProcessPipeVectorFreshVisit
import Kernel.Proofs.ProcessPipeVectorFreshFrames
import Kernel.Proofs.ProcessPipeVectorFreshBound
import Kernel.Proofs.ProcessPipeFreshEntry

namespace Kernel.Proofs.Direct.ProcessPipeVector
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits Leaf Widen)
open SlotModel.SysTransition (IssuedCall PidStep)
open RunGuardCold.Fresh (HistKept kept_files Replied readvFreshEntry writevFreshEntry finishAt)
open ProcessPipeCall (DispatchRoute FreshQuiet freshIssueQuiet changed)
open PipeRetry (Bound)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {k j u d m n : Nat} {i : Slot} {ip : Addr} {dir : Bool}

theorem quietThrough {P : Check} {R : Resume.Post}
    (sim : Refinement.Match e sig b) (bound : Bound e sig b d)
    (plan : Resume.PlanCost e sig P m u a R)
    (priv : ∀ {t x y o}, P t x y o → x.cpu.CPL = 0)
    (keep : ∀ {t x y o}, P t x y o → Frame Registry.fileBytes x.cpu.external y.cpu.external)
    (actual : traceWith e sig b u = a) (cv : CoveredPrefix e sig b u) (le : u ≤ d) :
    ∃ r, u + m ≤ r ∧ r ≤ d ∧ Span e sig P u a r (traceWith e sig b r) ∧
      FreshQuiet (Execution.traceWith e sig b) u r ∧ R r (traceWith e sig b r) := by
  have ends : ∃ r x, u + m ≤ r ∧ r ≤ d ∧ Span e sig P u a r x ∧ R r x := by
    cases bound with
    | user _ user =>
      obtain ⟨r,x,lo,hi,path,_,out⟩ := ProcessSwitch.byUser plan priv actual cv le user
      exact ⟨r,x,lo,hi,path,out⟩
    | @change _ p _ _ _ cov event _ =>
      have diff := (changed event.2).2
      rw [← Nat.add_assoc,Nat.add_sub_of_le event.1] at diff
      unfold Rings.count at diff
      rw [sim.state (cov.mono (Nat.le_succ _)),sim.state cov] at diff
      exact beforeCommit (p := p) plan keep actual cv le diff
  obtain ⟨r,x,lo,hi,path,out⟩ := ends
  obtain ⟨full,eq,_⟩ := path.traced actual cv
  subst x
  exact ⟨r,lo,hi,path,FreshQuiet.span sim (sim.covered.mpr full)
    ((sim.state (sim.covered.mpr cv)).trans actual) path keep,out⟩

variable [Kernel.Proofs.NetworkConfig]

theorem dispatchThrough (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (raw : (regRax (traceWith e sig b j).cpu).toNat = scalar dir + 2)
    (lt : j < d) (bound : Bound e sig b d) :
    ∃ u, j+1 < u ∧ u ≤ d ∧ FreshQuiet (Execution.traceWith e sig b) j u ∧
      Dispatched w e sig b j i ip u (traceWith e sig b u) := by
  have sim := ProcessBoundary.replay (sig := sig) entry.here.boot
  obtain ⟨_,_,first⟩ := call.entryDriverChecked
  have front := first.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1
  obtain ⟨r,lo,hi,pre,quiet,ent⟩ :=
    quietThrough sim bound front (fun s => s.dispatch.priv.1) (fun s => s.files) rfl call.covered lt
  have route : SlotModel.SysTransition.Driver.Framed.Safe.Proof 183 (view (traceWith e sig b r))
      (fun x => ∃ y, SlotModel.SysTransition.Fresh i (view (traceWith e sig b r)) y ∧
        SlotModel.SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae x) := by
    cases dir
    · exact RunGuardCold.Fresh.VectorVisit.routedReadv ent.origin (BitVec.eq_of_toNat_eq raw)
    exact RunGuardCold.Fresh.VectorVisit.routedWritev ent.origin (BitVec.eq_of_toNat_eq raw)
  have path := Registry.PC.Avoid.followOther (sig := sig) (i := r)
    (Widen.input SlotModel.SysTransition.History.protectedInput) (SlotModel.kernelHandler call.env)
    ent.selected.ready ent.selected.kernel (SlotModel.FsRun.FamilyFiles.fileLeaf route) (.refl _)
  have plan := path.map (Q := Registry.PC.Avoid.Step HistKept w e sig)
    fun _ _ _ _ _ hit => Leaf.original hit
  obtain ⟨u,len,upper,hist,rest,rd,kc,kp,dk,_,x,⟨y,fresh,hd⟩,mt⟩ :=
    quietThrough sim bound plan (fun s => s.1.kernel.priv.1) (fun s => s.1.frame.mono kept_files)
      ent.state ent.covered hi
  have got : DispatchRoute w e sig b j i ip u (traceWith e sig b u) :=
    ⟨r,_,pre,ent,hist,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
  exact ⟨u,by omega,upper,((freshIssueQuiet sim call).trans quiet).trans rest,
    (got.context entry).1,got⟩

theorem Dispatched.loggedRun (h : Dispatched w e sig b j i ip u a)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (issue : FreshIssue (Execution.traceWith e sig b) k j i dir a)
    (number : (regRax (traceWith e sig b j).cpu).toNat = scalar dir + 2)
    (bodies : LoggedBodies) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (LoggedStep (Execution.traceWith e sig b) k j i dir)
      m u a (fun r c => Replied w e sig b j i ip r c ∧ ReadsKept i dir (traceWith e sig b j) c) := by
  have route : DispatchRoute w e sig b j i ip u a := h.2
  obtain ⟨hm,d,x,pre,ent,hist,rd,kc,kp,dk,v,y,fresh,hd,mt⟩ := h
  have root := kp.root.trans ent.selected.root
  have path := bodies (sig := sig) (b := b) (u := u) issue call.env hm root rd kc
  obtain ⟨m,pos,plan⟩ : ∃ m, 0 < m ∧ Resume.PlanCost e sig
      (LoggedStep (Execution.traceWith e sig b) k j i dir) m u a
      (fun r c => RunGuardCold.Fresh.EndAt w e sig b u a r c ∧ ReadsKept i dir a c) := by
    rw [number] at hd
    cases dir
    · obtain ⟨ready,seg,caller,env,fs,pool,io,code⟩ :=
        readvFreshEntry call entry.src pre ent hist rd kc fresh hd mt
      exact path ready seg caller env fs pool io code
    · obtain ⟨ready,seg,caller,env,fs,pool,io,code⟩ :=
        writevFreshEntry call entry.src pre ent hist rd kc fresh hd mt
      exact path ready seg caller env fs pool io code
  refine ⟨m,pos,plan.weaken ?_⟩
  rintro r c ⟨done,frames⟩
  exact ⟨finishAt entry.src call pre ent hist rd kp dk fresh hd mt done,
    fun q req => (route.reads entry call q).trans (frames q req)⟩

end Kernel.Proofs.Direct.ProcessPipeVector
