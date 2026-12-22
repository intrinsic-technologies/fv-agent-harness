import Kernel.Proofs.ProcessSwitchImageVmPeer
import Kernel.Proofs.ProcessSwitchImageVmArch
import Kernel.Proofs.AssemblyExecFrontPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.VmImage
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall PidStep)
open SlotModel.ProcessRun.Family
open SlotModel.ProcessRun
open SlotModel.UserAlloc.Vm.Peer (Step)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d : PlatformState} {i v : Fin 16} {j k l t n : Nat} {ip p : Addr} {o : StepObs}

def Reads (i : Fin 16) (a c : PlatformState) : Prop :=
  ∀ v, v ≠ i → Frame (UserState.Reads v) a.cpu.external c.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem Reads.trans (x : Reads i a c) (y : Reads i c d) : Reads i a d :=
  fun v ne => (x v ne).trans (y v ne)

def Pages (i : Fin 16) (p : Addr) : Prop := ∃ v, v ≠ i ∧ UserState.PageReads v p

omit [Kernel.Proofs.NetworkConfig] in
theorem Pages.area (h : Pages i p) : BootPT.area p := by
  obtain ⟨_,_,page⟩ := h
  exact page.1

omit [Kernel.Proofs.NetworkConfig] in
theorem Pages.input (h : Pages i p) : Inputs p := Inputs.tables h.area

omit [Kernel.Proofs.NetworkConfig] in
theorem stepReads (path : Span e sig (Step i) j a l c)
    (fr : Frame (Pages i) a.cpu.external c.cpu.external) : Reads i a c := by
  intro v ne
  rintro p (slot | page | desc)
  · exact path.fold (fun _ z => peek z.cpu.external p = peek a.cpu.external p) rfl
      fun _ _ _ _ prev _ h => (h.slot v ne p slot).trans prev
  · exact fr p ⟨v,ne,page⟩
  exact path.fold (fun _ z => peek z.cpu.external p = peek a.cpu.external p) rfl
    fun _ _ _ _ prev _ h => (h.tables.fields p desc).trans prev

theorem kernelStep (i : Fin 16) (hw : valid w) (ker : SlotModel.KernelChecked w e sig t a c o)
    (tick : Tick t a c o) : Step i t a c o := by
  have step : SlotModel.ExitStep w e sig i 0 t a c o := .inl ker
  exact ⟨tick,.kernel ker,fun v _ => step.slot hw v⟩

theorem fileStep (i : Fin 16) (hw : valid w) (ker : SlotModel.KernelChecked w e sig t a c o)
    (fr : Frame Registry.fileBytes a.cpu.external c.cpu.external) : Step i t a c o :=
  kernelStep i hw ker (.files ker.priv.1 fr)

theorem copyStep (hw : valid w) (h : ExecCopyTickS i w e sig t a c o) : Step i t a c o := by
  have old := (ExecCopyTickS.old h).1.tame
  have tr := (ExecElfTick.secure old).kernel
  have adv := ExecElfTick.advance (b := a) old hw
  refine ⟨.files adv.guarded.priv adv.files,adv.tables,?_⟩
  intro v ne
  refine SlotModel.Selected.traceFrame tr ?_ (fun p hp => (SlotModel.NanoTime.slot_outside hw v p hp).1)
  intro q u mem slot
  have off := SlotModel.NanoTime.slot_outside hw v q slot
  have own := (tr.trace.journal mem off.2 off.1.1).2
  have dis := c6iMetalLayout_valid.slotsPairwiseDisjoint v i ne
  unfold PhysRange.disjoint at dis
  change (c6iMetalLayout.slotRange v).contains q at slot
  unfold PhysRange.contains at slot own
  omega

private theorem workspaceStep {J : Addr → UInt8 → Prop} (i : Fin 16) (hw : valid w)
    (hit : Assembly.Slice.TameKernel SlotModel.StackCopy.PhysKeep J w e sig t a c o)
    (inside : ∀ p u, J p u → SlotModel.Workspace p) : Step i t a c o := by
  have tr := hit.1.1
  have fr : Frame Registry.fileBytes a.cpu.external c.cpu.external :=
    SlotModel.Selected.traceFrame tr
      (fun p u mem hp => hit.1.2.1.2 p u mem (.inl (.inl (.inr hp))))
      (fun _ hp => Inputs.stable hw (Registry.PC.Journal.kept_input (.inr hp)))
  refine ⟨.files tr.priv.1 fr,tr.descriptors,?_⟩
  intro v _
  refine SlotModel.Selected.traceFrame tr ?_ (fun p hp => (SlotModel.NanoTime.slot_outside hw v p hp).1)
  intro q u mem slot
  have off := SlotModel.NanoTime.slot_outside hw v q slot
  exact off.2 (inside q u (tr.trace.journal mem off.2 off.1.1))

theorem beforeStep (hw : valid w) (step : ExecPre.PreCheckS i w e sig t a c o) :
    Step i t a c o := by
  rcases step with low | ⟨_,high⟩
  · rcases low.old with s | ptr | cp | cp | walk
    · have pid : PidStep w e sig t a c o := .inr s
      exact fileStep i hw s.request.kernel pid.files
    · exact workspaceStep i hw ptr.1 fun _ _ h => h.resolve_right id
    · exact workspaceStep i hw cp.1 fun _ _ h => h.elim
    · exact workspaceStep i hw cp.1 fun _ _ h => h.elim
    have s := SlotModel.FsRun.Resolve.walkKept walk
    exact fileStep i hw s.1.kernel (s.1.frame.mono fun _ hp => .inr hp)
  exact copyStep hw high

theorem frontReads (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (path : Span e sig (Step i) k a l c)
    (fr : Frame (fun q => Inputs q ∧ ExecPre.outsidePre i q)
      (traceWith e sig b j).cpu.external c.cpu.external) :
    Reads i (traceWith e sig b j) c := by
  have start : Reads i (traceWith e sig b j) a := fun v ne =>
    (entry.log.peerReads ne).trans (ProcessFiles.pidReads call.env entry.here.boot.1 pre v)
  refine start.trans (stepReads path ?_)
  rintro q ⟨v,ne,page⟩
  refine (fr q ⟨Inputs.tables page.1,?_⟩).trans (start v ne q (.inr (.inl page))).symm
  have hi := i.isLt
  have bound := page.1
  unfold BootPT.area at bound
  unfold ExecPre.outsidePre SlotModel.SysTransition.OutsideCall Schedule.OutsideTF
    ExecPre.ExecPreScratch Window
  rw [Schedule.procTF_nat]
  omega

def Tail : Prop :=
  ∀ {w e sig b j i ip l c n}, CommitInput w e sig b j i ip l c → i ≠ 0 →
    ExecPre.InodeSource c.cpu.external n → n ≠ 2 → ExecReplyWords i c.cpu.external →
    Reads i (traceWith e sig b j) c →
    Resume.Plan e sig Tick l c (Finish w e sig b j i)

theorem execOfTail (tail : Tail) : Rows (· = 23) := by
  intro w e sig b j i n ip entry call nr
  have num : regRax (traceWith e sig b j).cpu = 23 := BitVec.eq_of_toNat_eq nr
  by_cases closed : Assembly.Slice.ExecClosed i (traceWith e sig b) j
  · exact denied entry call num closed
  have hb := entry.here.boot
  have mem := entry.here.restricted
  obtain ⟨_,_,first⟩ := call.entryDriverChecked
  refine (first.history.plan.map (Q := Tick) fun _ _ _ _ _ hit =>
    Tick.pid hb.1 (.inl hit.1.1)).bind ?_
  rintro k a ⟨path0,_,ent⟩
  have pre := path0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1
  have steps := pre.map (Q := RunGuardCold.Fresh.Tick w e sig b) fun _ _ _ _ _ hit => Or.inl hit
  have hm : restricted w a.cpu.external :=
    steps.fold (fun _ d => restricted w d.cpu.external) mem fun _ _ _ _ prev _ hit =>
      prev.frame ((hit.park hb.1).1.1.step.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨cost,pos,run⟩ := ExecPre.dispatchDecisionS call.env (SlotModel.kernelHandler call.env)
    entry.src call mem pre ent num closed
  refine (run.history.plan.map (Q := Tick) fun _ _ _ _ _ h => (beforeStep hb.1 h).tick).bind ?_
  rintro l c ⟨path,time,u,route,_,other,sel,_,failed|ok⟩
  · obtain ⟨z,v,mt,fail,nb,kept⟩ := failed
    have full := (ExecPre.preCheckSpan b hb.1 hm (path.map fun _ _ _ _ _ h => h.old)).1
    have rest := ExecPre.refusalPlanQ (l := l) call.env ent route fail kept nb sel
      (full.data.ordinary ent.data) mt
    refine (rest.history.plan.map (Q := Tick) fun _ _ _ _ _ h =>
      Tick.pid hb.1 (.inr h.1.1.1)).weaken ?_
    rintro t d ⟨span,len,answer,fr,_⟩
    have lo := SlotModel.FaultDispatch.RolesCut.span_le pre
    have all := full.refusal hb.1 span
    have ready := mixedAnswerReady entry call pre ent all answer fr (by omega)
    have hist := (path.map (Q := Step i) fun _ _ _ _ _ hit => beforeStep hb.1 hit).trans
      (span.map fun _ _ _ _ _ hit => beforeStep hb.1 (.inl (.inl hit)))
    exact Finish.answer ready fun v ne =>
      ⟨((CommitInput.frames fr).2 v ne).mono fun _ hp => hp.survivor,
        frontReads entry call pre hist fr v ne,
        ((CommitInput.frames fr).2 v ne).mono fun _ hp => .inl (.inr (.inl hp))⟩
  obtain ⟨ready,⟨m,inode,ordinary⟩,kept⟩ := ok
  have full := (ExecPre.preCheckSpan b hb.1 hm (path.map fun _ _ _ _ _ h => h.old)).1
  have lo := SlotModel.FaultDispatch.RolesCut.span_le pre
  have frame := ExecPre.outsideFromStack ent route kept
  have cut := mixedCommitInput entry call pre ent full sel frame (by omega) ⟨_,_,ready⟩ nr
  have reply := cut.replyWords (ExecPre.commitReplyWords ent route kept)
  exact tail cut other inode ordinary reply
    (frontReads entry call pre (path.map fun _ _ _ _ _ h => beforeStep hb.1 h) frame)

end Kernel.Proofs.Direct.ProcessSwitch.VmImage
