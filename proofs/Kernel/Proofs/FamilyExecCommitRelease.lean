import Kernel.Proofs.FamilyExecCommitDispatch
import Kernel.Proofs.RunGuardFaultRejectTyped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.ProcessRun (lm field fieldAddr field_nat role_eq)
open Direct.SysTransition (kernelCode)
open Kernel.Proofs.Direct.SlotModel.SysTransition (GuardBytes same_current)
open SlotModel.FaultDispatch (ExitStack Resources CleanupStep cleanupCost)
open SlotModel.FsRecovery.Close (ReleaseP UsedAt Retains)
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f z : PlatformState} {k j n l t : Nat} {ip : Addr} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem execExitStack : ExitStack 0x123fe70 := ⟨by decide,by decide⟩

structure ExecFailed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState)
    (l : Nat) (f : PlatformState) : Prop extends ExecKernelVisit w e sig b i j a l f where
  start : ExecExitStart i (view f)
  header : Frame ExecHeader a.cpu.external f.cpu.external
  reply : Frame ExecReplyBytes a.cpu.external f.cpu.external
  saved : ∃ rs m, ExecSaved rs m f.cpu.external

theorem ExecBranchVisit.failed (v : ExecBranchVisit w e sig b k i j a n l f)
    (call : ExecExitStart i (view f)) : ExecFailed w e sig b i j a l f :=
  ⟨v.toExecKernelVisit,call,v.header,v.reply,v.saved⟩

theorem ExecFailed.guards (v : ExecFailed w e sig b i j a l f)
    (cut : CommitEntry w e sig b k i ip j a) :
    Frame GuardBytes (traceWith e sig b k).cpu.external f.cpu.external := by
  refine (cut.frame.mono ?_).trans (v.header.mono fun _ hp => ExecHeader.guard hp)
  intro p hp
  refine ⟨hp.input,hp.outside i,?_⟩
  unfold ExecPre.ExecPreScratch
  rcases hp with cur | ⟨_,role⟩ <;> unfold Window at * <;> omega

theorem ExecFailed.current (v : ExecFailed w e sig b i j a l f)
    (cut : CommitEntry w e sig b k i ip j a) :
    ramReadU32 f.cpu.external lm.currentSlotAddr = i.val.toUInt32 := by
  obtain ⟨_,_,_,ent,_⟩ := cut.route
  exact (same_current (v.guards cut)).trans ent.origin.current

theorem ExecFailed.runnable (v : ExecFailed w e sig b i j a l f)
    (cut : CommitEntry w e sig b k i ip j a) : field f i lm.procStateOff = 1 := by
  obtain ⟨_,_,_,ent,_⟩ := cut.route
  have eq : field f i lm.procStateOff = field (traceWith e sig b k) i lm.procStateOff :=
    role_eq (off := lm.procStateOff) ((v.guards cut).mono fun _ hp => .inr hp) i (by decide) (by decide)
  exact eq.trans ent.origin.runnable

theorem ExecFailed.root (v : ExecFailed w e sig b i j a l f)
    (cut : CommitEntry w e sig b k i ip j a) :
    memLoad f.cpu.external (Direct.UserMap.cr3Addr i) 64 = c6iMetalLayout.slotPml4 i := by
  have addr : Direct.UserMap.cr3Addr i = fieldAddr i 728 := by
    apply BitVec.eq_of_toNat_eq
    rw [Direct.UserMap.cr3_nat,field_nat i (by omega)]
  rw [addr]
  refine (v.header.load ?_).trans cut.peers.active.root
  unfold Inside
  rw [field_nat i (by decide : 728 ≤ 912)]
  exact ⟨by omega,by omega,fun _ lo hi => .inr (.inl ⟨i,by unfold Window; omega⟩)⟩

theorem ExecFailed.faultResources (v : ExecFailed w e sig b i j a l f)
    (cut : CommitEntry w e sig b k i ip j a) : Resources i f.cpu.external := by
  have u := v.resources
  exact ⟨u.io.data,⟨u.root,u.io.data.slot⟩,u.directory i (v.runnable cut),u.tables.files,
    u.tables.balanced,u.tables.ends,u.tables.boot.fs⟩

abbrev ExecReleaseTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (f : PlatformState) (i : Fin 16) :=
  FaultDispatch.AvoidTrap.Step (ReleaseP (UsedAt (releasedRam (view f) i 0x123fe70))) w e sig

def ExecCleanupTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b f : PlatformState) (i : Fin 16) : Check := fun k c d o =>
  ExecReleaseTick w e sig f i k c d o ∨ FaultDispatch.PrepCleanup.CleanTick w e sig b k c d o

theorem ExecCleanupTick.strong (h : ExecCleanupTick w e sig b f i k c d o) :
    StrongTick w e sig b k c d o :=
  h.elim (fun hit => RunGuardCold.avoidTrapEdges hit) fun hit => RunGuardCold.cleanEdges hit

structure ExecOrphan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (l : Nat) (f : PlatformState) (t : Nat) (z : PlatformState) : Prop where
  path : Span e sig (CleanupStep w e sig) l f t z
  entry : OrphanEntry w e i 0x123fe70 0x201c48 f z
  release : ∃ u c, ReleaseVisit w e sig i i 0x123fe70 0x201c48 l f u c ∧
    Retains f.cpu.external c.cpu.external ∧ Span e sig (ExecReleaseTick w e sig f i) l f u c ∧
    (∀ q, UsedAt c.cpu.external q → UsedAt (releasedRam (view f) i 0x123fe70) q) ∧
    Span e sig (FaultDispatch.PrepCleanup.Tick w e sig) u c t z ∧
    u + cleanupCost f.cpu.external i i ≤ t

theorem ExecFailed.cleanupPlan (v : ExecFailed w e sig b i j a l f)
    (cut : CommitEntry w e sig b k i ip j a) :
    Resume.PlanCost e sig (ExecCleanupTick w e sig b f i)
      (releaseCost (view f) i 0x123fe70 + cleanupCost f.cpu.external i i) l f
      (ExecOrphan w e sig i l f) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have he := here.boot.2.1
  have rel := SlotModel.ProcessRun.releaseTyped (k := l) (sig := sig)
    (ad := 0x123fe70) (ret := 0x201c48) he (Trap.Selected.ofSlot v.selected)
    v.start.pc v.start.sp v.start.arg execExitStack v.start.ret
    (v.faultResources cut) (v.current cut)
  refine (rel.map (Q := ExecCleanupTick w e sig b f i) fun _ _ _ _ _ h =>
    .inl h).bind (m := cleanupCost f.cpu.external i i) ?_
  rintro u c ⟨visit,retains,span,sub⟩
  have clean := FaultDispatch.PrepCleanup.cleanOrphan (model := b) visit he execExitStack
    v.selected.image (visit.entry.cr3.trans (v.root cut))
  apply (clean.map (Q := ExecCleanupTick w e sig b f i) fun _ _ _ _ _ h => .inr h).weaken
  rintro t z ⟨path,ticks,time,out⟩
  exact ⟨path,out,u,c,visit,retains,span,sub,ticks,time⟩

theorem ExecOrphan.kernel (h : ExecOrphan w e sig i l f t z)
    (v : ExecFailed w e sig b i j a l f) : KernelState z :=
  ⟨h.path.fold (fun _ s => kernelCode s.cpu.CS) v.selected.kernel.cs
      (fun _ _ _ _ prev _ step => RunGuardCold.rejectCleanupCode step prev),
    h.entry.caches.ss v.selected.kernel.ss,h.entry.data.segments v.selected.kernel.data⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
