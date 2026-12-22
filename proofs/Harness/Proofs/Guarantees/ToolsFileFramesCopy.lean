import Kernel.Proofs.ProcessFilesListOutput
import Kernel.Proofs.ProcessPipeCallFollow
import Kernel.Proofs.FamilyVmMapLoggedVm

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.StartView
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable
open Kernel.Proofs Kernel.Proofs.Direct
open SlotModel.FsRun.FamilyFiles
open SlotModel.FsRun.FamilyFiles.VisitStatPath (OutStepS VTick)
open RunGuardCold.Fresh (SegEnd)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {a base : PlatformState} {n k : Nat} {i : Fin 16} {Q : View → Prop}

variable [Kernel.Proofs.NetworkConfig]

private abbrev FileTick (i : Fin 16) (J : Addr → UInt8 → Prop)
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  SlotModel.SysTransition.WithRx (SlotModel.NanoTime.Sys.WithControl
    (SlotModel.HighCert.KernelCode.Checked (fun _ => False) J w e sig
      (SlotModel.HighCert.TameCheckS (i ≠ 0) SlotModel.SysTransition.PhysKeep
        (fun _ => False) J w e sig)))

private theorem widenFileWitness {t : Nat} {h c : PlatformState} {x : View}
    {pc : Addr} {op : Form} {o : StepObs}
    {J L : Addr → UInt8 → Prop} {D : Addr → Prop} (sub : ∀ a v, J a v → L a v)
    (step : SlotModel.HighCert.Witness D J w e sig t h c o x pc op) :
    SlotModel.HighCert.Witness D L w e sig t h c o x pc op := by
  obtain ⟨_,ins,svc⟩ := step.bus
  have widen {d} (log : SlotModel.HighCert.Journal J d) : SlotModel.HighCert.Journal L d :=
    fun p v hit off => sub p v (log p v hit off)
  refine ⟨step.ready,step.segments,step.clear,?_,step.ip,step.same,step.guard,_,
    ⟨ins.uniform,ins.allowed,widen ins.recorded,ins.raw⟩,svc⟩
  cases step.site with
  | direct s => exact .direct s
  | memory s log => exact .memory s fun a => widen (log a)
  | dma s log => exact .dma s fun a => widen (log a)

private theorem widenFileTick {t : Nat} {u v : PlatformState} {o : StepObs}
    {J L : Addr → UInt8 → Prop} (sub : ∀ p v, J p v → L p v)
    (hit : FileTick i J w e sig t u v o) : FileTick i L w e sig t u v o := by
  obtain ⟨⟨⟨tr,tame,slot⟩,ctrl⟩,rx⟩ := hit
  refine ⟨⟨⟨?_,tame,?_⟩,ctrl⟩,rx⟩
  · cases tr with
    | issue step => exact .issue (widenFileWitness sub step)
    | pause wait => exact .pause wait
  · intro ne
    rcases slot ne with mem | ⟨y,pc,op,step,site⟩ | wait
    · exact .inl mem
    · exact .inr (.inl ⟨y,pc,op,widenFileWitness sub step,site⟩)
    · exact .inr (.inr wait)

private theorem fileCopyFrame {va : Addr} {len t : Nat} {c : PlatformState}
    (hw : valid w)
    (path : Span e sig (FileTick i (ProcessPipeCall.target a.cpu.external i va len) w e sig)
      k a t c) :
    Frame (fun p => (c6iMetalLayout.slotRange i).contains p ∧
      ¬ ProcessView.Buffer a i va.toNat len p) a.cpu.external c.cpu.external := by
  refine path.fold (fun _ z => Frame (fun p => (c6iMetalLayout.slotRange i).contains p ∧
    ¬ ProcessView.Buffer a i va.toNat len p) a.cpu.external z.cpu.external) (.refl _) ?_
  intro _ _ _ _ prev _ hit
  have tr := hit.1.1.1
  apply prev.trans
  refine SlotModel.Selected.traceFrame tr ?_ (fun _ hp =>
    (SlotModel.NanoTime.slot_outside hw i _ hp.1).1)
  intro p v mem hp
  have outside := SlotModel.NanoTime.slot_outside hw i p hp.1
  exact hp.2 (tr.trace.journal mem outside.2 outside.1.1)

theorem toolsCopyOutput {va : Addr} {len : Nat} {B : Check}
    (handler : SlotModel.KernelHandler w e sig)
    (rd : SlotModel.HighCert.Ready w e a) (kc : SlotModel.KernelState a)
    (hm : restricted w a.cpu.external) (ne : i ≠ 0)
    (sub : ∀ {t u v obs}, OutStepS w e sig i t u v obs → B t u v obs)
    (cert : SlotModel.HighCert.FileTrack (fun _ => True) w (i ≠ 0) SlotModel.SysTransition.PhysKeep
      (fun _ => False) (ProcessPipeCall.target a.cpu.external i va len) n (view a) Q) :
    ProcessFiles.Ordinary.Cost e sig (VTick B w e sig base) n k a (fun l c =>
      SegEnd w e sig base k a l c ∧
      (∃ z, Q z ∧ Direct.HighCert.Matches (fun _ => False) z (view c)) ∧
      Frame (fun p => (c6iMetalLayout.slotRange i).contains p ∧
        ¬ ProcessView.Buffer a i va.toNat len p) a.cpu.external c.cpu.external) := by
  have root : OutRoot i a := fun zero => (ne zero).elim
  have narrow := CopyGuard.Caller.PlanCost.weaken (SlotModel.HighCert.FileTrack.follow
    (i := k) cert (SlotModel.SysTransition.targetSafe rd.world) handler rd kc (.refl _)
    (.refl _) Direct.HighCert.Policy.none trivial (fun p => outPause p)) fun h => h.2
  have widen : ∀ p v, ProcessPipeCall.target a.cpu.external i va len p v →
      SlotModel.UserCopy.Bulk.slotStores true i p v :=
    fun _ _ ⟨_,_,hit⟩ => ⟨rfl,userByteAddress_in_slot hit⟩
  have path := CopyGuard.Caller.PlanCost.map
    (Q := FileTick i (SlotModel.UserCopy.Bulk.slotStores true i) w e sig)
    (CopyGuard.Caller.PlanCost.history narrow) (fun _ _ _ _ _ hit => widenFileTick widen hit)
  have keep := CopyGuard.Caller.costCarry
    (H := fun _ z => restricted w z.cpu.external ∧ OutRoot i z)
    (X := VTick B w e sig base) (CopyGuard.Caller.PlanCost.history path) ⟨hm,root⟩ (by
      intro t u v obs _ hit old
      have raw : OutRaw w e sig i t u v obs := ⟨⟨⟨hit.1.1.1,hit.1.1.2.1⟩,hit.1.2⟩,hit.2⟩
      have rich := outPromote raw old.2
      have trace := hit.1.1.1
      refine ⟨⟨sub ⟨rich,ne,SlotModel.HighCert.slotEdgeK_of hit⟩,outPaired base rd.world rich old.1⟩,
        trace.retain old.1,?_⟩
      intro zero v' act
      rw [trace.root] at act
      exact old.2 zero v' act)
  refine (CopyGuard.Caller.PlanCost.history (CopyGuard.Caller.PlanCost.map
    (Q := VTick B w e sig base) keep (fun _ _ _ _ _ hit => hit.2))).weaken ?_
  rintro l c ⟨body,_,⟨raw,_,exactPath,_,res⟩,_⟩
  have seg := outSeg base (i := i) (Q := Q)
    (raw.map fun _ _ _ _ _ hit => ⟨⟨⟨hit.1.1.1,hit.1.1.2.1⟩,hit.1.2⟩,hit.2⟩)
    (body.map fun _ _ _ _ _ hit => VTick.tick hit) res
  obtain ⟨_,_,_,_,z,post,mt,_⟩ := res
  exact ⟨seg.1,⟨z,post,mt⟩,fileCopyFrame rd.world exactPath⟩

end Harness.Proofs.ProcessWorkspace.StartView
