import Lean
import Kernel.Proofs.FamilyExecCommitInput
import Kernel.Proofs.FamilyExecCommitTransfer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family

section
open Lean Elab Command
set_option autoImplicit false

private def inputName (n : Name) : Name :=
  if (``CommitEntry).isPrefixOf n then n.replacePrefix ``CommitEntry ``CommitInput
  else n.appendAfter "From"

private def inputExpr (env : Environment) (e : Expr) : Expr :=
  e.replace fun x => match x with
    | .const n us =>
      if (`Kernel.Proofs.Direct.SlotModel.ProcessRun.Family).isPrefixOf n &&
          env.contains (inputName n) then some (mkConst (inputName n) us)
      else none
    | _ => none

elab "exec_commit_from " id:ident : command => do
  let src := `Kernel.Proofs.Direct.SlotModel.ProcessRun.Family ++ id.getId
  let env ← getEnv
  let some (.thmInfo d) := env.find? src | throwError "Expected an exec theorem at {src}"
  unless d.type.getUsedConstants.contains ``CommitEntry do
    throwError "Expected a commit entry in {src}"
  let type := inputExpr env d.type
  let value := inputExpr env d.value
  unless type.getUsedConstants.contains ``CommitInput do
    throwError "Missing CommitInput in the new statement of {src}"
  liftCoreM <| addDecl (.thmDecl { name := inputName src, type, value, levelParams := d.levelParams })
end

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.ProcessRun (lm field field_load role_eq)
open Kernel.Proofs.Direct.SlotModel.SysTransition
  (GuardBytes same_current slotNum current_load stateCell state_field)
open Direct.NetRun.DenialVisit (Transfer)
open SlotModel.NetRun.Denial (LiveKept)
open Assembly.Slice (ExitedStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

theorem CommitInput.survivors {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a : PlatformState} {k l : Nat} {i : Fin 16} {ip : Addr}
    (h : CommitInput w e sig b k i ip l a) :
    ExecSurvivors i (traceWith e sig b k).cpu.external a.cpu.external :=
  h.peerFrame

exec_commit_from CommitEntry.others
exec_commit_from CommitEntry.freshVisit
exec_commit_from CommitEntry.imageCall
exec_commit_from CommitEntry.imagePlan

section
variable {i : Fin 16} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k j n l : Nat} {ip : Addr}

theorem ExecImageVisit.guardsFrom (v : ExecImageVisit w e sig b k i j a n l c)
    (cut : CommitInput w e sig b k i ip j a) :
    Frame GuardBytes (traceWith e sig b k).cpu.external c.cpu.external := by
  refine cut.frame.trans (v.frame.mono ?_)
  intro p hp
  rcases hp with cur | ⟨s,role⟩
  · exact .inl (by unfold Window at cur ⊢; omega)
  · exact .inr (.inl ⟨s,by unfold Window at role ⊢; omega⟩)

theorem ExecImageVisit.activeFrom (v : ExecImageVisit w e sig b k i j a n l c)
    (cut : CommitInput w e sig b k i ip j a) :
    Direct.UserMap.current c.cpu.external i = true := by
  obtain ⟨_,_,ent⟩ := cut.dispatch
  have cur := (same_current (v.guardsFrom cut)).trans ent.origin.current
  exact (Direct.UserMap.current_iff cur i).mpr rfl

end

exec_commit_from ExecImageVisit.root
exec_commit_from ExecImageVisit.unmapPlan
exec_commit_from ExecKernelVisit.history
exec_commit_from ExecKernelVisit.available
exec_commit_from CommitEntry.loadPlan
exec_commit_from ExecMapState.pagePlan
exec_commit_from ExecMapState.beginPlan
exec_commit_from ExecMapLoop.cyclePlan
exec_commit_from ExecMapLoop.repeatPlan
exec_commit_from ExecMapState.mapPlan

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b d f : PlatformState} {k j n l t : Nat} {ip : Addr}

theorem ExecFailed.guardsFrom (v : ExecFailed w e sig b i j a l f)
    (cut : CommitInput w e sig b k i ip j a) :
    Frame GuardBytes (traceWith e sig b k).cpu.external f.cpu.external :=
  cut.frame.trans (v.header.mono fun _ hp => ExecHeader.guard hp)

theorem ExecFailed.currentFrom (v : ExecFailed w e sig b i j a l f)
    (cut : CommitInput w e sig b k i ip j a) :
    ramReadU32 f.cpu.external lm.currentSlotAddr = i.val.toUInt32 := by
  obtain ⟨_,_,ent⟩ := cut.dispatch
  exact (same_current (v.guardsFrom cut)).trans ent.origin.current

theorem ExecFailed.runnableFrom (v : ExecFailed w e sig b i j a l f)
    (cut : CommitInput w e sig b k i ip j a) : field f i lm.procStateOff = 1 := by
  obtain ⟨_,_,ent⟩ := cut.dispatch
  have eq : field f i lm.procStateOff = field (traceWith e sig b k) i lm.procStateOff :=
    role_eq (off := lm.procStateOff) ((v.guardsFrom cut).mono fun _ hp => .inr hp) i
      (by decide) (by decide)
  exact eq.trans ent.origin.runnable

exec_commit_from ExecFailed.root
exec_commit_from ExecFailed.faultResources
exec_commit_from ExecFailed.cleanupPlan
exec_commit_from CommitEntry.replyWords
exec_commit_from ExecFailed.owns
exec_commit_from ExecReturned.exited
exec_commit_from ExecFailed.exitedPlan
exec_commit_from ExecLoadVisit.physicalInode
exec_commit_from ExecBranchVisit.mapOrExit
exec_commit_from CommitEntry.mappedPlan

exec_commit_from ExecKernelVisit.copyPlan
exec_commit_from ExecKernelVisit.copyVisitPlan
exec_commit_from ExecStackState.copyPlan
exec_commit_from ExecStringEntry.strings
exec_commit_from ExecMapped.stringsPlan
exec_commit_from ExecVectorEntry.vectors
exec_commit_from ExecStrings.vectorsPlan
exec_commit_from ExecMapped.stackPlan

exec_commit_from ExecKernelVisit.resetTrackPlan
exec_commit_from ExecStackState.root
exec_commit_from ExecStackState.fillPlan
exec_commit_from ExecVectors.clearPlan
exec_commit_from ExecFxCall.returnPlan
exec_commit_from ExecVectors.fxPlan
exec_commit_from ExecVectors.resetPlan

theorem CommitInput.guards (cut : CommitInput w e sig b k i ip j a) :
    Frame GuardBytes (traceWith e sig b k).cpu.external a.cpu.external :=
  cut.frame

theorem CommitInput.current (cut : CommitInput w e sig b k i ip j a) :
    Schedule.current a.cpu.external = (slotNum i).setWidth 32 := by
  obtain ⟨_,_,ent⟩ := cut.dispatch
  rw [Schedule.current,current_load,same_current cut.frame,ent.origin.current]
  exact (by decide +kernel : ∀ v : Fin 16,
    v.val.toUInt32.toBitVec = (slotNum v).setWidth 32) i

exec_commit_from ExecIndexed.checks
exec_commit_from ExecIndexed.ownerPlan
exec_commit_from ExecVectors.restorePlan
exec_commit_from ExecRestoring.guards

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecRestoring.runnableFrom [Kernel.Proofs.NetworkConfig] (v : ExecRestoring w e sig b i j a d.cpu.external l f)
    (vec : ExecVectors w e sig b i j a n t d) (cut : CommitInput w e sig b k i ip j a) :
    memLoad f.cpu.external (stateCell i) 32 = 1 := by
  obtain ⟨_,_,ent⟩ := cut.dispatch
  have eq : field f i lm.procStateOff = field (traceWith e sig b k) i lm.procStateOff :=
    role_eq (off := lm.procStateOff) ((v.guardsFrom vec cut).mono fun _ hp => .inr hp) i
      (by decide) (by decide)
  have value : Transport.procField lm f i 688 = 1 := eq.trans ent.origin.runnable
  rw [state_field,field_load _ _ (by decide),value]
  rfl

exec_commit_from ExecCommitted.success
exec_commit_from ExecRestoring.fresh
exec_commit_from ExecCommitted.freshPlan
exec_commit_from ExecVectors.freshPlan
exec_commit_from ExecMapped.freshPlan
exec_commit_from commitRaw
exec_commit_from commitPlan
exec_commit_from ExecReturned.liveKept
exec_commit_from ExecFailed.exitedLive

theorem CommitInput.transfer (cut : CommitInput w e sig b k i ip j a)
    (nr : (regRax (traceWith e sig b k).cpu).toNat = 23)
    (actual : traceWith e sig b l = f)
    (stop : ExecFreshVisit w e sig b k i l f ∨ ExitedStop w e sig b k i l f)
    (kept : LiveKept i (traceWith e sig b k).cpu.external f.cpu.external) :
    Transfer (traceWith e sig b) k l := by
  rintro u (refused | ⟨waiting,other⟩) _
  · rcases refused.2.2 with (hr | hr) | hr <;> rw [hr] at nr <;> contradiction
  obtain ⟨_,_,ent⟩ := cut.dispatch
  have ne : u ≠ i := by
    intro eq
    subst u
    exact other ⟨ent.origin.entered.1,ent.origin.entered.2.1⟩
  have priv : f.cpu.CPL = 0 :=
    stop.elim (fun fresh => fresh.selected.ready.core.priv) fun exited => exited.1.ready.core.priv
  rw [actual]
  refine ⟨fun active => ?_,fun _ => kept u ne waiting.1 waiting.2⟩
  have bad := active.1
  rw [priv] at bad
  contradiction

exec_commit_from ExecBranchVisit.finishLive
exec_commit_from commitTransfer

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
