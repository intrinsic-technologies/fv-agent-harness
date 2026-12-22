import Kernel.Proofs.FamilyExecSlotImage
import Kernel.Proofs.FamilyExecSlotSweepPlan
import Kernel.Proofs.FamilyExecCommitOrphan
import Kernel.Proofs.FamilyExecCommitInput
import Kernel.Proofs.ProcessDescriptorsExec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.ProcessRun (Regs entryAddr)
open Direct.FsRun (poolWords RuntimeTables Records)
open SlotModel.FsRecovery.Close (Exit)
open Kernel.Proofs.Registry (ChannelState)
open Kernel.Proofs.Registry.PC
open Assembly.Slice (StrongTick CheckedTick UserResources)
open NetRun.DenialVisit (PassiveEffects VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c : PlatformState} {k j n : Nat} {ip : Addr} {o : StepObs}

def ExecImageTickS (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :
    Check := fun k a c o => ExecLeafTick w e sig k a c o ∨ ∃ U, ExecSweepTickS i U w e sig k a c o

theorem ExecImageTickS.old (h : ExecImageTickS i w e sig k a c o) : ExecImageTick i w e sig k a c o := by
  rcases h with h | ⟨U,h⟩
  · exact .inl (execLeafJournal h)
  · exact .inr ⟨U,h.old⟩

theorem ExecImageTickS.visitEffects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hit : ExecImageTickS i w e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k)) :
    PassiveEffects VisitInvariant w e sig b k := by
  rcases hit with h | ⟨_,h⟩
  · exact NetRun.DenialVisit.Leaf.visitEffects hb edge h
  · exact ExecSweepTickS.visitEffects hb edge h

theorem CommitInput.imageCallS (cut : CommitInput w e sig b k i ip j a) (other : i ≠ 0) :
    Resume.PlanCost e sig (ExecImageTickS i w e sig) (execImageCost i (view a)) j a
      (AtImageCall w e sig b i a) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have handler : KernelHandler w e sig := kernelHandler here.boot.2.1
  obtain ⟨owner,channels⟩ := cut.common.channels
  have ch : ChannelState (traceWith e sig b) j owner :=
    ⟨cut.seen,cut.common.roles,channels⟩
  obtain ⟨_,_,start⟩ := cut.ready
  have lead := imageSetupLeaf (j := j) handler cut.selected.ready cut.selected.kernel start
  unfold execImageCost
  apply (lead.history.map (Q := ExecImageTickS i w e sig) (fun _ _ _ _ _ h => .inl h)).bind
  rintro j₁ d ⟨beforeL,_,rd,sd,kd,dd,md,y,call,my⟩
  have before := beforeL.map (Q := Journal.Step w e sig) fun _ _ _ _ _ h => execLeafJournal h
  obtain ⟨covD,stateD,_⟩ := before.traced cut.state cut.covered
  have chD := ch.journal cut.state cut.covered before
  have fixD := ProcessDescriptors.Fixed.journal cut.common.fixed cut.seen cut.state cut.covered before
  have sweep := (call.planS (k := j₁) cut.resources.tables handler rd sd my).recount call.cost
  apply (sweep.history.map (Q := ExecImageTickS i w e sig)
    (fun _ _ _ _ _ h => .inr ⟨_,h⟩)).bind
  rintro j₂ f ⟨middleS,_,rf,sf,kf,df,mf,z,out,mz⟩
  have middle := middleS.map fun _ _ _ _ _ h => ExecSweepTickS.old h
  obtain ⟨covF,stateF,_⟩ := middle.traced stateD covD
  have chF := execSweepChannels middle stateD covD other chD my (call.tables cut.resources.tables)
    out mz
  have leJ := SlotModel.FaultDispatch.RolesCut.span_le before
  have leF := SlotModel.FaultDispatch.RolesCut.span_le middle
  have caller := cut.caller.extend leJ
    (BlockFrame.KernelSpan.span cut.state cut.covered before (fun hit => hit.1.kernel.priv.1))
  have fixF := ProcessDescriptors.Fixed.execSweep middle stateD covD fixD chD.seen caller my
    (call.tables cut.resources.tables) out mz
    (fun f hist => cut.excluded f (fun u lt c => hist u (by omega) c))
  have last := imageTailLeaf (j := j₂) handler rf sf call out mz
  apply (last.history.map (Q := ExecImageTickS i w e sig) (fun _ _ _ _ _ h => .inl h)).weaken
  rintro l c ⟨tailL,_,rc,sc,kc,dc,mc,t,img,mt⟩
  have tail := tailL.map (Q := Journal.Step w e sig) fun _ _ _ _ _ h => execLeafJournal h
  exact ⟨rc,sc,(kd.trans kf).trans kc,(dd.trans df).trans dc,mc.trans (mf.trans md),
    ⟨owner,chF.journal stateF covF tail⟩,
    ProcessDescriptors.Fixed.journal fixF chF.seen stateF covF tail,y,z,t,call,out,img,mt⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
