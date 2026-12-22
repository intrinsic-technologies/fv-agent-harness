import Kernel.Proofs.ProcessFileRegularLiveWalkJournal
import Kernel.Proofs.ProcessPathSemanticsPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Transport Kernel.Proofs.KernelObjects.Ramfs
open Direct.FsRun (lm)
open Direct.NetRun.DenialVisit (Widen)
open SlotModel SlotModel.FsRun SlotModel.FsRun.Resolve
open ProcessFiles.Ordinary (Cost)
open ProcessPath (ExactCopy copyPlan ofComplete domainOfComplete DomainPost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {a b : PlatformState} {k j : Nat} {s ret : Addr} {i : Fin 16} {y : View}

private def reachedLive (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a : PlatformState) (i : Fin 16) (s ret : Addr) (t : Nat) (c : PlatformState) : Prop :=
  CallResult w e sig k a s ret t c ∧
    ∃ z, ProcessPath.Post a i s ret z ∧ Matches z (view c) ∧ DomainPost (view a) z ∧ LivePost (view a) z i

private theorem walkPlanLive (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (span : Span e sig (CopyTick w e sig) k a j b)
    (rd : SlotModel.HighCert.Ready w e b) (ks : KernelState b) (keep : SlotModel.Kept a b)
    (data : SlotModel.DataKept a b) (hb : restricted w b.cpu.external)
    (copy : Copied (view a) s ret y) (bytes : ExactCopy a i y) (same : Matches y (view b))
    (st : Stack s) (caller : (view a).regs[7] = proc lm i) (buf : Buffer (view a).regs[2])
    (name : NameBuf (view a).regs[9])
    (sep : Separate (view a).regs[2] 256 (view a).regs[9] 61) (out : Outputs (view a) s)
    (low : ret.toNat < 2^30) :
    ∃ m, Cost e sig (WalkTickX w e sig) m j b (reachedLive w e sig k a i s ret) := by
  obtain ⟨m,walk⟩ :=
    Kernel.Proofs.FileReplay.Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Resolve.PathWalk.walkLive
      copy st buf name sep out low caller inputs.cwd inputs.parents
  have tail := ProcessFiles.Ordinary.follow (i := j) (P := Widen Registry.PC.Journal.kept)
    (Widen.input fun _ => Registry.PC.Journal.kept_input) handler rd.toReady ks walk same
  refine ⟨m,CopyGuard.Caller.PlanCost.weaken (CopyGuard.Caller.PlanCost.history tail) ?_⟩
  rintro l c ⟨path,_,ready',seg',keep',data',_,z,⟨done,live⟩,matched⟩
  have old := path.map (Q := WalkTick w e sig) fun _ _ _ _ _ hit => walkKept hit
  exact ⟨⟨ready',seg',keep.trans keep',data.trans data',walkRestricted old hb,
    ⟨z,done.1.original,matched⟩,j,b,span,old⟩,z,ofComplete done bytes,matched,domainOfComplete done,live⟩

theorem livePlan : LivePlan := by
  intro w e sig a s ret i k handler inputs seg hm pc sp st target caller buf name sep out low
  obtain ⟨m,pre⟩ := copyPlan (k := k) handler inputs seg pc sp st target caller buf
  suffices ∃ l, Cost e sig (CallTickS w e sig) (17+m+l) k a (reachedLive w e sig k a i s ret) by
    obtain ⟨l,run⟩ := this
    exact ⟨17+m+l,by omega,run⟩
  apply CopyGuard.Caller.bindVariable (CopyGuard.Caller.PlanCost.map (Q := CallTickS w e sig)
    (CopyGuard.Caller.PlanCost.history pre) fun _ _ _ _ _ hit => Or.inl hit)
  rintro j b ⟨span,_,rd,ks,keep,data,y,⟨copy,bytes⟩,same,_⟩
  have old := span.map (Q := CopyTick w e sig) fun _ _ _ _ _ hit => copyKept hit.1.1
  have hb := old.fold (fun _ d => restricted w d.cpu.external) hm
    (fun _ _ _ _ prev _ hit => hit.1.1.retain prev)
  obtain ⟨l,tail⟩ := walkPlanLive handler inputs old rd ks keep data hb copy bytes same.direct st caller buf
    name sep out low
  exact ⟨l,CopyGuard.Caller.PlanCost.map tail fun _ _ _ _ _ hit => Or.inr hit⟩

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
