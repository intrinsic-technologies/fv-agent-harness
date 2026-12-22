import Kernel.Proofs.ProcessPathSemanticsJournal
import Kernel.Proofs.ProcessPathSemanticsCopy
import Kernel.Proofs.ProcessPathSemanticsUnique

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPath
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Guarantees.Transport
open Direct.FsRun (lm)
open Direct.NetRun.DenialVisit (Widen)
open SlotModel SlotModel.FsRun SlotModel.FsRun.Resolve
open ProcessFiles.Ordinary (Cost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {a b : PlatformState} {k j : Nat} {s ret : Addr} {i : Fin 16} {y z : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem ofComplete (done : PathWalk.Complete (view a) y s ret i z)
    (bytes : ExactCopy a i y) : ProcessPath.Post a i s ret z := by
  have h := done.1
  refine ⟨h,⟨h.pc,h.sp,h.bx,h.bp,h.r12,h.r13,h.r14,h.r15,h.original.nonblocking,
    h.frame,fun ok => (done.2 ok).1⟩,?_⟩
  intro ok orig va src vaEq links path arg
  obtain ⟨_,n,ax,small,ans⟩ := done.2 ok
  obtain ⟨raw,q⟩ := src.query vaEq links bytes ax small arg
  exact ans.lookup q z rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem domainOfComplete (done : PathWalk.Complete (view a) y s ret i z) :
    DomainPost (view a) z := by
  have fact : z.regs[0] = 0 → DomainPost (view a) z := by
    intro ok
    obtain ⟨_,_,_,_,ans⟩ := done.2 ok
    exact ans.domain z rfl
  exact ⟨fun ok => (fact ok).missing ok,fun ok => (fact ok).named ok⟩

private def reached (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a : PlatformState) (i : Fin 16) (s ret : Addr) (t : Nat) (c : PlatformState) : Prop :=
  CallResult w e sig k a s ret t c ∧
    ∃ z, ProcessPath.Post a i s ret z ∧ Matches z (view c) ∧ DomainPost (view a) z

private theorem walkPlan (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (span : Span e sig (CopyTick w e sig) k a j b)
    (rd : SlotModel.HighCert.Ready w e b) (ks : KernelState b) (keep : SlotModel.Kept a b)
    (data : SlotModel.DataKept a b) (hb : restricted w b.cpu.external)
    (copy : Copied (view a) s ret y) (bytes : ExactCopy a i y) (same : Matches y (view b))
    (st : Stack s) (caller : (view a).regs[7] = proc lm i) (buf : Buffer (view a).regs[2])
    (name : NameBuf (view a).regs[9])
    (sep : Separate (view a).regs[2] 256 (view a).regs[9] 61) (out : Outputs (view a) s)
    (low : ret.toNat < 2^30) :
    ∃ m, Cost e sig (WalkTickX w e sig) m j b (reached w e sig k a i s ret) := by
  obtain ⟨m,walk⟩ :=
    Kernel.Proofs.FileReplay.Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Resolve.PathWalk.resolve
      copy st buf name sep out low caller inputs.cwd inputs.parents
  have tail := ProcessFiles.Ordinary.follow (i := j) (P := Widen Registry.PC.Journal.kept)
    (Widen.input fun _ => Registry.PC.Journal.kept_input) handler rd.toReady ks walk same
  refine ⟨m,CopyGuard.Caller.PlanCost.weaken (CopyGuard.Caller.PlanCost.history tail) ?_⟩
  rintro l c ⟨path,_,ready',seg',keep',data',_,z,done,matched⟩
  have old := path.map (Q := WalkTick w e sig) fun _ _ _ _ _ hit => walkKept hit
  exact ⟨⟨ready',seg',keep.trans keep',data.trans data',walkRestricted old hb,
    ⟨z,done.1.original,matched⟩,j,b,span,old⟩,z,ofComplete done bytes,matched,domainOfComplete done⟩

theorem domainPlan : DomainPlan := by
  intro w e sig a s ret i k handler inputs seg hm pc sp st target caller buf name sep out low
  obtain ⟨m,pre⟩ := copyPlan (k := k) handler inputs seg pc sp st target caller buf
  suffices ∃ l, Cost e sig (CallTickS w e sig) (17+m+l) k a (reached w e sig k a i s ret) by
    obtain ⟨l,run⟩ := this
    exact ⟨17+m+l,by omega,run⟩
  apply CopyGuard.Caller.bindVariable (CopyGuard.Caller.PlanCost.map (Q := CallTickS w e sig)
    (CopyGuard.Caller.PlanCost.history pre) fun _ _ _ _ _ hit => Or.inl hit)
  rintro j b ⟨span,_,rd,ks,keep,data,y,⟨copy,bytes⟩,same,_⟩
  have old := span.map (Q := CopyTick w e sig) fun _ _ _ _ _ hit => copyKept hit.1.1
  have hb := old.fold (fun _ d => restricted w d.cpu.external) hm
    (fun _ _ _ _ prev _ hit => hit.1.1.retain prev)
  obtain ⟨l,tail⟩ := walkPlan handler inputs old rd ks keep data hb copy bytes same.direct st caller buf
    name sep out low
  exact ⟨l,CopyGuard.Caller.PlanCost.map tail fun _ _ _ _ _ hit => Or.inr hit⟩

theorem plan : Plan := domainPlan.plan

end Kernel.Proofs.Direct.ProcessPath
