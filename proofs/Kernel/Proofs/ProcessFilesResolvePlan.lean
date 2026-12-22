import Kernel.Proofs.ProcessFilesResolveJournal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.Signed
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {k j l : Nat} {s ret : Addr} {i : Fin 16} {y : View}

structure CallResult (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a : PlatformState) (s ret : Addr) (l : Nat) (c : PlatformState) : Prop where
  ready : SlotModel.Ready w e c
  kernel : KernelState c
  kept : SlotModel.Kept a c
  data : SlotModel.DataKept a c
  memory : restricted w c.cpu.external
  result : ∃ y, Post (view a) s ret y ∧ Matches y (view c)
  route : ∃ j b, Span e sig (CopyTick w e sig) k a j b ∧ Span e sig (WalkTick w e sig) j b l c

theorem CallResult.original (h : CallResult w e sig k a s ret l c) :
    Resolve.CallResult w e sig k a s ret l c := by
  obtain ⟨z,post,mt⟩ := h.result
  exact ⟨h.ready,h.kernel,h.kept,h.data,h.memory,⟨z,post.original,mt⟩,h.route⟩

theorem walkPlanX (handler : KernelHandler w e sig)
    (span : Span e sig (CopyTick w e sig) k a j b)
    (rd : HighCert.Ready w e b) (ks : KernelState b) (keep : SlotModel.Kept a b)
    (data : SlotModel.DataKept a b) (hb : restricted w b.cpu.external)
    (copy : Copied (view a) s ret y) (same : Matches y (view b))
    (st : Stack s) (caller : (view a).regs[7] = proc lm i) (buf : Buffer (view a).regs[2])
    (name : NameBuf (view a).regs[9])
    (sep : Separate (view a).regs[2] 256 (view a).regs[9] 61) (out : Outputs (view a) s)
    (low : ret.toNat < 2^30) (cwdOk : (Resolve.cwd (view a).ram i).toNat < 256)
    (parents : ∀ p, p < 256 → (inoParent (view a).ram p).toNat < 256) :
    ∃ m, Resume.PlanCost e sig (WalkTickX w e sig) m j b (CallResult w e sig k a s ret) := by
  obtain ⟨m,walk⟩ := Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Resolve.Signed.Copied.resolve
    copy st buf name sep out low caller cwdOk parents
  have tail := Registry.PC.Avoid.followOther (i := j) (P := Widen Registry.PC.Journal.kept)
    (Widen.input fun _ => Registry.PC.Journal.kept_input) handler rd.toReady ks walk same
  refine ⟨m,tail.history.weaken ?_⟩
  rintro l c ⟨path,_,ready',seg',keep',data',_,post⟩
  have old := path.map (Q := WalkTick w e sig) fun _ _ _ _ _ hit => walkKept hit
  exact ⟨ready',seg',keep.trans keep',data.trans data',walkRestricted old hb,post,j,b,span,old⟩

theorem resolvePlanS (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e a) (seg : KernelState a) (hm : restricted w a.cpu.external)
    (pc : (view a).pc = 0x203f10) (sp : (view a).regs[4] = s+184)
    (st : Stack s) (target : memLoad (view a).ram (s+184) 64 = ret)
    (caller : (view a).regs[7] = proc lm i) (buf : Buffer (view a).regs[2])
    (layout : Direct.UserMap.LayoutWords (view a).ram) (tree : UserState.Tree (view a).ram i)
    (back : UserRun.SlotBacked (view a).ram i) (slot : i ≠ 0)
    (name : NameBuf (view a).regs[9])
    (sep : Separate (view a).regs[2] 256 (view a).regs[9] 61) (out : Outputs (view a) s)
    (low : ret.toNat < 2^30) (cwdOk : (Resolve.cwd (view a).ram i).toNat < 256)
    (parents : ∀ p, p < 256 → (inoParent (view a).ram p).toNat < 256) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (CallTickS w e sig) cost k a
      (CallResult w e sig k a s ret) := by
  obtain ⟨m,pre⟩ := copyPlanS (k := k) handler ready seg pc sp st target
    caller buf layout tree back slot
  suffices ∃ l, Resume.PlanCost e sig (CallTickS w e sig) (17+m+l) k a
      (CallResult w e sig k a s ret) by
    obtain ⟨l,run⟩ := this
    exact ⟨17+m+l,by omega,run⟩
  apply RunGuardCold.Cost.bindVariable (pre.history.map (Q := CallTickS w e sig)
    fun _ _ _ _ _ hit => Or.inl hit)
  rintro j b ⟨span,_,rd,ks,keep,data,y,copy,same,_⟩
  have old := span.map (Q := CopyTick w e sig) fun _ _ _ _ _ hit => copyKept hit.1.1
  have hb := old.fold (fun _ d => restricted w d.cpu.external) hm
    (fun _ _ _ _ prev _ hit => hit.1.1.retain prev)
  obtain ⟨l,tail⟩ := walkPlanX handler old rd ks keep data hb copy same.direct st caller buf
    name sep out low cwdOk parents
  exact ⟨l,tail.map fun _ _ _ _ _ hit => Or.inr hit⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.Signed
