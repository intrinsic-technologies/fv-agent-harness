import Kernel.Proofs.FamilyPathsResolveLinkedJournal
import Kernel.Proofs.FamilyPathsResolveRxCheck

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.Linked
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
  obtain ⟨m,walk⟩ := Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Resolve.Linked.Copied.resolve
    copy st buf name sep out low caller cwdOk parents
  have tail := Registry.PC.Avoid.followOther (i := j) (P := Widen Registry.PC.Journal.kept)
    (Widen.input fun _ => Registry.PC.Journal.kept_input) handler rd.toReady ks walk same
  refine ⟨m,tail.history.weaken ?_⟩
  rintro l c ⟨path,_,ready',seg',keep',data',_,post⟩
  have old := path.map (Q := WalkTick w e sig) fun _ _ _ _ _ hit => walkKept hit
  exact ⟨ready',seg',keep.trans keep',data.trans data',walkRestricted old hb,post,j,b,span,old⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.Linked
