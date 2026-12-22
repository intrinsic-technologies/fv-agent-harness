import Kernel.Proofs.UserCopyOtherReplay
import Kernel.Proofs.UserCopyOtherSites
import Kernel.Proofs.UserCopyCallerCost
import Kernel.Proofs.UserCopyCallerHandler
import Kernel.Proofs.FamilyPathsResolveLinkedPlan

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

copy_other_replay Kernel.Proofs.CopyWalk [] in
  Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Resolve.Linked.Copied.resolve

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.Linked
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {k j l : Nat} {s ret : Addr} {i : Fin 16} {y : View}

theorem walkPlanU (handler : KernelHandler w e sig)
    (span : Span e sig (CopyTick w e sig) k a j b)
    (rd : HighCert.Ready w e b) (ks : KernelState b) (keep : SlotModel.Kept a b)
    (data : SlotModel.DataKept a b) (hb : restricted w b.cpu.external)
    (copy : Copied (view a) s ret y) (same : Matches y (view b))
    (st : Stack s) (caller : (view a).regs[7] = proc lm i) (buf : Buffer (view a).regs[2])
    (name : NameBuf (view a).regs[9])
    (sep : Separate (view a).regs[2] 256 (view a).regs[9] 61) (out : Outputs (view a) s)
    (low : ret.toNat < 2^30) (cwdOk : (Resolve.cwd (view a).ram i).toNat < 256)
    (parents : ∀ p, p < 256 → (inoParent (view a).ram p).toNat < 256) :
    ∃ m, CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (WalkTickX w e sig) m j b (CallResult w e sig k a s ret) := by
  obtain ⟨m,walk⟩ := Kernel.Proofs.CopyWalk.Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Resolve.Linked.Copied.resolve
    copy st buf name sep out low caller cwdOk parents
  have tail := CopyGuard.followOther (i := j) (P := Widen Registry.PC.Journal.kept)
    (Widen.input fun _ => Registry.PC.Journal.kept_input) handler rd.toReady ks walk same
  refine ⟨m,(tail.history.weaken ?_).map (Q := CopyGuard.WithSite e sig i (WalkTickX w e sig))
    (fun _ _ _ _ _ hit => hit.withSite (i := i))⟩
  rintro l c ⟨path,_,ready',seg',keep',data',_,post⟩
  have old := path.map (Q := WalkTick w e sig) fun _ _ _ _ _ hit => walkKept hit.original
  exact ⟨ready',seg',keep.trans keep',data.trans data',walkRestricted old hb,post,j,b,span,old⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.Linked
