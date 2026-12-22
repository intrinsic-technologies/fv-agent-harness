import Kernel.Proofs.UserCopyResolve
import Kernel.Proofs.AssemblyExecResolver

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a : PlatformState} {k : Nat} {i : Fin 16}

theorem resolveActualPlanU {rs : Direct.ProcessRun.Regs} {m : Ram} {z : View}
    (handler : KernelHandler w e sig) (ready : HighCert.Ready w e a) (seg : KernelState a)
    (hm : restricted w a.cpu.external) (h : AtResolveUser rs m z)
    (entry : Direct.Matches z (view a))
    (caller : rs[7] = proc lm i)
    (layout : Direct.UserMap.LayoutWords (view a).ram) (tree : UserState.Tree (view a).ram i)
    (back : UserRun.SlotBacked (view a).ram i) (slot : i ≠ 0)
    (cwdOk : (FsRun.Resolve.cwd (view a).ram i).toNat < 256)
    (parents : ∀ p, p < 256 → (KernelObjects.Ramfs.inoParent (view a).ram p).toNat < 256) :
    ∃ cost, 0 < cost ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (FsRun.Resolve.CallTickS w e sig) cost k a
      (fun l c => FsRun.Resolve.Linked.CallResult w e sig k a 0x123fdb0 0x205039 l c ∧
        ResolveReturned rs (view c)) := by
  have args := (resolveArgs h).transfer entry
  have procAt : (view a).regs[7] = proc lm i := by rw [entry.regs,h.proc,caller]
  obtain ⟨cost,pos,plan⟩ := FsRun.Resolve.Linked.resolvePlanU (k := k) handler ready seg hm
    (entry.pc.trans h.pc) args.sp args.stack args.target procAt args.buf layout tree back slot
    args.name args.sep args.out args.low cwdOk parents (.inl (by rw [entry.regs,h.buf]))
  refine ⟨cost,pos,plan.weaken ?_⟩
  intro l c r
  obtain ⟨y,post,mt⟩ := r.result
  exact ⟨r,resolveActualReturn h entry post.original mt⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
