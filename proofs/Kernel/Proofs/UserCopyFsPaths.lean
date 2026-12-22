import Kernel.Proofs.UserCopyResolve
import Kernel.Proofs.UserCopyFsRule
import Kernel.Proofs.FamilyPathsRemoveHandlerFilter
import Kernel.Proofs.FamilyVmRenamePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept EndAt SegEnd)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h : PlatformState} {j k l n : Nat} {i : Fin 16} {ip : Addr} {x y : View}

variable {q : Kind} {m : Ram} {rs : Regs}

theorem Call.resolveU (h : Call q i rs m x) (mt : Matches x (view a))
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (ks : KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, 0 < cost ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (Resolve.CallTickS w e sig) cost k a
      (Resolve.Linked.CallResult w e sig k a 0x123fe40 (q.pc 42)) := by
  have fetch : memLoad (view a).ram 0x123fef8 64 = q.pc 42 := by
    refine (mt.mem.load (n := 64) ?_).trans h.ret
    slot_guard []
  have out : Resolve.Outputs (view a) 0x123fe40 := by
    constructor <;> simp only [mt.regs,h.dir,h.ino] <;> decide
  refine Resolve.Linked.resolvePlanU handler inputs.ready ks hm (mt.pc.trans h.pc)
    (by rw [mt.regs]; exact h.sp) ⟨by decide,by decide⟩ fetch
    (by rw [mt.regs]; exact h.proc) ?_ inputs.layout inputs.tree inputs.back inputs.slot ?_
    ?_ out (by cases q <;> decide) inputs.cwd inputs.parents (by rw [mt.regs,h.path]; decide)
  · rw [mt.regs,h.path]
    exact ⟨by decide,by decide⟩
  · rw [mt.regs,h.name]
    exact ⟨by decide,by decide⟩
  · rw [mt.regs,h.name,h.path]
    decide

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept EndAt SegEnd)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC
open Paths (PathEffectF PathResultF BodyTick pathWalkS pathTypedS pathScratch callerUid)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h : PlatformState} {j k l n : Nat} {i : Fin 16} {ip : Addr} {x y : View}
    {m : Ram} {rs : Regs}

theorem OldCall.resolveU (c : OldCall i rs m x) (mt : Matches x (view a))
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (ks : KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, 0 < cost ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (Resolve.CallTickS w e sig) cost k a
      (Resolve.Linked.CallResult w e sig k a 0x123fe20 0x204ae6) := by
  refine Resolve.Linked.resolvePlanU handler inputs.ready ks hm (mt.pc.trans c.pc)
    (by rw [mt.regs]; exact c.sp) ⟨by decide,by decide⟩ (c.fetch mt)
    (by rw [mt.regs]; exact c.proc) ?_ inputs.layout inputs.tree inputs.back inputs.slot ?_
    ?_ (c.outputs mt) (by decide) inputs.cwd inputs.parents (by rw [mt.regs,c.path]; decide)
  · rw [mt.regs,c.path]
    exact ⟨by decide,by decide⟩
  · rw [mt.regs,c.name]
    exact ⟨by decide,by decide⟩
  · rw [mt.regs,c.name,c.path]
    decide

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept EndAt SegEnd)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC
open Paths (PathEffectF PathResultF BodyTick pathWalkS pathTypedS pathScratch callerUid)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h : PlatformState} {j k l n : Nat} {i : Fin 16} {ip : Addr} {x y : View}
    {m : Ram} {rs : Regs}

theorem NewCall.resolveU {nr : Ram} (c : NewCall i rs nr x) (mt : Matches x (view a))
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (ks : KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, 0 < cost ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (Resolve.CallTickS w e sig) cost k a
      (Resolve.Linked.CallResult w e sig k a 0x123fe20 0x204b09) := by
  refine Resolve.Linked.resolvePlanU handler inputs.ready ks hm (mt.pc.trans c.pc)
    (by rw [mt.regs]; exact c.sp) ⟨by decide,by decide⟩ (c.fetch mt)
    (by rw [mt.regs]; exact c.proc) ?_ inputs.layout inputs.tree inputs.back inputs.slot ?_
    ?_ (c.outputs mt) (by decide) inputs.cwd inputs.parents (by rw [mt.regs,c.path]; decide)
  · rw [mt.regs,c.path]
    exact ⟨by decide,by decide⟩
  · rw [mt.regs,c.name]
    exact ⟨by decide,by decide⟩
  · rw [mt.regs,c.name,c.path]
    decide

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

copy_other_replay Kernel.Proofs.CopyTrack [] in
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.enter
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Resolved.routeF
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Selected.editF
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.renameEnter
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.OldResolved.next
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Resolved.route

fs_handler [
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Call.resolveS => Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Call.resolveU,
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.OldCall.resolveS => Kernel.Proofs.Direct.SlotModel.FsRun.Rename.OldCall.resolveU,
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.NewCall.resolveS => Kernel.Proofs.Direct.SlotModel.FsRun.Rename.NewCall.resolveU
] in
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.bodyF
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.renameBody
