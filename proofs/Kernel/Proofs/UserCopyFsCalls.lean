import Kernel.Proofs.UserCopyResolve
import Kernel.Proofs.UserCopyFsRule
import Kernel.Proofs.FsSyscallOpenQueueBody
import Kernel.Proofs.VisitStatPathTick
import Kernel.Proofs.VisitChmodResolve
import Kernel.Proofs.NicAdminChdirFilter

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept TickOf SegEnd EndAtW BodyKeep CallerPrivate
  FreshKeepW finishAtW toEntry openChannelsAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles (AllowedEntry ResolveInputs Scratch
  resolveInputs resolveSegEnd)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath (FilterBytes)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c h : PlatformState} {j n k l t : Nat} {i : Fin 16} {ip : Addr} {x y : View}

theorem OpenCall.resolveU (handler : KernelHandler w e sig)
    (entry : AllowedEntry i (view h)) (out : OpenCall (view h).regs (view h).ram (view c))
    (inputs : ResolveInputs w e i c) (kc : KernelState c) (hm : restricted w c.cpu.external) :
    ∃ cost, 0 < cost ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (Resolve.CallTickS w e sig) cost t c
      (Resolve.CallResult w e sig t c 0x123fe10 0x203caf) := by
  refine Resolve.resolvePlanU handler inputs.ready kc hm out.pc out.sp ⟨by decide,by decide⟩
    out.fetch (out.proc.trans entry.proc) ?_ inputs.layout inputs.tree inputs.back inputs.slot ?_
    ?_ out.outputs (by decide) inputs.cwd inputs.parents (by rw [out.buf]; decide)
  · rw [out.buf]
    exact ⟨by decide,by decide⟩
  · rw [out.name]
    exact ⟨by decide,by decide⟩
  · rw [out.name,out.buf]
    decide

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept TickOf SegEnd EndAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep WithRx PhysKeep)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {B : Check} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {base b a h c : PlatformState} {j k l t n nr : Nat} {i : Fin 16} {ip : Addr}
    {x y : View} {Q : View → Prop} {R : Resume.Post} {o : StepObs}

theorem statResolveU (handler : KernelHandler w e sig)
    (entry : AllowedEntry i (view h)) (out : StatCall (view h).regs (view h).ram (view c))
    (inputs : ResolveInputs w e i c) (kc : KernelState c) (hm : restricted w c.cpu.external) :
    ∃ cost, 0 < cost ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (Resolve.CallTickS w e sig) cost t c
      (Resolve.CallResult w e sig t c 0x123fe10 0x204282) := by
  refine Resolve.resolvePlanU handler inputs.ready kc hm out.pc out.sp ⟨by decide,by decide⟩
    out.fetch (out.proc.trans entry.proc) ?_ inputs.layout inputs.tree inputs.back inputs.slot ?_
    ?_ out.outputs (by decide) inputs.cwd inputs.parents (by rw [out.buf]; decide)
  · rw [out.buf]
    exact ⟨by decide,by decide⟩
  · rw [out.name]
    exact ⟨by decide,by decide⟩
  · rw [out.name,out.buf]
    decide

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath

namespace Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveEffects VisitInvariant)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept EndAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles (AllowedEntry ChmodCall ResolveInputs)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h c : PlatformState} {j k l t n : Nat} {i : Fin 16} {ip : Addr} {x y : View}
    {o : StepObs}

theorem ChmodCall.resolveU (handler : KernelHandler w e sig)
    (entry : AllowedEntry i (view h)) (out : ChmodCall (view h).regs (view h).ram (view c))
    (inputs : ResolveInputs w e i c) (kc : SlotModel.KernelState c)
    (hm : restricted w c.cpu.external) :
    ∃ cost, 0 < cost ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (Resolve.CallTickS w e sig) cost t c
      (Resolve.CallResult w e sig t c 0x123fe30 0x204342) := by
  refine Resolve.resolvePlanU handler inputs.ready kc hm out.pc out.sp ⟨by decide,by decide⟩
    out.fetch (out.proc.trans entry.proc) ?_ inputs.layout inputs.tree inputs.back inputs.slot ?_
    ?_ out.outputs (by decide) inputs.cwd inputs.parents (by rw [out.buf]; decide)
  · rw [out.buf]
    exact ⟨by decide,by decide⟩
  · rw [out.name]
    exact ⟨by decide,by decide⟩
  · rw [out.name,out.buf]
    decide

end Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitChdir
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr fieldAddr)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept SegEnd EndAt EndAtCwd)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (ChdirCall ChdirBack ChdirReturned chdirStoreRam)
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds inoId inoRefs inoNlink)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath (FilterBytes)
open Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod (RowStep followLeafV)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h c : PlatformState} {j k l l1 l2 n : Nat} {i : Fin 16} {ip : Addr} {x y : View}

theorem chdirResolveU {rs : Regs} {m : Ram} {y1 : View} {a1 : PlatformState}
    (cl : ChdirCall rs m y1) (mt : Matches y1 (view a1)) (proc : rs[7] = entryAddr i)
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a1)
    (ks : KernelState a1) (hm : restricted w a1.cpu.external) :
    ∃ cost, 0 < cost ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (Resolve.CallTickS w e sig) cost k a1
      (Resolve.CallResult w e sig k a1 0x123fe40 0x204d4a) := by
  have target : memLoad (view a1).ram 0x123fef8 64 = 0x204d4a := by
    have e1 : memLoad (view a1).ram 0x123fef8 64 = memLoad y1.ram 0x123fef8 64 :=
      mt.mem.load (by direct_bounds)
    rw [e1,cl.mem]
    exact chdirCallRam_call rs m
  refine Resolve.resolvePlanU handler inputs.ready ks hm (mt.pc.trans cl.pc)
    (by rw [mt.regs]; exact cl.sp) ⟨by decide,by decide⟩ target
    (by rw [mt.regs]; exact cl.proc.trans proc) ?_ inputs.layout inputs.tree inputs.back
    inputs.slot ?_ ?_ ?_ (by decide) inputs.cwd inputs.parents (by rw [mt.regs,cl.path]; decide)
  · rw [mt.regs,cl.path]
    exact ⟨by decide,by decide⟩
  · rw [mt.regs,cl.name]
    exact ⟨by decide,by decide⟩
  · rw [mt.regs,cl.name,cl.path]
    decide
  · constructor <;> simp only [mt.regs,cl.dir,cl.ino] <;> decide

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitChdir
