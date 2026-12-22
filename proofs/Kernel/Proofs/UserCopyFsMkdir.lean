import Kernel.Proofs.UserCopyFsPaths
import Kernel.Proofs.VisitMkdirFilter

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

copy_other_replay Kernel.Proofs.CopyTrack [] in
  Kernel.Proofs.PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirEnter
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.routeF
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.clearedSuccessF

fs_handler [] in
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.resolvedFollowF

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.KernelObjects.Ramfs (inoId inoNlink inodeAddr_bounds)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd HistKept EndAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath (FilterBytes)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b h : PlatformState} {j k l n : Nat} {ip : Addr} {x y : View}
  {m r t : Ram} {rs : Regs}

variable [Kernel.Proofs.NetworkConfig]

theorem callPlanU {i : Fin 16} (hc : MkdirCall i rs m x) (mt : Matches x (view a))
    (word : memLoad m 0x123ff18 64 = 0x200cae) (base : PlatformState)
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (ks : KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (Resolve.CallTickS w e sig) cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c)) := by
  obtain ⟨n,_,pre⟩ : ∃ cost, 0 < cost ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (Resolve.CallTickS w e sig) cost k a
      (Resolve.CallResult w e sig k a 0x123fe00 0x204628) := by
    refine Resolve.resolvePlanU handler inputs.ready ks hm (mt.pc.trans hc.pc)
      (by rw [mt.regs]; exact hc.sp) ⟨by decide,by decide⟩ (hc.fetch mt)
      (by rw [mt.regs]; exact hc.proc) ?_ inputs.layout inputs.tree inputs.back inputs.slot ?_
      ?_ (hc.outputs mt) (by decide) inputs.cwd inputs.parents (by rw [mt.regs,hc.path]; decide)
    · rw [mt.regs,hc.path]
      exact ⟨by decide,by decide⟩
    · rw [mt.regs,hc.name]
      exact ⟨by decide,by decide⟩
    · rw [mt.regs,hc.name,hc.path]
      decide
  suffices ∃ r, CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (Resolve.CallTickS w e sig) (n+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n+r,plan⟩
  apply CopyGuard.Caller.bindVariable pre
  intro j b res
  have seg := FamilyFiles.resolveSegEnd base inputs.ready.world hm res
  obtain ⟨y,post,same⟩ := res.result
  have resolved := hc.resolved mt word post
  obtain ⟨r,tail⟩ := Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.resolvedFollowF (k := j) resolved base handler (pathHighReady inputs.ready seg)
    res.kernel res.memory same
  exact ⟨r,Resume.PlanCost.weaken tail fun out => ⟨seg.trans out.1,out.2⟩⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir

fs_handler [
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.callPlanF => Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.callPlanU
] in
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.mkdirBodyF
