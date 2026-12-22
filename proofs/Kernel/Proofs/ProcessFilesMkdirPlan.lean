import Kernel.Proofs.ProcessFilesMkdirFollow
import Kernel.Proofs.ProcessFilesResolvePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.Signed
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

def Outcome (i : Fin 16) (rs : Regs) (m : Ram) (u : View) : Prop :=
  ∃ x y z, MkdirCall i rs m x ∧ Matches x y ∧ Resolve.Signed.Post y 0x123fe00 0x204628 z ∧
    MkdirResolved i rs m z ∧ Returned i rs m z u

theorem callPlan {i : Fin 16} (hc : MkdirCall i rs m x) (mt : Matches x (view a))
    (word : memLoad m 0x123ff18 64 = 0x200cae) (base : PlatformState)
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (ks : KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ Outcome i rs m (view c)) := by
  obtain ⟨n,_,pre⟩ : ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost k a
      (Resolve.Signed.CallResult w e sig k a 0x123fe00 0x204628) := by
    refine Resolve.Signed.resolvePlanS handler inputs.ready ks hm (mt.pc.trans hc.pc)
      (by rw [mt.regs]; exact hc.sp) ⟨by decide,by decide⟩ (hc.fetch mt)
      (by rw [mt.regs]; exact hc.proc) ?_ inputs.layout inputs.tree inputs.back inputs.slot ?_
      ?_ (hc.outputs mt) (by decide) inputs.cwd inputs.parents
    · rw [mt.regs,hc.path]
      exact ⟨by decide,by decide⟩
    · rw [mt.regs,hc.name]
      exact ⟨by decide,by decide⟩
    · rw [mt.regs,hc.name,hc.path]
      decide
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (n+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ Outcome i rs m (view c)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n+r,plan⟩
  apply RunGuardCold.Cost.bindVariable pre
  intro j b res
  have seg := FamilyFiles.resolveSegEnd base inputs.ready.world hm res.original
  obtain ⟨y,post,same⟩ := res.result
  have resolved := hc.resolved mt word post.original
  obtain ⟨r,tail⟩ := follow (k := j) resolved post.bad post.noExists base handler (pathHighReady inputs.ready seg)
    res.kernel res.memory same
  exact ⟨r,tail.weaken fun out => ⟨seg.trans out.1,out.2.1,x,view a,y,hc,mt,post,resolved,out.2.2⟩⟩

theorem body {i : Fin 16} {n : Nat}
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 12 0x200cae x)
    (mt : Matches x (view h)) (entry : FamilyFiles.AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (BodyTick w e sig b) cost l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        Frame FilterBytes h.cpu.external c.cpu.external ∧
        Outcome i (view h).regs (view h).ram (view c)) := by
  have pc : (view h).pc = 0x2045f0 := mt.pc.trans hd.pc
  have handler : KernelHandler w e sig := kernelHandler call.env
  have first := pathWalkS (k := l) b handler rd kc hm (.refl _) (AvoidCert.atPc pc
    (PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirEnter (view h).regs (view h).flags
      (view h).ram i entry.proc entry.sp entry.cap))
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (17+r) l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        Frame FilterBytes h.cpu.external c.cpu.external ∧
        Outcome i (view h).regs (view h).ram (view c)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨17+r,by omega,pathTypedS b rd.world hm plan⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t c ⟨steps,front,mem,z,out,rel⟩
  have inputs := FamilyFiles.resolveInputs src call pre ent hist fresh hd mt entry steps
    (out.scratch rel) front.ready
  obtain ⟨r,tail⟩ := callPlan (k := t) out rel entry.ret b handler inputs front.kernel mem
  refine ⟨r,tail.weaken ?_⟩
  rintro u d ⟨rest,result,outcome⟩
  exact ⟨result.result.endAt (front.trans rest),result.result.value,result.filter,outcome⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.Signed
