import Kernel.Proofs.ProcessFilePoolOpenHead
import Kernel.Proofs.ProcessOutOpenFront

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

copy_replay Kernel.Proofs.FilePoolOpen [
  Kernel.Proofs.Direct.Resume.PlanCost =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.Tracked,
  Kernel.Proofs.Direct.Resume.PlanCost.here =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.Tracked.here,
  Kernel.Proofs.Direct.Resume.PlanCost.weaken =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.Tracked.weaken,
  Kernel.Proofs.Direct.RunGuardCold.Cost.bindVariable =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.Tracked.bindVariable,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Release =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Journal,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.area =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.area,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.widen =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.widen,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Step =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.Step,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.relStepP =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.Replay.relStepP,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.relStepRP =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.Replay.relStepRP
] in
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.callGuard

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees.Definitions
open SlotModel SlotModel.FsRun SlotModel.FsRun.SysOpen
open Direct.ProcessRun
open SlotModel.FsRun.FamilyFiles (AllowedEntry ResolveInputs resolveInputs stack_ws resolveSegEnd)
open SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open SlotModel.SysTransition.History (sameMx)
open Registry.PC.Avoid (markOther)
open Direct.LoaderBoundary (AvoidCert)
open NetRun.DenialVisit (LeafCert)
open RunGuardCold.Fresh (SegEnd HistKept)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c h : PlatformState} {j n k l t : Nat} {i : Fin 16} {ip : Addr} {x y : View}

theorem resolveOpen (resolve : ResolvePrefix) (handler : KernelHandler w e sig)
    (entry : AllowedEntry i (view h)) (out : OpenCall (view h).regs (view h).ram (view c))
    (inputs : ResolveInputs w e i c) (kc : KernelState c) (hm : restricted w c.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig Step cost t c
      (fun l d => Resolve.CallResult w e sig t c 0x123fe10 0x203caf l d ∧ Prior e sig t c l d) := by
  obtain ⟨cost,pos,walk⟩ := resolve (k := t) (s := 0x123fe10) (ret := 0x203caf)
    handler inputs.ready kc hm out.pc out.sp ⟨by decide,by decide⟩ out.fetch
    (out.proc.trans entry.proc) (by rw [out.buf]; exact ⟨by decide,by decide⟩)
    inputs.layout inputs.tree inputs.back inputs.slot (by rw [out.name]; exact ⟨by decide,by decide⟩)
    (by rw [out.name,out.buf]; decide) out.outputs (by decide) inputs.cwd inputs.parents
  refine ⟨cost,pos,(walk.history.map (Q := Step)
    (fun _ _ _ _ _ hit => (ProcessFilePool.walkFiles inputs.ready.world hit.1).1)).weaken ?_⟩
  rintro l d ⟨route,_,result⟩
  refine ⟨result.original,Held.headers route ?_,?_⟩
  · intro _ _ _ _ hit
    exact (ProcessFilePool.walkFiles inputs.ready.world hit.1).2.mono fun _ h => h.files
  intro u _
  refine route.map ?_
  intro _ _ _ _ _ hit
  refine sameField (hit.2.mono ?_)
  intro q hq
  have := KernelObjects.Ramfs.inodeAddr_bounds u.isLt
  unfold Field Window at hq
  exact .inr ⟨by omega,by omega⟩

theorem frontPlan (resolve : ResolvePrefix)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 4 0x200cae x)
    (mt : Matches x (view h)) (entry : AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Tracked e sig Step cost l h (fun t c =>
      SegEnd w e sig b l h t c ∧ restricted w c.cpu.external ∧ SlotModel.HighCert.Ready w e c ∧
      KernelState c ∧ OpenResolved (view h).regs (view h).ram (view c)) := by
  have pc : (view h).pc = 0x203c70 := mt.pc.trans hd.pc
  have handler : KernelHandler w e sig := kernelHandler call.env
  have cert := AvoidCert.atPc pc
    (Kernel.Proofs.FilePoolOpen.Kernel.Proofs.Direct.ProcessOutside.OpenVisit.callGuard (view h).regs (view h).flags (view h).ram i entry.proc entry.sp entry.cap)
  have path := Registry.PC.Avoid.followOther (i := l) input handler rd kc cert (.refl _)
  have front := path.history.map (Q := Step) (fun _ _ _ _ _ hit =>
    hit.1.1.kernel.priv.1)
  obtain ⟨m,full⟩ := RunGuardCold.Cost.bindVariable front
    (S := fun t c => (SegEnd w e sig b l h t c ∧ restricted w c.cpu.external ∧
      SlotModel.HighCert.Ready w e c ∧ KernelState c ∧ OpenResolved (view h).regs (view h).ram (view c)) ∧ Prior e sig l h t c) (by
    rintro t c ⟨route,_,post,seg,keep,data,_,z,inv,rel⟩
    have steps := route.map (Q := KernelChecked w e sig) fun _ _ _ _ _ hit => hit.1.1.kernel
    have leaves := route.map (Q := NetRun.DenialVisit.Leaf SlotModel.FsRecovery.Close.ReleaseAll w e sig) (by
      rintro _ _ _ _ _ ⟨⟨log,skip⟩,other⟩
      exact ⟨⟨log.mono subset,skip⟩,other⟩)
    have first := segOfLeaves (b := b) rd.world leaves rd post seg keep data
    have out := inv.transfer rel
    have inputs := resolveInputs src call pre ent hist fresh hd mt entry steps out.frame first.ready
    have hc := steps.fold (fun _ d => restricted w d.cpu.external) hm
      fun _ _ _ _ old _ hit => old.frame (hit.run.frame.mono fun _ hp => .inr (.inr hp))
    obtain ⟨p,_,walk⟩ := Pool.resolveOpen (t := t) resolve handler entry out inputs first.kernel hc
    refine ⟨p,walk.weaken ?_⟩
    rintro u d ⟨result,after⟩
    have before : Prior e sig l h t c := by
      refine ⟨Held.used route fun hit => hit.1.1.frame.mono Pool.used,?_⟩
      intro inode _
      exact route.map fun _ _ _ _ _ hit => sameField (hit.1.1.frame.mono Pool.field)
    have second := resolveSegEnd b rd.world hc result
    obtain ⟨v,done,matchR⟩ := result.result
    exact ⟨⟨first.trans second,result.memory,Paths.pathHighReady inputs.ready second,
      result.kernel,out.resolved entry.ret done matchR⟩,Prior.trans before after⟩)
  exact ⟨18+m,by omega,full⟩

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
