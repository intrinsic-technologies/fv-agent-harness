import Kernel.Proofs.FileExecLookup
import Kernel.Proofs.FileExecDenied

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.Ramfs (inoMode inoParent)
open Direct.ProcessRun (execStack)
open SlotModel.ProcessRun (ExecRoute)
open SlotModel.ProcessRun.ExecPre (PreCheckS PreKept InodeSource AtResolveUser CallMem
  routeCaller lookupInputs handlerTables ResolveStart)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
open SlotModel.SysTransition.Driver
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Assembly.Slice (ExecClosed)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 750000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d x : PlatformState} {i : Fin 16} {j n k t l : Nat} {ip : Addr} {u z : View} {claim : Prop}

def Decided (claim : Prop) (w : InitialWorld) (e : PlatformEnv) (i : Fin 16)
    (x : PlatformState) (u : View) (c : PlatformState) : Prop :=
  Refused claim w e i u c ∨
  (SlotModel.Selected w e i c ∧ SlotModel.ProcessRun.ExecPre.Ready i u.regs (view c).ram (view c) ∧
    (∃ num, InodeSource c.cpu.external num ∧ num ≠ 2) ∧
    Frame PreKept (execStack u.regs u.ram) c.cpu.external ∧
    (claim → ProcessPath.Links x.cpu.external → Authorized x i))

theorem decidePlan (resolve : Resolver claim) (validate : Validate)
    (he : EnvValid c6iMetalLayout e) (handler : SlotModel.KernelHandler w e sig)
    (route : ExecRoute i (view a) u) (tabs : FsRun.RuntimeTables w u.ram)
    (sel : SlotModel.Selected w e i c) (dma : FlowCert.DmaBacked c.cpu.external)
    (hm : restricted w c.cpu.external) (pool : Direct.HighCopy.PoolBacked c.cpu.external)
    (h : AtResolveUser u.regs u.ram z) (mt : Matches z (view c)) (src : Source x c i)
    (cm : CallMem i (view c).ram) (slot : i ≠ 0)
    (cwd : (SlotModel.FsRun.Resolve.cwd (view c).ram i).toNat < 256)
    (parents : ∀ p, p < 256 → (inoParent (view c).ram p).toNat < 256)
    (key : inoMode u.ram 2 = 0x8100) :
    ∃ cost, Resume.PlanCost e sig (CheckFor claim (PreCheckS i w e sig)) cost k c
      (fun _ d => Frame c6iMetalLayout.ramfsPool.contains c.cpu.external d.cpu.external ∧
        Decided claim w e i x u d) := by
  have hw := sel.ready.world
  obtain ⟨caller,ret⟩ := routeCaller route
  obtain ⟨p,lookup⟩ := lookupPlan (k := k) resolve he handler sel dma hm h mt src caller cm
    ⟨.ofImage sel.ready sel.image dma,cm.layout,cm.tree,cm.backed,slot,cwd,parents⟩ key ret
  suffices ∃ q, Resume.PlanCost e sig (CheckFor claim (PreCheckS i w e sig)) (p+q) k c
      (fun _ d => Frame c6iMetalLayout.ramfsPool.contains c.cpu.external d.cpu.external ∧
        Decided claim w e i x u d) by
    obtain ⟨q,result⟩ := this
    exact ⟨_,result⟩
  apply RunGuardCold.Cost.bindVariable (lookup.history.map (Q := CheckFor claim (PreCheckS i w e sig))
    (fun _ _ _ _ _ hit => hit.1))
  rintro t d ⟨path,_,found⟩
  have kept : Frame c6iMetalLayout.ramfsPool.contains c.cpu.external d.cpu.external :=
    path.fold (fun _ y => Frame c6iMetalLayout.ramfsPool.contains c.cpu.external y.cpu.external)
      (.refl _) fun _ _ _ _ old _ hit => old.trans hit.2
  rcases found with refused | ⟨args,auth⟩
  · exact ⟨0,.here ⟨kept,.inl refused⟩⟩
  have mem := path.fold (fun _ y => restricted w y.cpu.external) hm
    (fun _ _ _ _ old edge hit => PreCheckS.restrictedStep c hw old edge hit.1.1)
  have backed : Direct.HighCopy.PoolBacked d.cpu.external := by
    intro p hp
    change (peek d.cpu.external p).isSome = true
    rw [kept p hp]
    exact pool p hp
  obtain ⟨q,run⟩ := validate (k := t) hw he handler slot route tabs mem backed args
  refine ⟨q,(Resume.PlanCost.map run (Q := CheckFor claim (PreCheckS i w e sig))
    (fun _ _ _ _ _ hit => ⟨hit.1.1,fun _ => hit.2,fun _ => hit.1.2⟩)).weaken ?_⟩
  rintro _ _ ⟨⟨next,dma',bad|ok⟩,rest⟩
  · obtain ⟨y,v,same,fail,nb,neg,fr⟩ := bad
    exact ⟨kept.trans rest,.inl ⟨next,dma',y,v,same,fail,nb,fun _ => neg,fr⟩⟩
  exact ⟨kept.trans rest,.inr ⟨next,ok.1,ok.2.1,ok.2.2,auth⟩⟩

def CheckedDecision (claim : Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun l d =>
  ∃ k a u, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
    AtDispatchEntry w e sig b j i ip k a ∧ j+1+1 ≤ l ∧
    Span e sig (PreCheckS i w e sig) k a l d ∧ ExecRoute i (view a) u ∧ i ≠ 0 ∧
    Frame c6iMetalLayout.ramfsPool.contains (traceWith e sig b j).cpu.external d.cpu.external ∧
    Decided claim w e i (traceWith e sig b j) u d

def Body (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16) : Check :=
  fun k a c o => Framed.Prefix w e sig k a c o ∨ PreCheckS i w e sig k a c o

theorem checkedPlan (resolve : Resolver claim) (validate : Validate)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i) (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 23) (cap : ¬ ExecClosed i (traceWith e sig b) j) :
    Resume.PrefixPlan e sig (CheckFor claim (Body w e sig i)) (j+1) (traceWith e sig b (j+1))
      (CheckedDecision claim w e sig b j i ip) := by
  apply ((lookup ent call nr cap).map (Q := CheckFor claim (Body w e sig i))
    (fun _ _ _ _ _ hit => ⟨.inl hit.1.1,fun _ => hit.2.2,fun _ => hit.1.2.1⟩)).bind
  intro t c reached
  have hw := ent.here.boot.1
  have hist := frontSpan reached
  have res := BootLayout.resourceIssued ent.src.resources.io ent.src.resources.dma call
  have carried := BootLayout.resourcePidSpan hw res.1 res.2 hist
  have first : Frame c6iMetalLayout.ramfsPool.contains (traceWith e sig b j).cpu.external
      c.cpu.external :=
    (ent.log.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp)))).trans (poolSpan hw hist)
  have hm := hist.fold (fun _ y => restricted w y.cpu.external) ent.here.restricted
    (fun _ _ _ _ old _ hit => old.frame
      (((show RunGuardCold.Fresh.Tick w e sig b _ _ _ _ from .inl hit).park hw).1.1.step.frame.mono
        fun _ hp => .inr (.inr hp)))
  obtain ⟨k,a,pre,dispatch,lo,len,body,sel,_,_,z,⟨u,route,start⟩,mt⟩ := reached
  have src := source ent call pre dispatch body route start mt
  have tabs := handlerTables ent.src dispatch route start mt sel
  obtain ⟨cm,slot,cwd,parents,key⟩ := lookupInputs ent.src dispatch cap route start mt sel
  obtain ⟨cost,path⟩ := decidePlan (k := t) resolve validate call.env (SlotModel.kernelHandler call.env)
    route tabs sel carried.2 hm carried.1.pool start mt src cm slot cwd parents key
  apply (path.history.toPrefix.map (Q := CheckFor claim (Body w e sig i))
    (fun _ _ _ _ _ hit => ⟨.inr hit.1,hit.2⟩)).weaken
  rintro l d ⟨steps,long,kept,out⟩
  have init := body.map (Q := PreCheckS i w e sig) fun _ _ _ _ _ hit => .inl (.inl hit)
  exact ⟨k,a,u,pre.map (fun _ _ _ _ _ hit => .inl hit),dispatch,by omega,
    init.trans (steps.map fun _ _ _ _ _ hit => hit.1),route,slot,first.trans kept,out⟩

end Kernel.Proofs.Direct.ProcessFiles.Exec
