import Kernel.Proofs.HighCopyIngressNetRxSeed
import Kernel.Proofs.HighCopyIngressNetRxOutcome

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition
open Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Direct.NetRun.DenialVisit (PhysicalEntry VisitInvariant)
open Direct.NetRun.DeferredTx (Retained)
open Direct.RunGuardCold.Cost (bindVariable)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k n : Nat} {ip : Addr} {x : View}

def RxDispatchTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check :=
  fun k u v o => Prefix w e sig k u v o ∧ SentAt w e sig b k ∧
    RunIngress.ServiceAt e (steppedWith e sig b k)

structure RxDispatch (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (ip : Addr) (i : Nat) (a : PlatformState) : Prop where
  actual : traceWith e sig b i = a
  covered : CoveredPrefix e sig b i
  request : Transport.request FsRun.lm pin (traceWith e sig b) j i 35
  prefixPath : Span e sig (Prefix w e sig) (j+1) (traceWith e sig b (j+1)) i a
  device : Assembly.Device w e sig b i a
  registration : RunService.Registration e sig b i a
  held : Retained w (traceWith e sig b) (obsWith e sig b) i
  selected : SlotModel.Selected w e 0 a
  dma : FlowCert.DmaBacked a.cpu.external
  entry : ∃ k c y x, AtDispatchEntry w e sig b j 0 ip k c ∧ k+195 ≤ i ∧
    Kept c a ∧ DataKept c a ∧ Fresh 0 (view c) y ∧ SysTransition.Handler y 35 0x200cae x ∧
    Permitted 0 y ∧ Matches x (view a) ∧ x.regs[7] = 0x20d210 ∧
    x.regs[6] = regRdi (traceWith e sig b j).cpu ∧ x.regs[2] = regRsi (traceWith e sig b j).cpu

theorem rxDispatchPlan (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 35) :
    ∃ cost, (cost = 195 ∨ cost = 208) ∧
      Resume.PlanCost e sig (RxDispatchTick w e sig b) cost (j+1) (traceWith e sig b (j+1))
        (RxDispatch w e sig b j ip) := by
  have hb := ent.here.boot
  obtain ⟨dev,reg⟩ := ent.src.user.system.device.transition hb ent.tr ent.src.registered
  obtain ⟨cost,len,first⟩ := Driver.Framed.networkPlan call svc (.inr nr)
  have sent := ent.current.1.plan hb rfl call.covered dev reg first
    (fun _ step => (Prefix.passive (b := b) hb.1 step).1)
  refine ⟨cost,len,sent.weaken ?_⟩
  rintro i a ⟨⟨frame,path,k,c,atD,lo,sel,kp,dk,x,⟨y,fresh,hd,proc,dest,size⟩,mt⟩,
    actual,cov,safe,held⟩
  have origin := atD.origin
  have perm : Permitted 0 y :=
    (permitted_iff origin.roles origin.entered origin.runnable origin.current
      (origin.guards.trans fresh.guards)).mpr svc
  have eq : (regRax (traceWith e sig b j).cpu).toNat = 35 := by rw [nr]; rfl
  rw [eq] at hd
  have state := dev.guardedInterval hb call.covered safe reg
  refine ⟨actual,cov,?_,path,state.finish frame,state.registration,held,sel,
    rxPrefixDma ent call path,k,c,y,x,atD,lo,kp,dk,fresh,hd,perm,mt,proc,dest,size⟩
  subst a
  have req := call.start.request svc
  rw [eq] at req
  exact Prefix.requestSpan hb.1 call.covered req path

def RxOnlineTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (x : View) : Check :=
  fun k u v o => (RxProbeTick w e sig b k u v o ∧ SentAt w e sig b k) ∨
    ∃ h, RxAfterTick w e sig b j h x k u v o

def RxOnlineExit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (x : View) (i : Nat) (a : PlatformState) : Resume.Post :=
  fun s f => ∃ h l d, Span e sig (RxProbeTick w e sig b) i a l d ∧ i+19 ≤ l ∧
    RunService.Counters x.ram h ∧ RxProbe w e sig b h x i a l d ∧
    RxRouteState e sig b j l d ∧ Retained w (traceWith e sig b) (obsWith e sig b) l ∧
    RxAfter w e sig b j h x l d s f

theorem rxOnlinePlan {y : View} (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 35)
    (cut : RxCallCut e sig b (j+1) (traceWith e sig b (j+1)))
    (dispatch : RxDispatch w e sig b j ip i a)
    (atD : AtDispatchEntry w e sig b j 0 ip k c)
    (fresh : Fresh 0 (view c) y) (hd : SysTransition.Handler y 35 0x200cae x)
    (perm : Permitted 0 y) (mt : Matches x (view a)) (data : DataKept c a)
    (dest : x.regs[6] = regRdi (traceWith e sig b j).cpu)
    (size : x.regs[2] = regRsi (traceWith e sig b j).cpu)
    (on : ¬ StackOnly.HighCert.offline x) :
    ∃ m, Resume.PlanCost e sig (RxOnlineTick w e sig b j x) (19+m) i a
      (RxOnlineExit w e sig b j x i a) := by
  have hb := ent.here.boot
  have handler : KernelHandler w e sig := kernelHandler call.env
  obtain ⟨up,live,route⟩ :=
    rxPrefixRoute ent call svc nr cut dispatch.prefixPath dispatch.selected mt on
  have saved : SysTransition.number x = 35 :=
    (hd.saved_number fresh.toCaller).trans ((fresh.user _ atD.origin.regs).1.trans nr)
  obtain ⟨h,probe⟩ := rxProbeTyped handler dispatch.selected dispatch.dma mt ⟨hd.pc,saved⟩
    (rxEntrySaved fresh hd perm).1 on live
  have pre := dispatch.held.plan hb dispatch.actual dispatch.covered dispatch.device
    dispatch.registration probe.history (fun _ s => (RxProbeTick.progress s hb.1).guarded)
  let T := RxOnlineTick w e sig b j x
  refine bindVariable (pre.map (Q := T) fun _ _ _ _ _ tick => .inl ⟨tick.1,tick.2.1⟩) ?_
  rintro l d ⟨⟨path,lo,counts,observed⟩,_,_,_,held⟩
  have now := route.through hb.1 path (fun _ _ _ _ s => RxProbeTick.progress s hb.1)
  obtain ⟨m,tail⟩ := rxAfterPlan handler ent up atD fresh hd perm mt data dest size observed counts now
  exact ⟨m+22,(tail.map (Q := T) fun _ _ _ _ _ step => .inr ⟨h,step⟩).weaken
    fun post => ⟨h,l,d,path,lo,counts,observed,now,held,post⟩⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
