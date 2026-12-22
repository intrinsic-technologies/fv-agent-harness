import Kernel.Proofs.HighCopyIngressNetRxFrames
import Kernel.Proofs.RunGuardCost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.DwordCompare (NetCall rxStack)
open Direct.SlotModel.SysTransition (AtDispatchEntry Fresh)
open Direct.RunService (phaseHit Counters Resident Payload)
open Direct.RunGuardCold.Cost (bindVariable)
open Direct.NetRun.DenialVisit (PhysicalEntry VisitInvariant)
open Direct.IngressFilter (callCost ScheduledExit)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k l h : Nat} {x y : View} {ip : Addr}

def RxHitTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (x : View) : Check :=
  fun t u v o => RxProbeTick w e sig b t u v o ∨
    (∃ r g f, RxDecisionTick w e sig b r g h pkt live f t u v o) ∨
    ∃ m, RxFinishTick w e sig b j h pkt live x.regs[6] x.regs[2] m t u v o

structure RxHitResult (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (x : View) (l : Nat) (d : PlatformState) (s : Nat) (u : PlatformState) : Prop where
  ready : HighCert.Ready w e u
  kernel : KernelState u
  kept : Kept d u
  data : DataKept d u
  resident : Resident e sig b (h+1) s u
  counts : Counters u.cpu.external (h+1)
  frame : Frame RxBodyBytes (rxStack x 0x123fed0) u.cpu.external
  pc : u.cpu.RIP = 0x20988f
  sp : (view u).regs[4] = 0x123fed0
  nonblock : (view u).regs[0] ≠ KernelObjects.Dispatch.kBlock
  stages : ∃ r g f t v q z,
    Span e sig (RxProbeTick w e sig b) l d r g ∧ l+38 ≤ r ∧
    RxAtFilter w e sig b h pkt live x d r g ∧
    Payload g.cpu.external pkt.id pkt.metadata.offset.toNat f ∧ f.size = pkt.len ∧
    Span e sig (RxDecisionTick w e sig b r g h pkt live f) r g t v ∧
    r+(callCost f.size+3) ≤ t ∧ RxAtMask w e sig b h pkt live x d g f t v ∧
    ScheduledExit (effectiveCfg pin w.deviceMac) f w e g q ∧ NetRun.Rx.Masked (view q) z ∧
    Matches z (view v) ∧
    Span e sig (RxFinishTick w e sig b j h pkt live x.regs[6] x.regs[2] v.cpu.external) t v s u ∧
    t+20 ≤ s ∧ RxFinished w e sig b j h pkt live x.regs[6] x.regs[2] (view q) t v s u

theorem rxHitPlan (handler : KernelHandler w e sig)
    (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (up : ¬ Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b j))
    (atD : AtDispatchEntry w e sig b j 0 ip k c)
    (fresh : Fresh 0 (view c) y) (hd : SysTransition.Handler y 35 0x200cae x)
    (mt : Matches x (view a)) (net : NetCall x)
    (dest : x.regs[6] = regRdi (traceWith e sig b j).cpu)
    (size : x.regs[2] = regRsi (traceWith e sig b j).cpu)
    (probe : RxProbe w e sig b h x i a l d) (counts : Counters x.ram h)
    (route : RxRouteState e sig b j l d)
    (hit : phaseHit h ((view d).regs[1].setWidth 32)) :
    ∃ pkt live n, Resume.PlanCost e sig (RxHitTick w e sig b j h pkt live x) (38+n) l d
      (RxHitResult w e sig b j h pkt live x l d) := by
  obtain ⟨pkt,live,first⟩ := probe.reachFilter handler net counts hit
  let T := RxHitTick w e sig b j h pkt live x
  let R := RxHitResult w e sig b j h pkt live x l d
  have hw := probe.selected.ready.world
  refine ⟨pkt,live,bindVariable (S := R) (first.history.map (Q := T)
    fun _ _ _ _ _ s => .inl s) ?_⟩
  rintro r g ⟨prefixSpan,lo,atF⟩
  have before := route.through hw prefixSpan (fun _ _ _ _ s => RxProbeTick.progress s hw)
  have config := atF.installed ent up atD fresh hd mt
  obtain ⟨f,len,payload,_⟩ := (Direct.HighCopy.packet_at atF.reading).data
  have middle := atF.decidePlan handler config before.ring before.covered payload len
  suffices ∃ n, Resume.PlanCost e sig T ((callCost f.size+3)+n) r g R by
    obtain ⟨n,path⟩ := this
    exact ⟨_,path⟩
  refine bindVariable (middle.history.map (Q := T)
    fun _ _ _ _ _ s => .inr (.inl ⟨r,g,f,s⟩)) ?_
  rintro t v ⟨filterSpan,elapsed,atM⟩
  have after := before.through hw filterSpan (fun _ _ _ _ s => RxDecisionTick.progress s hw)
  obtain ⟨q,z,ret,test,mz,n,last⟩ :=
    atM.finish handler probe after counts (rxEntryLayout ent atD fresh hd) dest size
  refine ⟨n+20,(last.history.map (Q := T)
    fun _ _ _ _ _ s => .inr (.inr ⟨v.cpu.external,s⟩)).weaken ?_⟩
  rintro s u ⟨finishSpan,bound,done⟩
  exact ⟨done.ready,done.kernel,atM.kept.trans done.kept,atM.data.trans done.data,
    done.resident,done.counts,(atM.frame.mono fun _ => rxCallBody).trans done.frame,
    done.pc,done.sp,done.nonblock,r,g,f,t,v,q,z,prefixSpan,lo,atF,payload,len,filterSpan,
    elapsed,atM,ret,test,mz,finishSpan,by omega,done⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
