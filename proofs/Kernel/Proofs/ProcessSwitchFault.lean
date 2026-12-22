import Kernel.Proofs.ProcessSwitchPeer
import Kernel.Proofs.RunGuardPhysicalFaultQueue
import Kernel.Proofs.AssemblyQueueTails

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord)
open Assembly.Slice (PeerFrame UserResources ExecFreshReady)
open NetRun.DenialVisit (PhysicalEntry ServiceVisits LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 630000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k l : Nat} {i v : Fin 16} {P : PlatformState → Prop}

def Approach (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) : Prop :=
  ∃ u ret, ParkFacts w e sig b u ret false k x ∧
    (ScanPlan w e sig b u ret k x ∨
      ∃ v, stateWord x.cpu.external v = 1 ∧ ParkChoice v ret (view x))

theorem approachAnswer {r : Addr} (p : AnswerReady w e sig b (UserResources w) v r k x) :
    Approach w e sig b k x := by
  have facts := p.waitingScan.parkFacts (by
    intro v eq
    obtain rfl := Option.some.inj eq
    exact p.reply)
  exact ⟨_,_,facts,.inl (scanStart facts p.atSchedule)⟩

theorem approachParked (p : ParkedCaller w e sig b v k x) : Approach w e sig b k x := by
  have facts := p.scan.parkFacts (by
    intro i eq
    obtain rfl := Option.some.inj eq
    exact (p.scan.blockedFacts p.blocked).2.1)
  exact ⟨_,_,facts,.inl (scanStart facts p.atSchedule)⟩

theorem approachFresh (p : ExecFreshReady w e sig b v k x) : Approach w e sig b k x :=
  ⟨_,_,p.parkFacts,.inl (scanStart p.parkFacts p.atSchedule)⟩

theorem approachExited (h : WaitingScan w e sig b k x none 0x2070b2)
    (start : SlotModel.SysTransition.AtSchedule (view x)) : Approach w e sig b k x := by
  have facts := h.parkFacts (fun _ no => nomatch no)
  exact ⟨_,_,facts,.inl (scanStart facts start)⟩

def PeerCut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (P : PlatformState → Prop) (k l : Nat) : Prop :=
  ∃ t a, k < t ∧ t ≤ l ∧ P a ∧ Approach w e sig b t a

theorem beforePeer (keep : Retained w e sig b i P)
    (entry : PhysicalEntry LiveQueueVisits w e sig b k v) (ne : i ≠ v)
    (old : P (traceWith e sig b (k+1))) : P (traceWith e sig b k) := by
  have fr := PeerFrame.user entry.src.user (.snoc (.zero _ _) entry.tr.edge entry.log) ne
  exact keep.peer old ⟨fun p hp => (fr.held p hp).symm,fun p hp => (fr.image p hp).symm,
    fun off h => (fr.control off h).symm⟩

theorem faultCut (keep : Retained w e sig b i P)
    (entry : PhysicalEntry LiveQueueVisits w e sig b k v)
    (trap : UserRun.AtTrap w sig (k+1) v (traceWith e sig b (k+1))) (ne : i ≠ v)
    (pending : P (traceWith e sig b (k+1)))
    (lt : k < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    PeerCut w e sig b P k l := by
  have old := beforePeer keep entry ne pending
  have src : PhysicalEntry ServiceVisits w e sig b k v :=
    ⟨entry.start,entry.src,entry.tr,entry.log,entry.here,entry.before,entry.balance,
      entry.calibrated,entry.pid,⟨entry.prior.1,entry.prior.2.1⟩,
      ⟨entry.current.1,entry.current.2.1⟩⟩
  have queue := (entry.prior.2.2 (.inl entry.src.user.cpu.ready.slot.user.cpl)).1
  obtain ⟨_,_,_,_,plan⟩ := RunGuardCold.PhysicalEntry.trapIngressQueue src trap queue
  obtain ⟨m,d,lo,hi,path,_,exit,pre,bound,prior,files,qD⟩ :=
    byUser plan (fun tick => tick.priv) rfl entry.here.covered lt user
  have cut := src.backedVisit.forgetBacking.cut path
  obtain ⟨_,_,reap⟩ := exit.decisionQueue src pre bound prior files cut qD
  obtain ⟨t,c,lo',hi',_,_,out,hist,_⟩ :=
    byUser reap (fun tick => tick.priv) cut.actual cut.covered hi user
  have common := out.commons hist src.here src.src src.tr src.log rfl
  have scan := out.waiting src.here src.src src.tr src.log rfl common
  have facts := scan.parkFacts (fun _ no => nomatch no)
  refine ⟨t,c,by omega,hi',keep.survivor old (out.survivorFrame ne (keep.live old)),_,_,facts,?_⟩
  rcases out.choice with ⟨_,absent⟩ | ⟨s,first,choice⟩
  · exact (absent i ne (keep.live old)).elim
  rcases choice with ⟨wait,atRetry,sp,stack⟩ | ⟨run,pick⟩
  · have hit := out.waitingRetry first wait atRetry sp stack
    refine .inl ⟨_,by omega,(facts.retryTrace hit rfl).weaken ?_⟩
    rintro r a ⟨fr,_,retry,before⟩
    exact ⟨.inr (.inl ⟨_,_,_,_,retry,before⟩),fr⟩
  exact .inr ⟨s,run,.inl pick⟩

end Kernel.Proofs.Direct.ProcessSwitch
