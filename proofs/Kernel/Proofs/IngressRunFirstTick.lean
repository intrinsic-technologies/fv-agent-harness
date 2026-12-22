import Kernel.Proofs.AssemblySliceInvariant
import Kernel.Proofs.IngressRunSliceInterval
import Kernel.Proofs.IngressRunStartupTick
import Kernel.Proofs.ConsoleRunReportTick
import Kernel.Proofs.AssemblySliceRequest
import Kernel.Proofs.RunGuardRequest
import Kernel.Proofs.RegistryPCStartUser
import Kernel.Proofs.RunNmiPrefix
import Kernel.Proofs.LoaderBoundaryColdByte

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (Program Request Launch ReturnedAt callerPC)
open RunGuardCold (FirstStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

structure FirstTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) : Prop where
  here : Reached Assembly.ExecutionInvariant w e sig b k (traceWith e sig b k)
  edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)
  caller : (traceWith e sig b k).cpu.CPL = 3 →
    c6iMetalLayout.activeSlotOfCR3 (traceWith e sig b k).cpu.CR3 = some 0
  backed : PrivateBacked (traceWith e sig b k).cpu.external →
    PrivateBacked (traceWith e sig b (k+1)).cpu.external
  compare : ∀ {rx y}, Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b k (traceWith e sig b k) y →
    PrivateBacked (traceWith e sig b k).cpu.external →
    AtTick w e rx sig b k (traceWith e sig b k) y

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i k j l m n : Nat} {up : Bool}

theorem hereReached (p : Assembly.Here w e sig b k (traceWith e sig b k)) :
    Reached Assembly.ExecutionInvariant w e sig b k (traceWith e sig b k) :=
  ⟨p.boot,p.covered,rfl,⟨p.inv.1,.inr p.inv.2⟩,p.intact,p.cfg⟩

theorem FirstTick.user (trace : Assembly.UserTraceThrough w e sig b 0 i (traceWith e sig b i) n)
    (lo : i ≤ k) (hi : k ≤ n)
    (kind : (traceWith e sig b k).cpu.CPL = 3 ∨
      ∃ s r, s ≤ k ∧ k < r ∧ RunNmi.UserPauses 0 w e sig s (traceWith e sig b s)
        r (traceWith e sig b r)) : FirstTick w e sig b k := by
  have here := hereReached (trace.cuts k lo (Nat.le_succ_of_le hi)).1
  have path := trace.history.map (Q := fun t a c o =>
    Edge e sig t a c o ∧ UserRun.UserEdge w e sig b 0 t a c o)
    (fun _ _ _ _ edge checked => ⟨edge,checked⟩)
  obtain ⟨edge,tick⟩ := (path.traced trace.start.atIndex trace.start.covered).2.2
    k lo (Nat.lt_succ_of_le hi)
  have owner := fun user => (tick.user user).1.source.slot.active
  rcases kind with user | ⟨s,r,fromS,untilR,pause⟩
  · have checked := (tick.user user).1
    refine ⟨here,edge,owner,?_,?_⟩
    · intro pre
      obtain ⟨t,bus,state,_⟩ := retired_iff.mp edge
      rw [state]
      exact (userBacked (checked.attempt.retired bus) pre (checked.kind t bus)).complete bus
    intro rx y ctx pre
    have step := checked.ingress ctx pre
    exact ⟨fun _ => step.1,step.2⟩
  have replay : MacLog.Replays e (raiseSignal (sig k) (traceWith e sig b k)) := by
    rcases pauseAt here rfl pause fromS untilR with ⟨_,_,_,_,p⟩ | ⟨h,_,_,_,_,eq,p⟩
    · exact p.enterReplays
    subst k
    exact p.leaveReplays
  refine ⟨here,edge,owner,fun pre p hp =>
    SlotModel.HighCert.replayPresent edge replay p (pre p hp),?_⟩
  intro rx y ctx pre
  exact ctx.pauseTick pre rfl pause tick fromS untilR

theorem FirstTick.waiting (trace : Assembly.UserTraceThrough w e sig b 0 i (traceWith e sig b i) n)
    (wait : Assembly.Slice.Waiting w e sig b i (traceWith e sig b i) n)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) i)
    (lo : i ≤ k) (hi : k ≤ n) : FirstTick w e sig b k := by
  apply FirstTick.user trace lo hi
  rcases wait with ⟨r,h,_,pause⟩ | ⟨m,_,load,r,h,_,pause⟩
  · exact .inr ⟨i,r,lo,Nat.lt_of_le_of_lt hi h,pause⟩
  rcases Nat.lt_trichotomy k m with early | eq | late
  · exact .inr ⟨i,m,lo,early,load.before⟩
  · subst k
    exact .inl ((pauseRegs load.before).2.2.trans first.1)
  exact .inr ⟨m+1,r,late,Nat.lt_of_le_of_lt hi h,pause⟩

theorem FirstTick.request (r : Request w e sig b up i (traceWith e sig b i) m j)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) i) (lo : i ≤ k) (hi : k ≤ j) :
    FirstTick w e sig b k := by
  apply FirstTick.user r.call.trace lo hi
  rcases Nat.eq_or_lt_of_le hi with eq | earlier
  · subst k
    exact .inl r.call.caller.cpu.ready.slot.user.cpl
  rcases Nat.lt_trichotomy k m with early | eq | late
  · exact .inr ⟨i,m,lo,early,r.load.before⟩
  · subst k
    exact .inl ((pauseRegs r.load.before).2.2.trans first.1)
  exact .inr ⟨m+1,j,late,earlier,r.pauses⟩

end Kernel.Proofs.Direct.RunIngress
