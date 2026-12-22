import Kernel.Proofs.ProcessPipeVectorFreshStop
import Kernel.Proofs.ProcessPipeVectorFreshImage
import Kernel.Proofs.HighCopyIngressBacking

namespace Kernel.Proofs.Direct.ProcessPipeVector
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open Assembly.Slice (RetryNumber)
open PipeRetry (AtSource Bound PeerCarries NewOrCarried)
open ProcessPipeCall (DispatchRoute)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j d n l : Nat} {i : Slot} {ip : Addr} {dir : Bool}

theorem vectorNumber {a : Nat} (accepts : a = 2 ∨ a = 3) : ∃ wr, a = scalar wr + 2 := by
  rcases accepts with two | three
  · exact ⟨false,two⟩
  exact ⟨true,three⟩

variable [Kernel.Proofs.NetworkConfig]

theorem through (bodies : LoggedBodies)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (number : nr (traceWith e sig b) j = scalar dir + 2)
    (lt : j < d) (bound : Bound e sig b d) :
    AtSource e sig b i j d ∨ ∃ l, j < l ∧ l ≤ d ∧ Stop w e sig b j i ip dir l := by
  have sim := ProcessBoundary.replay (sig := sig) entry.here.boot
  have atJ := sim.state ((sim.covered.mpr call.covered).mono (Nat.le_succ j))
  have num : nr (Execution.traceWith e sig b) j = scalar dir + 2 := by
    unfold nr
    rw [atJ]
    exact number
  have raw : (regRax (traceWith e sig b j).cpu).toNat = scalar dir + 2 := number
  have initial : (Execution.traceWith e sig b j).cpu.CPL = 3 :=
    by rw [atJ]; exact entry.src.user.cpu.ready.slot.user.cpl
  obtain ⟨k,_,first⟩ := RunIngress.firstUserUpTo (Execution.traceWith e sig b) j
    ⟨j,Nat.le_refl _,initial⟩
  obtain ⟨u,lo,hi,front,dispatch⟩ := dispatchThrough entry call raw lt bound
  have route : DispatchRoute w e sig b j i ip u (traceWith e sig b u) := dispatch.2
  have prev := route.away entry
  have cv := (route.ticks.traced (b₀ := b) rfl call.covered).1
  have issue := dispatch.issue entry call first num
  obtain ⟨m,pos,plan⟩ := dispatch.loggedRun entry call issue raw bodies
  rcases plan.until (Nat.le_succ_of_le hi) with ⟨r,c,path,len,_,rp,frames⟩ | ⟨c,path⟩
  · rcases Nat.lt_or_ge d r with past | early
    · exact .inl (stopInBody sim issue cv (by omega) prev path hi past)
    have eligible : RetryNumber (regRax (traceWith e sig b j).cpu) := by
      cases dir
      · rw [show regRax (traceWith e sig b j).cpu = 2 from BitVec.eq_of_toNat_eq raw]
        unfold RetryNumber
        decide
      rw [show regRax (traceWith e sig b j).cpu = 3 from BitVec.eq_of_toNat_eq raw]
      unfold RetryNumber
      decide
    obtain ⟨full,eq,_⟩ := path.traced rfl cv
    subst c
    have owners : OwnsTransfers (Execution.traceWith e sig b) i j r :=
      ownsThroughBody entry issue cv (by omega) prev front path
    exact .inr (finishThrough entry call eligible rp frames owners (by omega) early full bound)
  exact .inl (stopInBody sim issue cv (by omega) prev path hi (Nat.lt_succ_self _))

theorem Stop.history (cut : Stop w e sig b j i ip dir l) (peers : PeerCarries)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (number : nr (traceWith e sig b) j = scalar dir + 2)
    (lo : j < l) (inside : BlockFrame.Interior (traceWith e sig b) j l) :
    NewOrCarried w e sig b i j l (traceWith e sig b l) := by
  intro v blocked
  by_cases same : v = i
  · subst v
    refine .inl ⟨rfl,ip,lo,(fun t jt tl user => inside t jt tl user.1),cut.parked blocked,?_,?_⟩
    · intro ne
      refine cut.reads i (.inr ?_)
      cases dir
      · exact (ne number).elim
      rfl
    intro k p wr _ scalarCall
    have sim := ProcessBoundary.replay (sig := sig) entry.here.boot
    have atJ := sim.state ((sim.covered.mpr entry.here.covered).mono (Nat.le_succ j))
    have bad := scalarCall.number
    unfold nr at bad
    rw [atJ] at bad
    change nr (traceWith e sig b) j = scalar wr at bad
    rw [number] at bad
    have small : scalar wr ≤ 1 := by cases wr <;> decide
    omega
  exact .inr (peers blocked same
    ⟨entry.src.user.cpu.ready.slot.user.cpl,entry.src.user.cpu.ready.slot.active⟩
    (Nat.le_of_lt lo) inside (cut.words v same) (cut.reads v (.inl same)) cut.owns)

theorem boundOfBodies (bodies : LoggedBodies) (peers : PeerCarries) : VectorBound := by
  intro w e sig b j i n ip d entry call accepts lt inside bound
  obtain ⟨dir,num⟩ := vectorNumber accepts
  rcases through bodies entry call num lt bound with hit | ⟨l,lo,hi,cut⟩
  · exact .inl hit
  exact .inr ⟨l,_,lo,hi,cut.approach,cut.history peers entry num lo
    (fun t jt tl => inside t jt (Nat.lt_of_lt_of_le tl hi))⟩

theorem imagesOfBodies (bodies : LoggedBodies) : VectorImages := by
  intro w e sig b j i n ip d v entry call accepts ne lt cov user _
  obtain ⟨dir,num⟩ := vectorNumber accepts
  rcases through bodies entry call num lt (.user cov user) with hit | ⟨l,lo,hi,cut⟩
  · have sim := ProcessBoundary.replay (sig := sig) entry.here.boot
    exact (hit.1 (by rw [sim.state (sim.covered.mpr cov)]; exact user)).elim
  exact ⟨l,lo,hi,cut.approach,cut.words v ne,cut.reads v (.inl ne),
    cut.fx v ne,cut.off v ne⟩

end Kernel.Proofs.Direct.ProcessPipeVector
