import Kernel.Proofs.ProcessPipeVectorFreshRegular
import Kernel.Proofs.ProcessPipeVectorFreshStop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector.Regular
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open Kernel.Proofs.KernelObjects.Ramfs (ofKind)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.Schedule (stateWord)
open RunGuardCold.Fresh (Replied)
open ProcessPipeCall (FreshQuiet selectedOfEndpoint)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

def File (x : PlatformState) (i : Slot) : Prop :=
  ∃ (f : Fin 32) (o : Fin 128), x.cpu.GPR[7] = bump f.val ∧
    slotNumber x.cpu.external i f = o.val+1 ∧ ofKind x.cpu.external o.val = 1

def Silent (s : TraceStates) (k j l : Nat) : Prop :=
  ∀ t, j ≤ t → t < l → ∀ p wr xs, ¬ Commit s k t p wr xs

def SameState (i : Slot) : Check :=
  fun _ a c _ => stateWord c.cpu.external i = stateWord a.cpu.external i

def Free (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (i : Slot) (ip : Addr) (t : Nat) (x : PlatformState) : Prop :=
  Replied w e sig b j i ip t x ∧ (view x).regs[0] ≠ kBlock ∧
    ReadsKept i true (traceWith e sig b j) x

def CountBodies : Prop :=
  ∀ {w e sig b j i n ip u a},
    PhysicalEntry LiveQueueVisits w e sig b j i → IssuedCall w e sig b j i n ip →
    Dispatched w e sig b j i ip u a → nr (traceWith e sig b) j = 3 →
    File (traceWith e sig b j) i →
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (SameState i) cost u a (Free w e sig b j i ip)

variable {s : TraceStates} {k j u t r l : Nat} {i : Slot} {ip : Addr}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b c : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem File.excludes {p : Rings.Pipe} {wr : Bool} (file : File (s j) i)
    (ep : Endpoint s i j p wr) : False := by
  obtain ⟨f,o,fd,slot,kind⟩ := file
  obtain ⟨f',o',fd',slot',kind',_⟩ := selectedOfEndpoint ep
  have eq := congrArg BitVec.toNat (fd.symm.trans fd')
  rw [bump,bump,addr_nat (by omega : f.val < 2^64),addr_nat (by omega : f'.val < 2^64)] at eq
  have same : f = f' := Fin.ext eq
  subst f'
  have obj : o = o' := Fin.ext (Nat.add_right_cancel (slot.symm.trans slot'))
  subst o'
  rw [kind] at kind'
  exact absurd kind' (by cases wr <;> decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem Silent.extend (h : Silent s k j r) (tail : FreshQuiet s r l) : Silent s k j l := by
  intro t lo hi p wr xs event
  rcases Nat.lt_or_ge t r with pre | post
  · exact h t lo pre p wr xs event
  exact tail.noCommit post hi event

theorem silentBody (sim : Refinement.Match e sig b)
    (cv : CoveredPrefix e sig b u) (lo : j < u)
    (file : File (Execution.traceWith e sig b j) i)
    (prev : Away (Execution.traceWith e sig b) i j u)
    (front : FreshQuiet (Execution.traceWith e sig b) j u)
    (path : Span e sig (LoggedStep (Execution.traceWith e sig b) k j i true)
      u (traceWith e sig b u) r c) :
    Silent (Execution.traceWith e sig b) k j r := by
  intro t jt tr p wr xs event
  rcases Nat.lt_or_ge t u with pre | body
  · exact front.noCommit jt pre event
  exact file.excludes (fromBody sim cv lo prev path t body tr p wr xs event).2.endpoint

theorem freeByPark {cost : Nat}
    (plan : Resume.PlanCost e sig (SameState i) cost u (traceWith e sig b u)
      (Free w e sig b j i ip))
    (cv : CoveredPrefix e sig b u) (lo : j+1 < u) (ur : u ≤ r) (rl : r ≤ l)
    (rp : Replied w e sig b j i ip r (traceWith e sig b r))
    (parked : stateWord (traceWith e sig b l).cpu.external i = 2) :
    ∃ t, j+1 < t ∧ t ≤ l ∧ CoveredPrefix e sig b t ∧
      Free w e sig b j i ip t (traceWith e sig b t) := by
  rcases plan.until (Nat.le_trans ur rl) with ⟨t,x,path,len,hi,out⟩ | ⟨x,path⟩
  · obtain ⟨cov,eq,_⟩ := path.traced rfl cv
    subst x
    exact ⟨t,by omega,hi,cov,out⟩
  have edges := (path.traced rfl cv).2.2
  have start := rp.state
  rw [SlotModel.SysTransition.state_field] at start
  have stable : ∀ q, r ≤ q → q ≤ l → stateWord (traceWith e sig b q).cpu.external i = 1 := by
    intro q rq ql
    induction q with
    | zero => rw [← Nat.le_zero.mp rq]; exact start
    | succ q ih =>
      rcases Nat.lt_or_eq_of_le rq with lt | eq
      · have step : stateWord (traceWith e sig b (q+1)).cpu.external i =
            stateWord (traceWith e sig b q).cpu.external i := edges q (by omega) ql
        exact step.trans (ih (by omega) (by omega))
      rw [← eq]
      exact start
  exact absurd ((stable l rl (Nat.le_refl _)).symm.trans parked) (by decide)

end Kernel.Proofs.Direct.ProcessPipeVector.Regular
