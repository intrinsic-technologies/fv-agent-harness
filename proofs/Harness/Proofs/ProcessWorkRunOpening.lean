import Harness.Proofs.ProcessWorkRunParent
import Harness.Proofs.ProcessWorkRunReleaseSpec
import Harness.Proofs.ProcessDisclosureInputs

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Harness.Proofs.ProcessWorkRun
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessResults
open JobChannel.HTTPS.Agent.ProcessResults.Run (Parent Opened)
open JobChannel.Harness Harness.Spec.Headline Harness.Spec.Runtime
open ToolsShared Harness.Proofs.ProcessDisclosure
open Kernel.Spec.Guarantees.ProcessView hiding Frame Word image
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {s t u w : CPU} {a : Tools.Action} {f : Frame} {r : KernelRun}
  {k n i j pc : Nat} {e : ResultIO.Event} {row : ResultIO.Row} {live : Live} {stop : Prop}

structure Paired (r : KernelRun) (first : ResultIO.Event) : Prop where
  pipe : Capture.PipeCall r first
  free : Capture.FreePair r first.issue
  created : ∃ row, ResultIO.Created r first row

structure PairAtFork (r : KernelRun) (first fork : ResultIO.Event) : Prop extends Paired r first where
  number : fork.nr r = 22

inductive StartCall (r : KernelRun) (a : Tools.Action) (s : CPU) : List ResultIO.Event → CPU → Nat → Prop
  | pipe {t : CPU} : AtPipe s t → StartCall r a s [] t 0x225d
  | fork {t : CPU} {first : ResultIO.Event} : Parent a s t 0x1c56 → Descriptors t → gpr t 0 = 22 →
      Paired r first → StartCall r a s [first] t 0x1c56
  | shut {t : CPU} {first fork : ResultIO.Event} : gpr t 0 = 5 → gpr t 7 = 3 → PairAtFork r first fork →
      StartCall r a s [first,fork] t 0x1c6d
  | close {t : CPU} {first fork shut : ResultIO.Event} : gpr t 0 = 5 → gpr t 7 = 2 →
      PairAtFork r first fork → shut.nr r = 5 → shut.fd r = 3 →
      StartCall r a s [first,fork,shut] t 0x1ff2

structure Opening (r : KernelRun) (k n i : Nat) (f : Frame) (a : Tools.Action)
    (s : CPU) (live : Live) (stop : Prop) : Prop where
  past : ∀ {es j t}, live es j t → Past r k j i f es
  bound : ∀ {es j t}, live es j t → j ≤ k+n
  route : ∀ {es j t u}, live es j t → Guard t u → stop ∨ ∃ l, j ≤ l ∧ live es l u
  resume : ∀ {es j t pc}, live es j t → Request t pc → StartCall r a s es t pc →
    stop ∨ ∃ (e : ResultIO.Event) (u : CPU), j ≤ e.issue ∧ live es e.issue t ∧ Resume r k n e t u pc ∧
      live (es ++ [e]) e.resume u ∧
      (e.nr r = 27 → 0 ≤ e.code r → Capture.FreePair r e.issue)

theorem Opening.ofSession (h : Session r k n i f a live)
    (free : ProcessWorkspace.AllocationVacancy r k n) : Opening r k n i f a s live False where
  past := h.past
  bound := h.bound
  route := fun now path => .inr (h.route now (ProcessWorkRun.route path))
  resume := by
    intro es j t pc now req _
    obtain ⟨e,u,ord,actual,reply,next⟩ := h.resume now req
    refine .inr ⟨e,u,ord,actual,reply,next,?_⟩
    intro num _
    exact free e.issue reply.lo (Nat.lt_of_lt_of_le reply.next.order reply.hi) reply.call
      (by change e.nr r ∈ [4,27]; rw [num]; decide)

theorem forkFile (files : Files.History large r.state k (k+n))
    (reply : Resume r k n e t u 0x1c56) (num : gpr t 0 = 22) :
    ResultIO.FileCall r k e (.fork 0) ∧ gpr u 0 ≠ 0 ∧ e.code r ≠ 0 := by
  have nr := reply.before.rax.trans num
  have which : Files.Number (r.state e.issue) 1 := .inl (by rw [nr]; decide)
  obtain ⟨l,early,pub,ret,_⟩ := files.returned 1 _ _ reply.lo reply.hi reply.call which reply.next
  have ok : 0 ≤ e.code r → Files.Success (r.state e.issue) (r.state l) 1 := by
    intro nonneg
    have effect := files.applied 1 _ _ reply.lo (Nat.le_trans (Nat.le_of_lt early) reply.hi)
      reply.call which pub
    exact effect.result.resolve_left (by
      rw [ResultIO.Event.code,ret] at nonneg
      omega)
  have ne : e.code r ≠ 0 := by
    intro zero
    have good := ok (by omega)
    unfold Files.Success at good
    rw [nr] at good
    have positive : 0 < (r.state l).cpu.GPR[0].toNat := good.1
    rw [ResultIO.Event.code,ret,BitVec.toInt_eq_toNat_cond] at zero
    have := (r.state l).cpu.GPR[0].isLt
    split at zero <;> omega
  refine ⟨⟨⟨by rw [nr]; rfl,rfl⟩,True.intro,l,early,pub,ret.symm,ok⟩,?_,ne⟩
  intro zero
  apply ne
  rw [← reply.result,zero]
  rfl

theorem closeEvent {fd : Nat} (reply : Resume r k n e t u pc) (num : gpr t 0 = 5)
    (arg : (gpr t 7).toNat = fd) : e.nr r = 5 ∧ e.fd r = fd := by
  have ptr : (r.state e.issue).cpu.GPR[7] = gpr t 7 := (reply.before.equal.regs.gpr 7).symm
  rw [ResultIO.Event.nr,ResultIO.Event.fd,reply.before.rax,num,ptr,arg]
  exact ⟨rfl,rfl⟩

end Harness.Proofs.ProcessWorkRun
