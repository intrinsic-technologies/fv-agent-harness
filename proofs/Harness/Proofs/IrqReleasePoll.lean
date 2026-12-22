import Harness.Proofs.IrqFiniteSimulation
import Harness.Proofs.IrqErasedView
import Harness.Proofs.IrqMaskedPrefix
import Harness.Proofs.IrqReleaseAll36

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Harness.Spec.Runtime
open Channel NicSys

theorem Irq.FiniteSimulation.pollReadiness {v : Irq.View} {l : Nat}
    (s : Irq.FiniteSimulation v l) (k : Nat) (hi : k+9 ≤ l) :
    Irq.Low.NicSys.readiness v k = irqReadiness v.real (v.cut k) (v.hit (k+9)) := by
  have sample (head : H) : D v.real (v.hit (k+9)) (rxCompletion head) 32 =
      memLoad (v.state (k+9)).cpu.external (rxCompletion head) 32 := by
    apply Sched.loadEq
    intro j hj
    have := readyBound head
    apply s.hit_ram _ hi
    unfold Ist2Frame
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  unfold D M at sample
  unfold irqReadiness Irq.Low.NicSys.readiness
  simp only [D,M,Irq.Low.NicSys.D,Irq.Low.NicSys.M]
  rw [(s.agree k (by omega)).load rxHead 16 (by decide),(s.agree k (by omega)).load online 32 (by decide),sample]
  rfl

end JobChannel.HTTPS.Agent.Low

namespace JobChannel.HTTPS.Agent.Release

open X86 X86.Machine X86Proofs Harness.Spec.Runtime Kernel.Spec Kernel.Spec.Platform
open Low Low.Channel Low.Loop
open Low.Sched (M)

variable {v : Irq.View} {k l n : Nat} {root ret buf : Word}

def physicalPollBits (v : Irq.View) (rx tx : Nat) (events : BitVec 16) : BitVec 32 :=
  ((if irqReadiness v.real (v.cut rx) (v.hit (rx+9)) = 0 then 0 else 1) |||
    (if NicSys.spaceAnswer v.real (v.cut tx) = 0 then 0 else 4)) &&& events.setWidth 32

private theorem pollBits_eq (sim : Irq.FiniteSimulation v l) (rx tx : Nat)
    (rxDone : rx+9 ≤ l) (txDone : tx ≤ l) (events : BitVec 16) :
    Irq.Low.pollNetBits v rx tx events = physicalPollBits v rx tx events := by
  have txSample : NicSys.spaceAnswer v.real (v.cut tx) = Irq.Low.NicSys.spaceAnswer v tx := by
    unfold NicSys.spaceAnswer NicSys.D
    rw [(sim.agree tx txDone).load NicSys.online 32 (by decide)]
    rfl
  unfold physicalPollBits Irq.Low.pollNetBits
  rw [sim.pollReadiness rx rxDone,txSample]

private theorem pollBytes (sim : Irq.FiniteSimulation v l) (access : Irq.Low.PollAccess v k root 0 buf n)
    (t : Nat) (le : t ≤ l) (i : Nat) (hi : i < n*8) :
    (M v.real (v.cut t))[Transfer.userByte 0 buf i]? =
      (v.state t).cpu.external[Transfer.userByte 0 buf i]? := by
  rcases access with zero|⟨_,ctx⟩
  · omega
  exact (sim.agree t le).high _ (.inr (Transfer.userByte_bounds 0
    (Irq.Low.Transfer.CopyContext.span ctx) hi).1)

private theorem pollField (sim : Irq.FiniteSimulation v l) (access : Irq.Low.PollAccess v k root 0 buf n)
    (ord : k ≤ l) (i : Nat) (hi : i < n) (off bits : Nat) (small : off + bits/8 ≤ 8) :
    memLoad (M v.real (v.cut k)) (pollUserAt buf i + num off) bits =
      memLoad (v.state k).cpu.external (pollUserAt buf i + num off) bits := by
  apply StackCopy.loadBytes
  intro j hj
  simp only [pollUserAt,pollAt,BitVec.add_assoc,num_add]
  exact pollBytes sim access k ord _ (by omega)

def PhysicalPollSamples (v : Irq.View) (k l : Nat) (root buf : Word) (i : Nat)
    (answer : BitVec 32) : Prop :=
  ∃ rx tx, v.cut k ≤ v.cut rx ∧ v.cut rx ≤ v.cut tx ∧ v.cut tx ≤ v.cut l ∧
    IrqReached v.real (v.cut rx) root 0x209690 ∧ IrqReached v.real (v.cut tx) root 0x209490 ∧
    answer = physicalPollBits v rx tx (memLoad (M v.real (v.cut k)) (pollUserAt buf i + 4) 16)

structure PhysicalPoll (v : Irq.View) (k l : Nat) (root ret buf : Word) (n : Nat) : Prop where
  site : IrqReached v.real (v.cut l) root ret
  step : ∀ j, v.cut k ≤ j → j < v.cut l → GlobalConfinement (M v.real j) →
    NoIssue v.real j ∧ GlobalConfinement (M v.real (j+1))
  answer : ∃ values : Nat → BitVec 32,
    (∀ i < n, memLoad (M v.real (v.cut k)) (pollUserAt buf i) 32 = 0x400 →
      PhysicalPollSamples v k l root buf i (values i)) ∧
    (irqReg v.real (v.cut l) 0 = parked ∨
      irqReg v.real (v.cut l) 0 = num (pollCount values n) ∧
      ∀ i < n, memLoad (M v.real (v.cut l)) (pollUserAt buf i + 6) 16 = (values i).setWidth 16)

theorem physicalPollFinite (sim : Irq.FiniteSimulation v l) (result : Irq.Low.PollNetResult v k l root ret buf n)
    (access : Irq.Low.PollAccess v k root 0 buf n) : PhysicalPoll v k l root ret buf n := by
  have one := Irq.Low.PollNetResult.step result access
  obtain ⟨start,j,values,out,seen⟩ := result
  have ret := Irq.Low.PollResultWith.returned out
  have ord := Irq.Low.Direct.Flow.order (Irq.Low.Channel.SyscallResult.flow ret)
  have res := sim.syscallResult ret
  refine ⟨res.dest,?_,values,?_,?_⟩
  · intro t lo hi conf
    obtain ⟨i,left,right,li,hj⟩ := Irq.Simulation.interval ord lo hi
    rw [sim.succ] at hj
    by_cases before : t < v.hit i
    · exact ⟨sim.padding i t li before,handlerPreserves sim.kernel ((sim.burst i).inside t li before) conf⟩
    have eq : t = v.hit i := by omega
    subst t
    have a : IrqMemory.Agree (M v.real (v.hit i)) (v.state i).cpu.external :=
      fun x _ out => sim.hit_ram i (by omega) x (by unfold Ist2Frame; omega)
    obtain ⟨quiet,post⟩ := one i left right (a.symm.global conf)
    rw [←sim.succ]
    exact ⟨sim.atHit i (by omega) quiet,(sim.agree (i+1) (by omega)).global post⟩
  · intro i hi net
    have fd := pollField sim access ord i hi 0 32 (by decide)
    rw [show pollUserAt buf i + num 0 = pollUserAt buf i from BitVec.add_zero _] at fd
    have value := seen i hi
    unfold Irq.Low.PollObservation at value
    have wire : memLoad (Irq.Low.Sched.M v k) (pollUserAt buf i) 32 = 0x400 := fd.symm.trans net
    rw [ite_eq_left wire] at value
    obtain ⟨a,b,rx,tx,lo,up,_,_,samples,bits⟩ := value
    have rxTime := Irq.Low.PollSamples.rxTime samples
    have txTime := Irq.Low.PollSamples.txTime samples
    have done := Irq.Low.PollSamples.done samples
    refine ⟨rx,tx,sim.mono (by omega),sim.mono (by omega),sim.mono (by omega),
      (sim.prefix (m := rx) (by omega)).reached (Irq.Low.PollSamples.rxCall samples),
      (sim.prefix (m := tx) (by omega)).reached (Irq.Low.PollSamples.txCall samples),?_⟩
    have events := pollField sim access ord i hi 4 16 (by decide)
    rw [show num 4 = 4 from rfl] at events
    rw [bits,pollBits_eq sim rx tx (by omega) (by omega),events]
    rfl
  · have val := res.rax
    split at val
    · exact .inl val
    · rename_i free
      have output := Irq.Low.PollResultWith.copy out free
      have physical := output.copy (Transfer.userAt (Transfer.homeOf 0) buf)
        (M v.real (v.cut l)) (pollBytes sim access l (Nat.le_refl l))
      exact .inr ⟨val,physical.results⟩

def ScheduledNetPoll (v : Irq.View) : Prop :=
  ∀ {k P}, Irq.Release.Input.sys_poll_net v k P →
    ∃ l root ret buf n, P l ∧ PhysicalPoll v k l root ret buf n

end JobChannel.HTTPS.Agent.Release
