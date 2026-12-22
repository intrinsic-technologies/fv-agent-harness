import Harness.Proofs.IrqDispatch
import Harness.Proofs.IrqFiniteSimulation
import Harness.Proofs.IrqErasedView
import Harness.Proofs.IrqMaskedPrefix
import Harness.Proofs.IrqReleaseAll36

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Release
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Harness.Spec.Runtime
open Device Low Low.Channel
open Low.Sched (M)
open Low.Irq.Erased (Guard)

variable {r : KernelRun} {v : Irq.View} {start i l : Nat} {c : IrqClock r start}
  {entry : KernelEntry} {P : Nat → Prop}

theorem finiteReturn (sim : Irq.FiniteSimulation v l) (post : P l) :
    PhysicalReturn v P (v.cut l) :=
  ⟨l,rfl,post,sim.resume l (Nat.le_refl _),sim.ram l (Nat.le_refl _),sim.burst l,
    sim.hit_resume l (Nat.le_refl _),sim.hit_ram l (Nat.le_refl _),sim.padding l⟩

structure ErasedReturn (v : Irq.View) (P : Nat → Prop) (l : Nat) : Prop where
  post : P l
  covered : v.Covered l
  simulation : Irq.FiniteSimulation v l
  physical : PhysicalReturn v P (v.cut l)
  confined : GlobalConfinement (M v.real (v.cut l))

inductive ErasedTrace (v : Irq.View) : Nat → (Nat → Prop) → Prop where
  | done {k : Nat} : ErasedTrace v k (fun j => j = k)
  | step {k : Nat} {entry : KernelEntry} {P : Nat → Prop} :
      Irq.Release.KernelTransition v k entry P → ErasedTrace v k P
  | gap {k l : Nat} : k ≤ l → v.Covered l →
      SameFds (v.state k).cpu.external (v.state l).cpu.external →
      SameAuthority (v.state k).cpu.external (v.state l).cpu.external →
      ErasedTrace v k (fun j => j = l)
  | thenDo {k : Nat} {P Q : Nat → Prop} : ErasedTrace v k P →
      (∀ j, P j → ErasedTrace v j Q) → ErasedTrace v k Q

structure ErasedDispatch (v : Irq.View) : Prop where
  safety : ScheduledSafety v.real
  prefixAt : ∀ {n}, v.Covered n → Irq.FiniteSimulation v n
  numbers : ∀ nr : Fin 37, ∀ {j P}, Irq.Release.syscallInputs nr.val v j P → v.Covered j →
    GlobalConfinement (M v.real (v.cut j)) → ∃ l, ErasedReturn v P l
  dispatch : ∀ nr : Word, ∀ {j P},
    (if nr.toNat < 37 then Irq.Release.syscallInputs nr.toNat v j P
      else Irq.Release.Input.dispatchEnosys nr v j P) → v.Covered j →
    GlobalConfinement (M v.real (v.cut j)) → ∃ l, ErasedReturn v P l
  single : ∀ {j entry P}, Irq.Release.KernelTransition v j entry P → v.Covered j →
    GlobalConfinement (M v.real (v.cut j)) → ∃ l, ErasedReturn v P l
  paths : ∀ {j P}, ErasedTrace v j P → v.Covered j →
    GlobalConfinement (M v.real (v.cut j)) → ∃ l, ErasedReturn v P l
  flow : ∀ {i j P}, Irq.Low.Direct.Flow v i j P → v.Covered j →
    IrqFlow v.real (v.cut i) (v.cut j) P
  returns : ∀ {i j root ret sp ans P}, Irq.Low.Channel.SyscallResult v i j root ret sp ans P →
    IrqSyscallResult v.real (v.cut i) (v.cut j) root ret sp ans P
  abi : ∀ {i j root ret sp P}, Irq.Low.ElfExec.AbiReturn v i j root ret sp P →
    IrqAbiReturn v.real (v.cut i) (v.cut j) root ret sp (fun x => P x.toNat)

structure PrefixView (v : Irq.View) : Prop where
  kernel : ScheduledKernel v.real
  prefixAt : ∀ {n}, v.Covered n → Irq.FiniteSimulation v n

theorem PrefixView.finish (p : PrefixView v)
    (done : ∃ j, P j ∧ GlobalConfinement (v.state j).cpu.external ∧ v.Covered j) :
    ∃ j, ErasedReturn v P j := by
  obtain ⟨j,post,gc,h⟩ := done
  have sim := p.prefixAt h
  exact ⟨j,post,h,sim,finiteReturn sim post,(sim.policyAt j (Nat.le_refl _)).mpr gc⟩

end JobChannel.HTTPS.Agent.Release
