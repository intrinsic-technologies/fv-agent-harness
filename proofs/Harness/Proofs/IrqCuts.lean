import Harness.Proofs.IrqBase
import Harness.Proofs.IrqStorageNmi
import Harness.Proofs.IrqSimulation

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86Proofs
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees Harness.Spec.Runtime
open IrqMemory Channel
open Sched (M)
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Protected)

variable {r : KernelRun} {k l u t : Nat} {v : Irq.View}
  {root ret sp ans : Word} {P Q : Word → Prop} {A : Nat → Prop}

structure IrqReached (r : KernelRun) (k : Nat) (root pc : Word) : Prop where
  covered : r.Covered k
  ring : (r.state k).cpu.CPL = 0
  rip : (r.state k).cpu.RIP = pc
  cr3 : (r.state k).cpu.CR3 = root
  code : Image (M r k)

structure IrqFootprint (r : KernelRun) (k l : Nat) (P : Word → Prop) : Prop where
  order : k ≤ l
  tick : ∀ j, k ≤ j → j < l → ∀ x : Word, x.toNat < 0x1200000 → ¬ P x →
    (M r (j+1))[x]? = (M r j)[x]?
  frame : ∀ x, Protected x → ¬ Ist2Frame x → ¬ P x → (M r l)[x]? = (M r k)[x]?

structure IrqFlow (r : KernelRun) (k l : Nat) (P : Word → Prop) : Prop
    extends IrqFootprint r k l P where
  quiet : ∀ j, k ≤ j → j < l → NoIssue r j

theorem IrqFootprint.global (f : IrqFootprint r k l P)
    (off : ∀ s x, ProcRange s 704 716 x ∨ ProcRange s 776 904 x → ¬ P x)
    (old : GlobalConfinement (M r k)) : GlobalConfinement (M r l) := by
  have load (s : Fin 16) (a : Word) (n : Nat)
      (inRange : ∀ j < n/8, ProcRange s 704 716 (a + BitVec.ofNat 64 j) ∨
        ProcRange s 776 904 (a + BitVec.ofNat 64 j)) :
      memLoad (M r l) a n = memLoad (M r k) a n := by
    apply Sched.loadEq
    intro j hj
    have p := inRange j hj
    have low : (a + BitVec.ofNat 64 j).toNat < 0x1200000 := by
      unfold ProcRange at p
      omega
    exact f.frame _ (.inl (by omega)) (outside_ist2 low) (off s _ p)
  have fd : SameFds (M r k) (M r l) := by
    intro s i
    have := fdAddr_val s i
    have := fdFlagsAddr_val s i
    constructor
    · unfold fdOfile
      apply congrArg BitVec.toNat
      apply load s
      intro j hj
      right
      unfold ProcRange
      rw [Pipes.small_add (by omega)]
      omega
    · unfold fdFlags
      apply load s
      intro j hj
      right
      unfold ProcRange
      rw [Pipes.small_add (by omega)]
      omega
  have au : SameAuthority (M r k) (M r l) := by
    intro s
    have eq (d : Nat) (lo : 704 ≤ d) (hi : d ≤ 712) :
        memLoad (M r l) (Roles.procAddr s + BitVec.ofNat 64 d) 32 =
        memLoad (M r k) (Roles.procAddr s + BitVec.ofNat 64 d) 32 := by
      apply load s
      intro j hj
      have := procOffset s d (by omega)
      left
      unfold ProcRange
      rw [Pipes.small_add (by omega)]
      omega
    exact ⟨eq 704 (by decide) (by decide),eq 708 (by decide) (by decide),
      eq 712 (by decide) (by decide)⟩
  exact ⟨fd.preserve old.1,au.preserve old.2⟩

def irqReg (r : KernelRun) (i : Nat) (j : BitVec 5) : Word :=
  (r.state i).cpu.GPR[gprIndex j].setWidth 64

structure IrqAbiReturn (r : KernelRun) (k l : Nat) (root ret sp : Word) (P : Word → Prop) : Prop where
  dest : IrqReached r l root ret
  rsp : irqReg r l 4 = sp + 8
  calleeSaved : ∀ j, callee j → j ≠ 4 → irqReg r l j = irqReg r k j
  flow : IrqFlow r k l P

structure IrqSyscallResult (r : KernelRun) (k l : Nat) (root ret sp ans : Word)
    (P : Word → Prop) : Prop extends IrqAbiReturn r k l root ret sp P where
  rax : irqReg r l 0 = ans
  live : ∀ x, Protected x → ¬ Ist2Frame x → ((M r k)[x]?).isSome → ((M r l)[x]?).isSome

namespace Irq.Simulation
variable (s : Simulation v)
include s

theorem agree (i : Nat) : Agree (M v.real (v.cut i)) (v.state i).cpu.external :=
  fun x p o => s.ram i x p (by unfold Ist2Frame; omega)

theorem registers (i : Nat) (j : BitVec 5) :
    irqReg v.real (v.cut i) j = reg (Irq.Low.stage v i) j := by
  unfold irqReg
  rw [(s.resume i).2.2.1]
  rfl

omit s in
theorem interval (ord : k ≤ l) (lo : v.cut k ≤ t) (hi : t < v.cut l) :
    ∃ i, k ≤ i ∧ i < l ∧ v.cut i ≤ t ∧ t < v.cut (i+1) := by
  induction ord with
  | refl => omega
  | @step j hj ih =>
    by_cases lt : t < v.cut j
    · obtain ⟨i,kl,jh,b,e⟩ := ih lt
      exact ⟨i,kl,by omega,b,e⟩
    exact ⟨j,hj,Nat.lt_succ_self _,by omega,hi⟩

theorem quiet_span (ord : k ≤ l) (quiet : ∀ i, k ≤ i → i < l → Irq.Low.NoIssue v i) :
    ∀ j, v.cut k ≤ j → j < v.cut l → NoIssue v.real j := by
  intro j lo hi
  obtain ⟨i,b,e,li,hj⟩ := interval ord lo hi
  exact s.quiet i (quiet i b e) j li hj

end Irq.Simulation
end JobChannel.HTTPS.Agent.Low
