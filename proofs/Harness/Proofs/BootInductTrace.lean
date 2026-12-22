import Harness.Proofs.IrqPhysicalDispatch

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.BootInduct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.Guarantees Harness.Spec.Runtime
open Low Low.Channel Release
open Low.Sched (M)

variable {r : KernelRun} {v : Irq.View} {k i j l : Nat} {out : NicResult}

def PolicyByte (x : Word) : Prop :=
  ∃ s : Fin 16, ProcRange s 704 716 x ∨
    ∃ fd : Fin 32, (fdAddr s fd).toNat ≤ x.toNat ∧ x.toNat < (fdAddr s fd).toNat + 3

theorem PolicyByte.low {x : Word} (h : PolicyByte x) : x.toNat < 0x220000 := by
  obtain ⟨s,auth | ⟨fd,_,hi⟩⟩ := h
  · unfold ProcRange at auth
    omega
  · have := fdAddr_val s fd
    omega

def PolicyWrite (v : Irq.View) (i : Nat) : Prop :=
  (v.real.state (v.hit i)).cpu.CPL ≠ 3 ∧
    ∃ (x : Word) (b : UInt8), PolicyByte x ∧
      (x,b) ∈ storesAt v.real.env (Device.before v.real (v.hit i)) ∧
      (M v.real (v.hit i+1))[x]? ≠ (M v.real (v.hit i))[x]?

theorem active_user (o : ScheduledKernel r) (cov : r.Covered (i+1))
    (ring : (r.state i).cpu.CPL = 3) : ∃ s, UserTick r i s := by
  obtain ⟨s,active,_⟩ := (o.booted.confinement.startupPageConfinement.2 _ _ _ r.boot
    r.signals i (cov.mono (Nat.le_succ _))).1 ring
  exact ⟨s,ring,active,cov⟩

theorem physicalUnchanged (o : ScheduledKernel v.real) (hit : v.real.Covered (v.hit i+1))
    (none : ¬ PolicyWrite v i) (x : Word) (byte : PolicyByte x) :
    (M v.real (v.hit i+1))[x]? = (M v.real (v.hit i))[x]? := by
  by_cases ring : (v.real.state (v.hit i)).cpu.CPL = 3
  · obtain ⟨_,u⟩ := active_user o hit ring
    exact u.stays o x byte.low
  apply Classical.byContradiction
  intro changed
  have low := byte.low
  exact changed ((o.journal hit).frame x (.inl (by omega))
    (fun b mem => none ⟨ring,x,b,byte,mem,changed⟩))

private theorem unchanged (sim : Irq.FiniteSimulation v l) (cov : v.Covered l)
    (lt : i < l) (none : ¬ PolicyWrite v i) (x : Word) (byte : PolicyByte x) :
    (v.state (i+1)).cpu.external[x]? = (v.state i).cpu.external[x]? := by
  have low := byte.low
  have off := outside_ist2 (x := x) (by omega)
  have real := sim.covered l cov
  have hit : v.real.Covered (v.hit i+1) :=
    real.mono (by rw [← sim.succ]; exact sim.mono lt)
  rw [← sim.ram (i+1) lt x (.inl (by omega)) off,sim.succ,
    ← sim.hit_ram i (Nat.le_of_lt lt) x off]
  exact physicalUnchanged sim.kernel hit none x byte

theorem policyOfBytes {m m' : Ram}
    (frame : ∀ x : Word, PolicyByte x → m'[x]? = m[x]?) :
    SameFds m m' ∧ SameAuthority m m' := by
  constructor
  · intro s fd
    have ha := fdAddr_val s fd
    have hf := fdFlagsAddr_val s fd
    constructor
    · unfold fdOfile
      apply congrArg BitVec.toNat
      apply Sched.loadEq
      intro t lt
      have := Pipes.small_add (a := fdAddr s fd) (i := t) (by omega)
      exact frame _ ⟨s,.inr ⟨fd,by omega,by omega⟩⟩
    · unfold fdFlags
      apply Sched.loadEq
      intro t lt
      have := Pipes.small_add (a := fdFlagsAddr s fd) (i := t) (by omega)
      exact frame _ ⟨s,.inr ⟨fd,by omega,by omega⟩⟩
  · intro s
    have field (n : Nat) (lo : 704 ≤ n) (hi : n ≤ 712) :
        memLoad m' (Roles.procAddr s + BitVec.ofNat 64 n) 32 =
          memLoad m (Roles.procAddr s + BitVec.ofNat 64 n) 32 := by
      apply Sched.loadEq
      intro t lt
      have := procOffset s n (by omega)
      have := Pipes.small_add (a := Roles.procAddr s + BitVec.ofNat 64 n) (i := t) (by omega)
      exact frame _ ⟨s,.inl ⟨by omega,by omega⟩⟩
    exact ⟨field 704 (by decide) (by decide),field 708 (by decide) (by decide),
      field 712 (by decide) (by decide)⟩

theorem policyFrame_of_noWrite (p : PrefixView v) (ord : k ≤ l) (cov : v.Covered l)
    (none : ∀ i, k ≤ i → i < l → ¬ PolicyWrite v i) :
    SameFds (v.state k).cpu.external (v.state l).cpu.external ∧
    SameAuthority (v.state k).cpu.external (v.state l).cpu.external := by
  apply policyOfBytes
  intro x byte
  have sim := p.prefixAt cov
  suffices ∀ j, k ≤ j → j ≤ l →
      (v.state j).cpu.external[x]? = (v.state k).cpu.external[x]? from this l ord (Nat.le_refl _)
  intro j lo
  induction lo with
  | refl => exact fun _ => rfl
  | @step i hi ih =>
    intro next
    exact (unchanged sim cov next (none i hi next) x byte).trans (ih (by omega))

theorem erasedGap (p : PrefixView v) (ord : k ≤ l) (cov : v.Covered l)
    (none : ∀ i, k ≤ i → i < l → ¬ PolicyWrite v i) :
    ErasedTrace v k (fun t => t = l) := by
  obtain ⟨fds,auth⟩ := policyFrame_of_noWrite p ord cov none
  exact .gap ord cov fds auth

end JobChannel.HTTPS.Agent.BootInduct
