import Harness.Proofs.ElfOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.ElfExec
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Sched (R D M field area Trail Slot)
open _root_.JobChannel.HTTPS.Agent.Low.Channel
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add)

variable {root ret sp p q a x w : Word} {r : KernelRun} {k l u n : Nat} {s : Slot}

open _root_.JobChannel.HTTPS.Agent.Low.Direct (virtualAt stackBelow)
open Transfer (userByte homeOf userAt)
open Startup.Window (Span Present)
variable {m m' : Ram} {src dst buf hub off info : Word} {i j t depth : Nat}
variable {A B : Nat → Prop} {P : Word → Prop}
theorem storeInKernel {cpu : Cpu} {n : Nat} {v : BitVec n} (o : Ordinary r)
    (covered : r.Covered k) (h : @Store (binding r k) root (stage r k) cpu q p n v)
    (hi : p.toNat + n / 8 ≤ 0x1600000)
    (mask : ∀ j < n / 8, P (p + BitVec.ofNat 64 j)) :
    Reached r (k+1) root q ∧
    (∀ j, reg (stage r (k+1)) j = reg (stage r k) j) ∧
    Flow r k (k+1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k+1)).cpu.external[x]? = (memStore (r.state k).cpu.external p v)[x]?) := by
  letI := binding r k
  have eff : EffectAt r k root cpu q p v := h.toWriteEdge
  have step : quietResult r k cpu := eff.processor o.booted
  have after := Pipes.afterStore o.booted covered eff
  have noIss := eff.noIssue o.booted (by omega)
  have held := eff.held o covered (by omega)
  have keepOff (x : Word) (hx : Protected x) (noP : ¬ P x) :
      (r.state (k+1)).cpu.external[x]? = (r.state k).cpu.external[x]? := by
    rcases hx with low | high
    · rw [after x low]
      refine memStore_getElem?_of_ne _ _ _ _ ?_
      intro j hj eq
      exact noP (eq ▸ mask j hj)
    · exact held.ram x high
  refine ⟨step.atNext o h.ready h.pc covered, fun j => (step.next o ▸ h.regs j),
    ⟨by omega, fun j jlo jhi => by rw [show j = k by omega]; exact noIss, held.fixed,
      fun j jlo jhi x xlo noP => by rw [show j = k by omega]; exact keepOff x (.inl (by omega)) noP,
      keepOff, ?_⟩, after⟩
  intro x hx hlive
  rcases hx with low | high
  · rw [after x low]; exact memStore_isSome _ _ _ _ hlive
  · rw [held.ram x high]; exact hlive

inductive Phase where
  | validate | load | commit

structure Scope where
  sp : Word
  info : Word
  who : Slot

def Phase.mask (phase : Phase) (c : Scope) : Nat → Prop :=
  match phase with
  | .validate => validateChanges c.sp c.info
  | .load => loadChanges c.who c.sp
  | .commit => commitChanges c.who c.sp

variable {phase : Phase} {c : Scope}

theorem Phase.stack (phase : Phase) (c : Scope) {y : Nat} (h : Sched.localStack c.sp y) :
    phase.mask c y := by
  cases phase
  · exact .inl h
  · exact .inl h
  · exact .inl (.inl h)

def Unchanged (r : KernelRun) (k l : Nat) (kill : List (BitVec 5)) :=
  ∀ j, j ∉ kill → reg (stage r l) j = reg (stage r k) j

structure Op (phase : Phase) where
  pc : Word
  next : KernelRun → Nat → Word
  guard : Scope → KernelRun → Nat → Prop
  kill : List (BitVec 5)
  sound : ∀ {c : Scope} {r : KernelRun} {k : Nat} {root : Word}, Ordinary r →
    Reached r k root pc → guard c r k →
    Reached r (k+1) root (next r k) ∧ Trail r k (k+1) (phase.mask c) ∧ Unchanged r k (k+1) kill

def straight (p q : Word) (kill : List (BitVec 5)) (step : ∀ {r : KernelRun} {k : Nat} {root : Word},
    Ordinary r → Reached r k root p → Next r k root q ∧ Unchanged r k (k+1) kill) : Op phase :=
  ⟨p,fun _ _ => q,fun _ _ _ => True,kill,fun o h _ =>
    ⟨(step o h).1.dest,trailStill (step o h).1.still,(step o h).2⟩⟩

def reading (p q : Word) (am : AddrMode) (n : Nat) (kill : List (BitVec 5))
    (step : ∀ {r : KernelRun} {k : Nat} {root : Word}, Ordinary r → Reached r k root p →
      Backed (M r k) (am.addr (stage r k) q) n → Next r k root q ∧ Unchanged r k (k+1) kill) : Op phase :=
  ⟨p,fun _ _ => q,fun _ r k => Backed (M r k) (am.addr (stage r k) q) n,kill,
    fun o h rd => ⟨(step o h rd).1.dest,trailStill (step o h rd).1.still,(step o h rd).2⟩⟩

def pushing (p q : Word) (val : KernelRun → Nat → Word)
    (step : ∀ {r : KernelRun} {k : Nat} {root : Word}, Ordinary r → Reached r k root p →
      Cell (M r k) (R r k 4-8) → Pushed r k root q (R r k 4-8) (val r k)) : Op phase :=
  ⟨p,fun _ _ => q,fun c r k => Cell (M r k) (R r k 4-8) ∧ (R r k 4).toNat ≤ c.sp.toNat,[4],by
    intro c r k root o h guard
    have t := step o h guard.1
    exact ⟨t.dest,trailOfFlow (Transfer.pushAt t guard.2).1 fun _ hv => phase.stack c hv,fun j ne => t.regs j (by simpa using ne)⟩⟩

def writing (p q : Word) (am : AddrMode) (n : Nat)
    (bound : Scope → KernelRun → Nat → Prop)
    (admissible : ∀ {c : Scope} {r : KernelRun} {k : Nat},
      bound c r k → ∀ y, area (am.addr (stage r k) q) n y → phase.mask c y)
    (step : ∀ {r : KernelRun} {k : Nat} {root : Word}, Ordinary r → Reached r k root p →
      Writable (M r k) (am.addr (stage r k) q) n →
      (am.addr (stage r k) q).toNat+n ≤ 0x1600000 →
      Reached r (k+1) root q ∧ Flow r k (k+1) (RangeMask (am.addr (stage r k) q) n) ∧
      (∀ j, reg (stage r (k+1)) j = reg (stage r k) j)) : Op phase :=
  ⟨p,fun _ _ => q,fun c r k => Writable (M r k) (am.addr (stage r k) q) n ∧
    (am.addr (stage r k) q).toNat+n ≤ 0x1600000 ∧ bound c r k,[],by
    intro c r k root o h g
    obtain ⟨d,f,regs⟩ := step o h g.1 g.2.1
    exact ⟨d,trailOfFlow f fun _ hv => admissible g.2.2 _ hv,fun j _ => regs j⟩⟩

theorem rangeStore {cpu : Cpu} {bits : Nat} {v : BitVec bits} (o : Ordinary r)
    (covered : r.Covered k) (h : @Store (binding r k) root (stage r k) cpu q a bits v)
    (hi : a.toNat + bits/8 ≤ 0x1600000) :
    Reached r (k+1) root q ∧ Flow r k (k+1) (RangeMask a (bits/8)) ∧
    (∀ j, reg (stage r (k+1)) j = reg (stage r k) j) := by
  obtain ⟨d,regs,f,_⟩ := storeInKernel (P := RangeMask a (bits/8)) o covered h hi (by
    intro i lt; unfold RangeMask; rw [small_add (by omega)]; omega)
  exact ⟨d,f,regs⟩

def frame (c : Scope) (r : KernelRun) (k : Nat) :=
  0x1200000 + 112 ≤ (R r k 5).toNat ∧ (R r k 5).toNat ≤ c.sp.toNat + 40

theorem frameRange (g : frame c r k) (d n : Nat) (lo : n + 40 ≤ d) (hi : d ≤ 112)
    (y : Nat) (hy : area (R r k 5 - num d) n y) : phase.mask c y := by
  apply phase.stack
  unfold Sched.localStack
  unfold frame at g
  unfold area at hy
  rw [BitVec.toNat_sub,Transfer.wordNat (by omega)] at hy
  omega

end JobChannel.HTTPS.Agent.Low.ElfExec
