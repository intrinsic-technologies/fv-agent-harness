import Harness.Proofs.ElfValidate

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

open Pipes (Frames Waits)
variable {step : Nat}

theorem pipeStep {step : Nat}
    (h : ∀ x : Word, 0x212960 ≤ x.toNat → x.toNat < 0x222ae0 →
      (r.state (step + 1)).cpu.external[x]? = (r.state step).cpu.external[x]?)
    (e : Harness.Pipe) : Pipes.Stationary r step e := by
  have bd : 0x212960 ≤ (Pipes.base e).toNat ∧ (Pipes.base e).toNat + 4120 ≤ 0x222ae0 := by
    cases e <;> decide
  have count := Pipes.countVal e
  have hbyte (p : Word) (hlo : 0x212960 ≤ p.toNat) (hhi : p.toNat < 0x222ae0) :
      ramReadByte (r.state (step + 1)).cpu.external p = ramReadByte (r.state step).cpu.external p :=
    congrArg (fun o : Option UInt8 => o.getD 0) (h p hlo hhi)
  have hword (p : Word) (hlo : 0x212960 ≤ p.toNat) (hhi : p.toNat + 4 ≤ 0x222ae0) :
      ramReadU32 (r.state (step + 1)).cpu.external p = ramReadU32 (r.state step).cpu.external p :=
    Pipes.word_congr fun i hi => hbyte _ (by rw [Pipes.small_add (by omega)]; omega)
      (by rw [Pipes.small_add (by omega)]; omega)
  constructor
  · exact congrArg (fun w : UInt32 => w == 1) (hword (Pipes.base e) (by omega) (by omega))
  · exact congrArg UInt32.toNat (hword (Pipes.base e + 16) (by omega) (by omega))
  · intro i hi
    have addr := Pipes.cellVal e hi
    unfold Harness.chunkMax at hi
    exact hbyte (Pipes.cell e i) (by omega) (by omega)

theorem SharedTables.waits (h : SharedTables r (k+n) (k+t)) (le : n ≤ t)
    (fr : Frames r k n) : Waits r k n t := by
  have walk (j : Nat) (lo : n ≤ j) (hi : j ≤ t) : Waits r k n j := by
    induction lo with
    | refl => exact .refl fr
    | @step j lj ih =>
      have prev := ih (by omega)
      have hj : n ≤ j := lj
      have same : ∀ d, Pipes.Stationary r (k+j) d :=
        pipeStep fun x h1 h2 => h.pipeSteps (k+j) (by omega) (by omega) x ⟨h1,h2⟩
      exact prev.add (.of_all prev.frames same) (h.quiet (k+j) (by omega) (by omega))
  exact walk t le (Nat.le_refl _)

def WaitInterval (r : KernelRun) (k l : Nat) :=
  ∀ base n t, k = base+n → l = base+t → Frames r base n → Waits r base n t

structure TablesPreserved (r : KernelRun) (k l : Nat) (s : Slot) : Prop extends SharedTables r k l where
  waits : WaitInterval r k l
  descriptors : ∀ (i : Slot) (x : Word), ProcFdBytes i x → (M r l)[x]? = (M r k)[x]?
  flags : ∀ i, Stable r k l (procBytes i 704 716)
  can_net : ∀ i, D r l (field i 704) 32 = D r k (field i 704) 32
  can_fs : ∀ i, D r l (field i 708) 32 = D r k (field i 708) 32
  can_fork : ∀ i, D r l (field i 712) 32 = D r k (field i 712) 32
  otherProcs : ∀ i, i ≠ s → Stable r k l (procBytes i 0 912)
  otherMemory : ∀ i, i ≠ s → Stable r k l (area (c6iMetalLayout.slotBase i) (c6iMetalLayout.slotSize i))
  otherTables : ∀ i, i ≠ s → Stable r k l (area (c6iMetalLayout.slotPml4 i) 0x48000)

theorem slotSeparation (s i : Slot) (ne : i ≠ s) :
    2^32 ≤ (c6iMetalLayout.slotBase i).toNat ∧
    ((c6iMetalLayout.slotBase i).toNat + (c6iMetalLayout.slotSize i) ≤ (c6iMetalLayout.slotBase s).toNat ∨
     (c6iMetalLayout.slotBase s).toNat + 0x4000000 ≤ (c6iMetalLayout.slotBase i).toNat) ∧
    (c6iMetalLayout.slotPml4 i).toNat = 0x1c10000 + 0x48000*i.val := by
  revert s i
  decide +kernel

theorem commitTrail_preserves_tables (tr : Trail r k l (commitChanges s sp))
    (lim : sp.toNat ≤ 0x1600000) : TablesPreserved r k l s := by
  have layout := layoutData s
  have sn := s.isLt
  have low (y : Nat) (hi : y < 0x1200000) (hit : commitChanges s sp y) :
      procBytes s 0 688 y ∨ procBytes s 716 720 y ∨ procBytes s 736 768 y ∨
        (0x20d1f8 ≤ y ∧ y < 0x20d1fc) ∨ (0x211c20 ≤ y ∧ y < 0x211d60) := by
    simp only [commitChanges,loadChanges,Sched.localStack,pageChanges,leaves,userBytes,
      resetChanges,procBytes,area] at hit
    unfold procBytes
    omega
  have shared := tablesOfTrail tr (by
    intro y lo hi hit
    have h := low y (by omega) hit
    unfold procBytes at h
    omega)
  have priv (i : Slot) (y : Nat)
      (h : procBytes i 704 716 y ∨ procBytes i 776 904 y) : ¬ commitChanges s sp y := by
    intro hit
    have := i.isLt
    unfold procBytes at h
    have off := low y (by omega) hit
    unfold procBytes at off
    by_cases cmp : i.val ≤ s.val <;> omega
  have flag (i : Slot) (j : Nat) (lo : 704 ≤ j) (hi : j ≤ 712) :
      D r l (field i j) 32 = D r k (field i j) 32 := by
    have := i.isLt
    apply tr.read _ _ (by rw [Sched.fieldNat _ (by omega)]; omega)
    intro y hy
    unfold area at hy
    rw [Sched.fieldNat _ (by omega)] at hy
    exact priv i y (.inl (by unfold procBytes; omega))
  refine ⟨shared,?_,?_,?_,fun i => flag i _ (by decide) (by decide),
    fun i => flag i _ (by decide) (by decide),fun i => flag i _ (by decide) (by decide),?_,?_,?_⟩
  · intro base n t hk hl fr
    have := tr.order
    subst k l
    exact shared.waits (by omega) fr
  · intro i x hx
    have h := procFdBytes_bounds i hx
    have := i.isLt
    exact tr.frame x (.inl (by omega)) (priv i _ (.inr (by unfold procBytes; omega)))
  · intro i x hx
    have := i.isLt
    exact tr.frame x (.inl (by unfold procBytes at hx; omega)) (priv i _ (.inl hx))
  · intro i ne x hx
    have ix := i.isLt
    have neq : i.val ≠ s.val := mt Fin.ext ne
    unfold procBytes at hx
    apply tr.frame _ (.inl (by omega))
    intro hit
    have off := low x.toNat (by omega) hit
    unfold procBytes at off
    omega
  · intro i ne x hx
    have far := slotSeparation s i ne
    unfold area at hx
    apply tr.frame _ (.inr (.inr (by omega)))
    simp only [commitChanges,loadChanges,Sched.localStack,pageChanges,leaves,userBytes,
      resetChanges,procBytes,area]
    omega
  · intro i ne x hx
    have far := slotSeparation s i ne
    have ix := i.isLt
    have neq : i.val ≠ s.val := mt Fin.ext ne
    unfold area at hx
    apply tr.frame _ (.inr (.inl (by omega)))
    simp only [commitChanges,loadChanges,Sched.localStack,pageChanges,leaves,userBytes,
      resetChanges,procBytes,area]
    omega

end JobChannel.HTTPS.Agent.Low.ElfExec
