import Harness.Proofs.IrqReleaseBoot

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Release
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.KernelRamModel Harness.Spec.Runtime Kernel.Spec.Execution Kernel.Spec.Guarantees
open Device Low Low.Channel
open Low.Sched (M)
open scoped X86.Machine.Hardware

variable {r : KernelRun} {k l start : Nat} {v : Irq.View} {root : Word}

def hardwareStores (r : KernelRun) (j : Nat) : Stores := storesAt r.env (before r j)

theorem hardwareReplay (o : ScheduledKernel r) (cov : r.Covered (k+1)) (x : Word)
    (lo : x.toNat < 0x1600000) :
    (M r (k+1))[x]? = (IrqLatch.replay (M r k) (hardwareStores r k))[x]? := by
  letI := binding r k
  obtain ⟨t,run⟩ := (next_iff_raw r.env (before r k)).mp ⟨_,_,Device.scheduled o.booted r k cov⟩
  have eff : IrqLatch.Effect (stage r k) t :=
    IrqLatch.step (L := large.layout) (sb := r.env.staticBindings) (before r k).tsc
      ⟨r.boot.2.1.1,r.boot.2.1.2.2.1⟩ run
  obtain ⟨ys,log,eq⟩ := eff.2.2.2.2
  have cpu : (processor r.env (before r k)).1 = some (.next (raw t)) := by
    unfold processor cpuStep Uart.runCpu
    rw [run]
    rfl
  have actual : hardwareStores r k = t.external.storesRev.reverse := by
    unfold hardwareStores storesAt Uart.stores
    rw [run]
  have log' : t.external.storesRev = ys := log.trans (List.append_nil _)
  refine (Device.outside o.booted (cov.mono (Nat.le_succ k)) (x := x) cpu (Direct.Protected.excluded (.inl lo))).trans ?_
  change t.external.ram[x]? = _
  rw [eq,actual,log',stage_ram]

theorem LinkTables.hardwareStep (o : ScheduledKernel r) (cov : r.Covered (k+1))
    (pub : Publications (hardwareStores r k)) (old : LinkTables (M r k)) :
    LinkTables (M r (k+1)) := by
  have bound {a : Word} {n : Nat} (small : a.toNat+4 ≤ 0x1600000)
      (h : Publication (hardwareStores r k) a n)
      (prev : (memLoad (M r k) a 32).toNat < n) :
      (memLoad (M r (k+1)) a 32).toNat < n := by
    have eq : memLoad (M r (k+1)) a 32 =
        memLoad (IrqLatch.replay (M r k) (hardwareStores r k)) a 32 := by
      apply Sched.loadEq
      intro j hj
      exact hardwareReplay o cov _ (by rw [Pipes.small_add (by omega)]; omega)
    rw [eq]
    exact h.bound _ prev
  refine ⟨?_,?_,?_⟩
  · intro x lo hi
    exact (o.journal cov).live x (.inl (by omega)) (old.resident x lo hi)
  · intro idx
    have := ofileAddr_bounds idx
    have := ofile8_toNat idx
    exact bound (by omega) (pub.obj idx) (old.objects idx)
  · intro i j hj
    have loc : (inoBlock i j).toNat = 0x222ae0 + 8296*i.val + (104+4*j) := inoNat _ (by omega)
    have := i.isLt
    have le := old.blocks i j hj
    exact Nat.le_of_lt_succ (bound (by omega) (pub.block i j hj) (by omega))

theorem LinkTables.hardwareSpan (o : ScheduledKernel r) (cov : r.Covered l)
    (ord : k ≤ l) (old : LinkTables (M r k))
    (stores : ∀ j, k ≤ j → j < l → Publications (hardwareStores r j)) :
    LinkTables (M r l) := by
  induction ord with
  | refl => exact old
  | @step j hj ih =>
    exact LinkTables.hardwareStep o cov (stores j hj (by omega))
      (ih (cov.mono (Nat.le_succ _)) (fun i lo hi => stores i lo (by omega)))

def PhysicalLinkHistory (v : Irq.View) (start : Nat) (root : Word) : Prop :=
  ∀ t, IrqReached v.real t root 0x2021e0 → v.cut start ≤ t ∧
    ∀ j, v.cut start ≤ j → j < t → Publications (hardwareStores v.real j)

def PhysicalExecFromStores (v : Irq.View) (start : Nat) :=
  ∀ {root depth}, PhysicalLinkHistory v start root →
    Irq.Release.BootExecAccess v start root depth → ∀ {k sp ret s},
    Irq.Low.Reached v k root 0x201980 → irqReg v.real (v.cut k) 4 = sp →
    Contains (v.state k).cpu.external sp ret →
    Space (v.state k).cpu.external sp (depth+20) → ret.toNat < 2^32 →
    irqReg v.real (v.cut k) 7 = Roles.procAddr s →
    ExecFacts (v.state k).cpu.external s → Irq.Low.Channel.ExecVec.UserVectors v k root s →
    GlobalConfinement (M v.real (v.cut k)) →
    ∃ l ans, IrqSyscallResult v.real (v.cut k) (v.cut l) root ret sp ans (ExecWrites sp) ∧
      ExecOutcome (M v.real (v.cut k)) (M v.real (v.cut l)) s ans ∧
      GlobalConfinement (M v.real (v.cut l))

end JobChannel.HTTPS.Agent.Release
