import Harness.Proofs.IrqFiniteSimulation
import Harness.Proofs.IrqReleaseAll36
import Harness.Proofs.IrqLifecycle
import Harness.Proofs.IrqPhysical
import Harness.Proofs.ConfinementFrames
import Harness.Proofs.IrqReleaseDerive
import Harness.Proofs.IrqBootExec

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Release

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Harness.Spec.Runtime
open Low Low.Channel Low.RamfsMut Low.RamfsMut.BootFS
open Low.Sched (M)

variable {m n : Ram} {len root : Word} {v : Irq.View} {start : Nat} {r : KernelRun}

private theorem initializedPhysical (a : IrqMemory.Agree m n) (initial : Initialized n len) :
    Initialized m len := by
  have id (i : Fin 256) : ident m i = ident n i := by
    have := node_val i
    exact a.load _ _ (by omega)
  have fld (i : Fin 256) (off : Nat) (hi : off ≤ 32) :
      field m i off = field n i off := by
    have := field_val i off (by omega)
    exact a.load _ _ (by omega)
  refine ⟨?_,fun i h => (id i).trans (initial.vacant i h),?_,?_,
    (a.load _ _ (by decide)).trans initial.counter,(a.load _ _ (by decide)).trans initial.hint,
    (a.load _ _ (by decide)).trans initial.work,
    initial.bound.transport (fun x _ hi => a.low x (by omega)),
    (a.load (node 2 + 8) 64 (by decide)).trans initial.size⟩
  · intro i h
    unfold initData
    rw [id,fld i 16 (by decide),fld i 20 (by decide),fld i 24 (by decide),
      fld i 28 (by decide),fld i 32 (by decide)]
    exact initial.headers i h
  · intro i
    rw [fld i 24 (by decide)]
    exact initial.parents i
  · intro i ne j hj
    have := blockAddr i j hj
    have := node_val i
    exact (a.load (node i + num (104+4*j)) 32 (by omega)).trans (initial.others i ne j hj)

def PhysicalBootLayout (r : KernelRun) (start : Nat) : Prop :=
  ∃ k l root sp ret, k ≤ l ∧ l ≤ start ∧
    IrqSyscallResult r k l root ret sp (irqReg r l 0) (arena sp noneMask) ∧
    Initialized (M r l) (irqReg r k 7) ∧ field (M r l) 2 20 = 0 ∧
    field (M r l) 2 16 &&& 7 = 0 ∧
    accessBits (field (M r l) 2 16) (field (M r l) 2 20) 2 = 0

theorem physicalBootFinite (sim : Irq.FiniteSimulation v start) (h : Irq.Release.BootLayout v start) :
    PhysicalBootLayout v.real (v.cut start) := by
  obtain ⟨k,l,root,sp,ret,kl,lt,_,result,initial,_⟩ := h
  have atReturn := initializedPhysical (sim.agree l lt) initial
  refine ⟨v.cut k,v.cut l,root,sp,ret,sim.mono kl,sim.mono lt,?_,?_,atReturn.keyPrivate⟩
  · rw [sim.registers l lt 0]
    exact (sim.prefix lt).syscallResult result
  · rw [sim.registers k (Nat.le_trans kl lt) 7]
    exact atReturn

structure BootDisk (m : Ram) : Prop where
  resident : Ramfs.Resident m
  invariants : Ramfs.RamfsInvariants m
  blocks : ∀ i, Channel.BlockBounds m i

theorem BootDisk.transport (h : BootDisk n) (a : IrqMemory.Agree m n) : BootDisk m := by
  refine ⟨?_,a.disk.filesystem.inv h.invariants,?_⟩
  · intro x lo hi
    rw [a.low x (by omega)]
    exact h.resident x lo hi
  · intro i j hj
    have := blockNat i hj
    rw [a.load _ _ (by omega)]
    exact h.blocks i j hj

def PhysicalLinks (v : Irq.View) (root : Word) :=
  ∀ k (idx : Fin 128), Irq.Low.Reached v k root 0x2021e0 →
    (irqReg v.real (v.cut k) 7).setWidth 32 = BitVec.ofNat 32 idx.val →
    ofileRefs (M v.real (v.cut k)) idx = 1 →
    (ofileKind (M v.real (v.cut k)) idx = 1 ∨ ofileKind (M v.real (v.cut k)) idx = 2) →
    FileLink (M v.real (v.cut k)) idx

def PhysicalExec (v : Irq.View) (start : Nat) :=
  ∀ {root depth}, Irq.Release.LinkHistory v start root →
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

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000

derive_irq bootRolesReset, BootReset.Result.tables, BootReset.Result.idle,
  BootReset.Result.outcome, BootReset.Result.trail

def PhysicalBootReset (v : Irq.View) : Prop :=
  ∀ {file : ElfExec.FileData} {k root s depth}, Irq.Release.BootReset.Site v k root s →
    Irq.Release.UnmapAccess v root → Irq.Release.ReadAccess v root depth file →
    Irq.Release.PageAccess v root → Irq.Release.BootReset.Frame v (k+4) root s →
    Irq.Low.ElfExec.CommitAccess (Irq.Low.ElfExec.commitFrame v (k+4) root s) depth file →
    ∃ l, Irq.Low.ElfExec.TablesPreserved v k l s ∧ currentWord (M v.real (v.cut l)) = 0xffffffff ∧
      IrqFlow v.real (v.cut k) (v.cut l)
        (fun x => ElfExec.commitChanges s (irqReg v.real (v.cut k) 4) x.toNat) ∧
      ((irqReg v.real (v.cut l) 0 = 0 ∧ IrqReached v.real (v.cut l) root (BootReset.resume s)) ∨
       (irqReg v.real (v.cut l) 0 ≠ 0 ∧ IrqReached v.real (v.cut l) root 0x2081e2))

end JobChannel.HTTPS.Agent.Release
