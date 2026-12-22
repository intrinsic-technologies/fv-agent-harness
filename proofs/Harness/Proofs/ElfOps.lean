import Harness.Proofs.ElfBytes
import Harness.Proofs.ElfMemcpy
import Harness.Proofs.CopyPages
import Harness.Proofs.FdConfinement
import Harness.Proofs.CopyIndex
import Harness.Proofs.SchedBase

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

def noexec : Word := 0xfffffffffffffff8

def procBytes (s : Slot) (lo hi y : Nat) : Prop :=
  0x20d210 + 912*s.val + lo ≤ y ∧ y < 0x20d210 + 912*s.val + hi

def userBytes (s : Slot) (y : Nat) : Prop := area (c6iMetalLayout.slotBase s) 0x4000000 y
def leaves (s : Slot) (y : Nat) : Prop := area (Transfer.ptBase s) 0x40000 y
def pageChanges (s : Slot) (y : Nat) : Prop := leaves s y ∨ procBytes s 760 768 y
def resetChanges (s : Slot) (y : Nat) : Prop :=
  procBytes s 0 688 y ∨ procBytes s 716 720 y ∨ procBytes s 736 744 y ∨
    (0x20d1f8 ≤ y ∧ y < 0x20d1fc)
def loadChanges (s : Slot) (sp : Word) (y : Nat) : Prop :=
  Sched.localStack sp y ∨ pageChanges s y ∨ userBytes s y
def commitChanges (s : Slot) (sp : Word) (y : Nat) : Prop :=
  loadChanges s sp y ∨ resetChanges s y ∨ procBytes s 744 760 y ∨
    (0x211c20 ≤ y ∧ y < 0x211d60)
def validateChanges (sp info : Word) (y : Nat) : Prop :=
  Sched.localStack sp y ∨ (0x629580 ≤ y ∧ y < 0x629940) ∨ area info 20 y

def userSpan (va len : Nat) := 0x100000000 ≤ va ∧ va + len ≤ 0x104000000
def pageVA (va : Word) := userSpan va.toNat 4096 ∧ va.toNat % 4096 = 0

def ramReadMask (sp : Word) (dst : Nat → Word) (n : Nat) (x : Word) :=
  StackPart sp x ∨ Seen dst n x

structure RamfsReadCb (r : KernelRun) (root : Word) (depth : Nat)
    (file : Word → Nat → Option UInt8) : Prop where
  run : ∀ {k : Nat} {ret sp inode off : Word} {dst : Nat → Word} {n : Nat},
    AtCall r k root 0x203380 ret sp inode off (virtualAt (dst 0)) (num n) →
    ret.toNat < 2^32 → Space (M r k) sp depth →
    0 < n → n ≤ 4096 → Range (M r k) dst n →
    (∀ j < n, ∀ b < n, dst j = dst b → j = b) →
    ∃ l v, SyscallResult r k l root ret sp v (ramReadMask sp dst n) ∧
      (v = num n → ∀ i < n, (M r l)[dst i]? = file inode (off.toNat+i))

def afterUnmap (m : Ram) (root : Word) (s : Slot) : Word :=
  if memLoad m 0x20d1f0 32 = BitVec.ofNat 32 s.val then c6iMetalLayout.slotPml4 s else root

structure AbiReturn (r : KernelRun) (k l : Nat) (root ret sp : Word) (A : Nat → Prop) : Prop where
  dest : Reached r l root ret
  ptr : R r l 4 = sp+8
  keep : ∀ j, callee j → j ≠ 4 → R r l j = R r k j
  trail : Trail r k l A

structure UnmapAllCb (r : KernelRun) (root : Word) : Prop where
  run : ∀ {k : Nat} {sp ret : Word} {s : Slot},
    Reached r k root 0x205620 → R r k 4 = sp → Contains (M r k) sp ret →
    Space (M r k) sp 1 → ret.toNat < 2^32 → R r k 7 = Roles.procAddr s →
    ∃ l, AbiReturn r k l (afterUnmap (M r k) root s) ret sp
        (fun y => Sched.localStack sp y ∨ pageChanges s y) ∧
      D r l (field s 760) 64 = 0 ∧
      ∀ i < 32768, D r l (Transfer.ptBase s + num (8*i)) 64 = 0

def mappedPage (m : Ram) (s : Slot) (va : Word) : Prop :=
  memLoad m (Transfer.ptBase s + num (8*((va.toNat - 2^32)/4096))) 64 =
    (c6iMetalLayout.slotBase s + num (va.toNat - 2^32)) ||| 0x67

def mapChanges (s : Slot) (sp va : Word) (y : Nat) : Prop :=
  Sched.localStack sp y ∨ procBytes s 760 768 y ∨
  area (Transfer.ptBase s + num (8*((va.toNat-2^32)/4096))) 8 y ∨
  area (c6iMetalLayout.slotBase s + num (va.toNat-2^32)) 4096 y

structure UserMapPageCb (r : KernelRun) (root : Word) : Prop where
  run : ∀ {k : Nat} {sp ret va : Word} {s : Slot},
    Reached r k root 0x2053e0 → R r k 4 = sp → Contains (M r k) sp ret →
    Space (M r k) sp 7 → ret.toNat < 2^32 → R r k 7 = Roles.procAddr s →
    R r k 6 = va → pageVA va →
    ∃ l, AbiReturn r k l root ret sp (mapChanges s sp va) ∧
      (R r l 0 = 0 → mappedPage (M r l) s va)

structure ProcResetCb (r : KernelRun) (root : Word) : Prop where
  run : ∀ {k : Nat} {sp bp info : Word} {s : Slot},
    Reached r k root 0x2017b4 → R r k 4 = sp → R r k 5 = bp →
    R r k 3 = Roles.procAddr s → R r k 15 = info →
    Space (M r k) sp 3 → Backed (M r k) info 8 → Backed (M r k) (bp-48) 8 →
    ∃ l, Reached r l root 0x20185a ∧ R r l 4 = sp ∧ R r l 3 = Roles.procAddr s ∧
      R r l 15 = info ∧ Trail r k l (fun y => Sched.localStack sp y ∨ resetChanges s y) ∧
      D r l (field s 648) 64 = D r k info 64 ∧
      D r l (field s 672) 64 = D r k (bp-48) 64

theorem trailOfFlow (fl : Flow r k l P) (sub : ∀ x, P x → A x.toNat) : Trail r k l A :=
  ⟨fl.order,fl.quiet,fun b lo hi x hx ne => fl.tick b lo hi x hx (mt (sub _) ne),
    fun x hx ne => fl.frame x hx (mt (sub _) ne),.ofFixed fl.fixed⟩

theorem trailStill (st : Still r k l) : Trail r k l A :=
  trailOfFlow (Flow.plain (P := fun _ => False) st) fun _ => False.elim

theorem layoutData (s : Slot) :
    2^32 ≤ (c6iMetalLayout.slotBase s).toNat ∧
    (c6iMetalLayout.slotBase s).toNat + 0x4000000 ≤ 2^38 ∧
    (homeOf s).data*4096 = (c6iMetalLayout.slotBase s).toNat ∧
    (Transfer.ptBase s).toNat = 0x1c13000 + 0x48000*s.val := by
  revert s; decide +kernel

theorem byteInSlot {live : Present} (s : Slot) (span : Span live buf.toNat n) (hi : i < n) :
    userBytes s (userByte s buf i).toNat := by
  rw [Transfer.userByte_shift s span hi,Transfer.userNat _ (Transfer.mappedAfter span hi),
    (layoutData s).2.2.1,Transfer.advancedVA span hi]
  have := span i hi
  unfold Startup.Window.IsMapped Startup.Window.startVA Startup.Window.extent at this
  unfold userBytes area Startup.Window.startVA
  omega

theorem mapInSlot (s : Slot) {va : Word} (ok : pageVA va) (y : Nat)
    (h : mapChanges s sp va y) : loadChanges s sp y := by
  have := layoutData s
  unfold pageVA userSpan at ok
  have pa : (c6iMetalLayout.slotBase s + num (va.toNat-2^32)).toNat =
      (c6iMetalLayout.slotBase s).toNat + (va.toNat-2^32) := by
    rw [BitVec.toNat_add,Transfer.wordNat (by omega),Nat.mod_eq_of_lt (by omega)]
  have pt : (Transfer.ptBase s + num (8*((va.toNat-2^32)/4096))).toNat =
      (Transfer.ptBase s).toNat + 8*((va.toNat-2^32)/4096) := by
    rw [BitVec.toNat_add,Transfer.wordNat (by omega),Nat.mod_eq_of_lt (by omega)]
  have q : (va.toNat-2^32)/4096 < 16384 := by omega
  have z : va.toNat-2^32 + 4096 ≤ 0x4000000 := by omega
  unfold mapChanges area at h
  unfold loadChanges pageChanges userBytes leaves area
  rw [pt,pa] at h
  rcases h with h|h|h|h
  · exact .inl h
  · exact .inr (.inl (.inr h))
  · exact .inr (.inl (.inl (by omega)))
  right; right
  omega

end JobChannel.HTTPS.Agent.Low.ElfExec
