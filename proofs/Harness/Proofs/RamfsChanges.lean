import Harness.Proofs.RamfsRelease

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace RamfsMut
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Channel
variable {r : KernelRun} {k l : Nat} {root ret sp p q a : Word} {P : Word → Prop}

open Code
variable {v : View}

variable {slot : Fin 16} {cwd : Bool} {m m' : Ram} {i : Slot} {post : Ram → Prop}

def cwdPart (slot : Fin 16) (cwd : Bool) (x : Word) :=
  cwd = true ∧ RangeMask (Roles.procAddr slot + 724) 4 x

abbrev Mutating (r : KernelRun) (k l : Nat) (root sp : Word) (slot : Fin 16) (cwd : Bool) :=
  Path r k l root sp (cwdPart slot cwd)

def Mutation (r : KernelRun) (k : Nat) (root ret sp : Word) (slot : Fin 16) (cwd : Bool)
    (post : Ram → Prop) :=
  ∃ u, SyscallResult r k u root ret sp (reg (stage r u) 0) (MutMask sp slot cwd) ∧
    Preserved r k u ∧ ((reg (stage r u) 0).msb = true ∨
      reg (stage r u) 0 = 0 ∧ post (r.state u).cpu.external)

def Agrees (m m' : Ram) := sameArea m m' 0x20d000 0x629300

def Wipe (m m' : Ram) (i : Slot) :=
  (¬releasable m i ∧ m' = m) ∨ (releasable m i ∧ Freed m m' i)

theorem indexIsZero (i : Slot) : (num i.val &&& num i.val == 0) = decide (i.val = 0) := by
  rw [BitVec.and_self]
  by_cases z : i.val = 0
  · rw [z]; decide
  have ne : num i.val ≠ 0 := by
    intro eq; have e := congrArg BitVec.toNat eq
    rw [num_val _ (by have := i.isLt; omega)] at e; exact z e
  rw [beq_eq_false_iff_ne.mpr ne,decide_eq_false z]

theorem identIsZero (m : Ram) (i : Slot) :
    condHolds 4 (cmpSpec (memLoad m (node i + 0) 64) (0#64)) = decide (ident m i = 0) := by
  rw [plusZero,condHolds_4,cmpSpec_ZF]
  apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq,decide_eq_true_eq]; rfl

def Removed (m m' : Ram) (i : Slot) :=
  field m' i 28 = 0 ∧ field m' i 32 = field m i 32

def Unlinked (m m' : Ram) := ∃ i, Removed m m' i ∧
  ∃ t w, Agrees m t ∧ Wipe (memStore t (node i + num 28) (0#32)) w i ∧ Agrees w m'

def RmdirPost (r : KernelRun) (k : Nat) (root sp : Word) (m' : Ram) :=
  ∃ i, Removed (r.state k).cpu.external m' i ∧ (∀ j, ¬child (r.state k).cpu.external (ix i) j) ∧
    ∃ a b, k ≤ a ∧ field (r.state a).cpu.external i 28 = 0 ∧
      RamfsInodePutCb r a b root 0x2048e1 (down sp 32) i

def cwdPtr (s : Fin 16) : Word := Roles.procAddr s + 724
def cwdVal (m : Ram) (s : Fin 16) := memLoad m (cwdPtr s) 32
def incRefs (m : Ram) (i : Slot) := memStore m (node i + num 32) (field m i 32 + 1)
def setDir (m : Ram) (s : Fin 16) (i : Slot) := memStore (incRefs m i) (cwdPtr s) (ix i)
def chdirEdit (m : Ram) (s : Fin 16) (i old : Slot) :=
  let t := setDir m s i
  memStore t (node old + num 32) (field t old 32 - 1)

def ChangedDir (m : Ram) (s : Fin 16) (m' : Ram) :=
  ∃ i old, cwdVal m s = ix old ∧ cwdVal m' s = ix i ∧
    field m' old 32 = (if old = i then field m old 32 + 1 else field m old 32) - 1 ∧
    (old ≠ i → field m' i 32 = field m i 32 + 1) ∧
    ∃ t w, Agrees m t ∧ Wipe (chdirEdit t s i old) w old ∧ Agrees w m'

theorem Agrees.refs (h : Agrees m m') (i : Slot) (d : Nat) (bd : d ≤ 8292) :
    field m' i d = field m i d := by
  have := field_val i d (by omega); have := i.isLt
  exact sameArea.load h _ 32 (by omega) (by omega) (by decide)

theorem cwdAddr (s : Fin 16) : 0x20d000 ≤ (cwdPtr s).toNat ∧ (cwdPtr s).toNat + 4 ≤ 0x211d60 := by
  have := Dispatch.procAddr_val s; have := s.isLt
  unfold cwdPtr
  have e : (Roles.procAddr s + 724).toNat = (Roles.procAddr s).toNat+724 := Pipes.small_add (a := Roles.procAddr s) (i := 724) (by omega)
  constructor <;> omega

theorem Agrees.cwdEq (h : Agrees m m') (s : Fin 16) : cwdVal m' s = cwdVal m s :=
  sameArea.load h _ 32 (cwdAddr s).1 (by have := (cwdAddr s).2; omega) (by decide)

theorem Agrees.bounds (h : Agrees m m') (bd : BlockBounds m) : BlockBounds m' := by
  intro i j hj; unfold block; rw [h.refs i _ (by omega)]; exact bd i j hj

theorem smallSaved (room : Room m sp) (saved : frameUnlink r k sp ret m)
    (eq : sameArea m m' 0x1200000 0x1600000) : frameUnlink r k sp ret m' := by
  unfold frameUnlink at *
  apply saved.move
  intro j hj
  simp only [List.length_cons,List.length_nil] at hj
  have := room.cell (8*j) (by omega)
  exact eq.load _ _ this.lo this.hi (by decide)

theorem calleeSmall (a : v.g 12 = reg (stage r k) 12) (b : v.g 13 = reg (stage r k) 13)
    (c : v.g 14 = reg (stage r k) 14) (d : v.g 15 = reg (stage r k) 15) :
    ∀ j, callee j → j ≠ 4 → j ∉ ([5,3] : List Gpr) → v.g j = reg (stage r k) j := by
  intro j cal ne bad
  rw [callee_saved_mem] at cal
  rcases cal with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | contradiction | exact False.elim (bad (by decide)) | exact a | exact b | exact c | exact d

theorem mutDone {u : Nat} {x : Word}
    (h : SyscallResult r k u root ret sp x (arena sp (cwdPart slot cwd)))
    (value : x.msb = true ∨ x = 0 ∧ post (r.state u).cpu.external) :
    Mutation r k root ret sp slot cwd post := by
  refine ⟨u,?_,mut_preserved (sp := sp) (s := slot) (cwd := cwd) h.flow,?_⟩
  · rw [h.rax]; exact h
  · rw [h.rax]; exact value

theorem mutDenied (d : Denied r k root ret sp) : Mutation r k root ret sp slot cwd post := by
  have h := d.result
  apply mutDone (x := eacces) (u := k+4)
  · exact ⟨h.dest,h.rsp,h.rax,h.callee,h.flow.allow (by intro x hx; contradiction)⟩
  · exact .inl (by decide)

theorem Mutation.preserves_confinedFds (h : Mutation r k root ret sp slot cwd post) :
    ∃ u, SyscallResult r k u root ret sp (reg (stage r u) 0) (MutMask sp slot cwd) ∧
      Preserved r k u := by
  obtain ⟨u,result,safe,_⟩ := h
  exact ⟨u,result,safe⟩

theorem unlinkReject (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot false v) (pc : v.pc = 0x20498f)
    (ptr : v.g 4 = down sp 24) (saved : frameUnlink r k sp ret v.ram)
    (r12 : v.g 12 = reg (stage r k) 12)
    (r13 : v.g 13 = reg (stage r k) 13)
    (r14 : v.g 14 = reg (stage r k) 14)
    (r15 : v.g 15 = reg (stage r k) 15)
    (x : Word) (ax : v.g 0 = x) (neg : x.msb = true) :
    Mutation r k root ret sp slot false (Unlinked (r.state k).cpu.external) := by
  obtain ⟨u,res,eq⟩ := unlinkFinish o room low s pc ptr saved (calleeSmall r12 r13 r14 r15)
  exact mutDone res (.inl (ax.symm ▸ neg))

theorem unlinkCommit (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot false v) (pc : v.pc = 0x204a9d)
    (ptr : v.g 4 = down sp 24) (saved : frameUnlink r k sp ret v.ram)
    (r12 : v.g 12 = reg (stage r k) 12)
    (r13 : v.g 13 = reg (stage r k) 13)
    (r14 : v.g 14 = reg (stage r k) 14)
    (r15 : v.g 15 = reg (stage r k) 15)
    (effect : ∀ t, Agrees v.ram t → (Unlinked (r.state k).cpu.external) t) :
    Mutation r k root ret sp slot false (Unlinked (r.state k).cpu.external) := by
  have s := s.next o i204a9d pc trivial
  have s := s.castReg 0 (0) (xorLow (v.g 0))
  have s := s.next o i204a9f rfl trivial
  obtain ⟨u,res,eq⟩ := unlinkFinish o room low s rfl ptr saved (calleeSmall r12 r13 r14 r15)
  exact mutDone res (.inr ⟨rfl,effect _ (fun x _ hx => eq x (by omega))⟩)

theorem chdirReject (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot true v) (pc : v.pc = 0x204d4f)
    (ptr : v.g 4 = down sp 24) (saved : frameChdir r k sp ret v.ram)
    (r12 : v.g 12 = reg (stage r k) 12)
    (r13 : v.g 13 = reg (stage r k) 13)
    (r14 : v.g 14 = reg (stage r k) 14)
    (r15 : v.g 15 = reg (stage r k) 15)
    (x : Word) (ax : v.g 0 = x) (neg : x.msb = true) :
    Mutation r k root ret sp slot true (ChangedDir (r.state k).cpu.external slot) := by
  obtain ⟨u,res,eq⟩ := chdirFinish o room low s pc ptr saved (calleeSmall r12 r13 r14 r15)
  exact mutDone res (.inl (ax.symm ▸ neg))

theorem chdirCommit (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot true v) (pc : v.pc = 0x204e6a)
    (ptr : v.g 4 = down sp 24) (saved : frameChdir r k sp ret v.ram)
    (r12 : v.g 12 = reg (stage r k) 12)
    (r13 : v.g 13 = reg (stage r k) 13)
    (r14 : v.g 14 = reg (stage r k) 14)
    (r15 : v.g 15 = reg (stage r k) 15)
    (effect : ∀ t, Agrees v.ram t → (ChangedDir (r.state k).cpu.external slot) t) :
    Mutation r k root ret sp slot true (ChangedDir (r.state k).cpu.external slot) := by
  have s := s.next o i204e6a pc trivial
  have s := s.castReg 0 (0) (xorLow (v.g 0))
  have s := s.next o i204e6c rfl trivial
  obtain ⟨u,res,eq⟩ := chdirFinish o room low s rfl ptr saved (calleeSmall r12 r13 r14 r15)
  exact mutDone res (.inr ⟨rfl,effect _ (fun x _ hx => eq x (by omega))⟩)

theorem rmdirReject (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot false v) (pc : v.pc = 0x2047ef)
    (ptr : v.g 4 = down sp 24) (saved : frameRmdir r k sp ret v.ram)
    (r12 : v.g 12 = reg (stage r k) 12)
    (r13 : v.g 13 = reg (stage r k) 13)
    (r14 : v.g 14 = reg (stage r k) 14)
    (r15 : v.g 15 = reg (stage r k) 15)
    (x : Word) (ax : v.g 0 = x) (neg : x.msb = true) :
    Mutation r k root ret sp slot false (RmdirPost r k root sp) := by
  obtain ⟨u,res,eq⟩ := rmdirFinish o room low s pc ptr saved (calleeSmall r12 r13 r14 r15)
  exact mutDone res (.inl (ax.symm ▸ neg))

theorem rmdirCommit (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot false v) (pc : v.pc = 0x2048e1)
    (ptr : v.g 4 = down sp 24) (saved : frameRmdir r k sp ret v.ram)
    (r12 : v.g 12 = reg (stage r k) 12)
    (r13 : v.g 13 = reg (stage r k) 13)
    (r14 : v.g 14 = reg (stage r k) 14)
    (r15 : v.g 15 = reg (stage r k) 15)
    (effect : ∀ t, Agrees v.ram t → (RmdirPost r k root sp) t) :
    Mutation r k root ret sp slot false (RmdirPost r k root sp) := by
  have s := s.next o i2048e1 pc trivial
  have s := s.castReg 0 (0) (xorLow (v.g 0))
  have s := s.next o i2048e3 rfl trivial
  obtain ⟨u,res,eq⟩ := rmdirFinish o room low s rfl ptr saved (calleeSmall r12 r13 r14 r15)
  exact mutDone res (.inr ⟨rfl,effect _ (fun x _ hx => eq x (by omega))⟩)

end RamfsMut
end JobChannel.HTTPS.Agent.Low
