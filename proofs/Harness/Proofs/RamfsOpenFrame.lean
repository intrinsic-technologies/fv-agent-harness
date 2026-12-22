import Harness.Proofs.RamfsFdScan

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

variable {slot : Fin 16} {m m' : Ram} {fd : Fin 32} {flags x : Word} {i : Fin 128}

def extraOpen (slot : Fin 16) (dst : Option (Fin 32)) (x : Word) :=
  (∃ i : Fin 128, 8 ≤ i.val ∧ OfileBytes i x) ∨
  ∃ f, dst = some f ∧ FdSlotBytes slot f x

abbrev Opening (r : KernelRun) (k l : Nat) (root sp : Word) (slot : Fin 16) :=
  Path r k l root sp (extraOpen slot none)

def cloexec (fl : Word) : BitVec 8 := (((fl.setWidth 32) >>> 19).setWidth 8) &&& 1

structure Obtained (r : KernelRun) (k : Nat) (root : Word) (i : Fin 128) : Prop where
  high : 8 ≤ i.val
  ran : ∃ a b, k ≤ a ∧ Allocation r a b root 0x203e75 ∧ FirstEmpty (r.state a).cpu.external i ∧
    reg (stage r b) 0 = num i.val ∧ lo (stage r a) 2 = lo (stage r k) 2 &&& 0x403 ∧
    fileKind (lo (stage r a) 7) ∧ (lo (stage r a) 6).toNat < 256

def OpenResult (r : KernelRun) (k l : Nat) (root ret sp : Word) (slot : Fin 16) :=
  ∃ dst, SyscallResult r k l root ret sp (reg (stage r l) 0) (arena sp (extraOpen slot dst)) ∧
    match dst with
    | none => (reg (stage r l) 0).msb = true
    | some fd => reg (stage r l) 0 = num fd.val ∧ FirstFd (r.state k).cpu.external slot fd ∧
        ∃ i : Fin 128, Obtained r k root i ∧ fdOfile (r.state l).cpu.external slot fd = i.val+1 ∧
          fdFlags (r.state l).cpu.external slot fd = cloexec (reg (stage r k) 2)

def OpenDone (r : KernelRun) (k : Nat) (root ret sp : Word) (slot : Fin 16) :=
  ∃ l, OpenResult r k l root ret sp slot

theorem openReject (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32) (s : Opening r k l root sp slot v)
    (pc : v.pc = 0x203efe) (ptr : v.g 4 = down sp 72)
    (saved : frameOpen r k sp ret v.ram) (x : Word) (ax : v.g 0 = x) (neg : x.msb = true) :
    OpenDone r k root ret sp slot := by
  obtain ⟨u,res,_⟩ := openFinish o room low s pc ptr saved (by
    intro j h ne bad; rw [callee_saved_mem] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | exact False.elim (bad (by decide)))
  refine ⟨u,none,?_,?_⟩
  · rw [res.rax]; exact res
  · change (reg (stage r u) 0).msb = true; rw [res.rax,ax]; exact neg

theorem widenOpen (s : Opening r k l root sp slot v) (fd : Fin 32) :
    Path r k l root sp (extraOpen slot (some fd)) v :=
  ⟨s.reach,s.model,s.flow.allow (by
    rintro x (h|h|h|⟨_,e,_⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · contradiction),s.map⟩

theorem writeFd (s : Path r k l root sp (extraOpen slot (some fd)) v)
    (room : Room (r.state k).cpu.external sp) (a : Word) (n : Nat)
    (lo : (fdAddr slot fd).toNat ≤ a.toNat) (hi : a.toNat+n ≤ (fdAddr slot fd).toNat+4) :
    WritableBytes v a n (locked (arena sp (extraOpen slot (some fd)))) := by
  have := fdAddr_bounds slot fd
  apply areaWrite (s.area room.tables (by omega) (by omega)) rfl
  intro j hj
  have := Pipes.small_add (a := a) (i := j) (by omega)
  exact .inr (.inr (.inr ⟨fd,rfl,by unfold FdSlotBytes RangeMask; omega⟩))

def handleWord (i : Fin 128) : BitVec 16 := ((((num i.val).setWidth 32 + 1).setWidth 64).setWidth 16)

theorem handleNat (i : Fin 128) : (handleWord i).toNat = i.val+1 := by
  have := i.isLt
  unfold handleWord
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.toNat_setWidth,num_val _ (by omega)]
  change (((i.val % 2^32 + 1) % 2^32) % 2^64) % 2^16 = _
  omega

theorem shiftFlag (x : Word) :
    (mergeGPR 8 (((((x.setWidth 32 >>> 19).setWidth 64).setWidth 8)) &&& (1#8))
      ((x.setWidth 32 >>> 19).setWidth 64)).setWidth 8 = cloexec x := by
  rw [setWidth_mergeGPR8]
  unfold cloexec
  have eq : ∀ b : U32, (b.setWidth 64).setWidth 8 = b.setWidth 8 := by
    intro b; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_setWidth]; omega
  rw [eq]; rfl

theorem openInstall (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32) (s : Opening r k l root sp slot v)
    (pc : v.pc = 0x203eac) (ptr : v.g 4 = down sp 72)
    (saved : frameOpen r k sp ret v.ram) (bp : v.g 5 = down sp 8)
    (bx : v.g 3 = reg (stage r k) 2) (proc : v.g 14 = Roles.procAddr slot)
    (first : FirstFd (r.state k).cpu.external slot fd)
    (numfd : memLoad v.ram (down sp 64) 64 = num fd.val)
    (got : Obtained r k root i) (ax : v.g 0 = num i.val) : OpenDone r k root ret sp slot := by
  let f := reg (stage r k) 2
  have s := widenOpen s fd
  have a := s.next o i203eac pc trivial
  have b := a.next o i203eae rfl (by
    change Readable _ (v.g 5 + (-num 56)) 8
    rw [bp,localDisp]; exact (a.room room).read 64 8 (by decide) (by decide))
  have b := b.castReg 1 (num fd.val) (by
    change memLoad v.ram (v.g 5 + (-num 56)) 64 = _
    rw [bp,localDisp]; exact numfd)
  have b := b.castReg 14 (Roles.procAddr slot) proc
  have b := b.castReg 3 f bx
  have adr := fdOffset slot fd
  have fl := flagsOffset slot fd
  have lim := fdAddr_bounds slot fd
  have ad : (fdFlagsAddr slot fd).toNat = (fdAddr slot fd).toNat+2 := by
    rw [fdFlagsAddr_eq]; exact Pipes.small_add (a := fdAddr slot fd) (i := 2) (by omega)
  have c := b.next o i203eb2 rfl (by
    change WritableBytes _ (Roles.procAddr slot + (num fd.val <<< 2) + 0x308) 2 _
    rw [adr]; exact writeFd b room _ _ (by omega) (by omega))
  let m1 := memStore v.ram (fdAddr slot fd) (handleWord i)
  have c := c.castRam m1 (by
    change memStore v.ram (Roles.procAddr slot + (num fd.val <<< 2) + 0x308)
      (((((v.g 0).setWidth 32)+1).setWidth 64).setWidth 16) = _
    rw [adr,ax]; rfl)
  have d := c.next o i203ebb rfl trivial
  have e := d.next o i203ebe rfl trivial
  have g := e.next o i203ec1 rfl (by
    change WritableBytes _ (Roles.procAddr slot + (num fd.val <<< 2) + 0x30a) 1 _
    rw [fl]; exact writeFd e room _ _ (by omega) (by omega))
  let m2 := memStore m1 (fdFlagsAddr slot fd) (cloexec f)
  have g := g.castRam m2 (congr (congrArg (memStore m1 (n := 8)) fl) (shiftFlag f))
  have h := g.next o i203ec9 rfl trivial
  have z := h.next o i203ecc rfl trivial
  unfold frameOpen at saved
  have fr := saved.fs (s.room room) (by simp) (p := fdAddr slot fd) (b := handleWord i) (by omega)
  have fr' := fr.fs (c.room room) (by simp) (p := fdFlagsAddr slot fd) (b := cloexec f) (by omega)
  obtain ⟨u,abi,eq⟩ := openFinish o room low z rfl ptr fr' (by
    intro j h ne bad; rw [callee_saved_mem] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | exact False.elim (bad (by decide)))
  have val : reg (stage r u) 0 = num fd.val := abi.rax
  have eq' : sameArea m2 (r.state u).cpu.external 0x20d000 0x629980 := fun x _ hi => eq x (by omega)
  have fdEq := eq'.readFd (by decide) (by decide) (by decide) slot fd
  refine ⟨u,some fd,?_,val,first,i,got,fdEq.1.trans ?_,fdEq.2.trans ?_⟩
  · rw [abi.rax]; exact abi
  · unfold fdOfile m2 m1
    rw [awayLoad (by omega) (by omega) (.inl (by omega)),memLoad_memStore _ _ (by decide) (by decide)]
    exact handleNat i
  · exact memLoad_memStore _ _ (by decide) (by decide) _

structure OpenSafe (r : KernelRun) (k l : Nat) (slot : Fin 16) : Prop extends Silent r k l where
  occupied : ∀ s j, s ≠ slot ∨ fdOfile (r.state k).cpu.external s j ≠ 0 →
    fdOfile (r.state l).cpu.external s j = fdOfile (r.state k).cpu.external s j ∧
    fdFlags (r.state l).cpu.external s j = fdFlags (r.state k).cpu.external s j
  ends : ∀ i : Fin 128, i.val < 8 → ∀ j, k ≤ j → j < l →
    ∀ x, OfileBytes i x → (r.state (j+1)).cpu.external[x]? = (r.state j).cpu.external[x]?
  confined : ConfinedFds (r.state k).cpu.external → ConfinedFds (r.state l).cpu.external

theorem sysOpen_preserves_confinedFds (res : OpenResult r k l root ret sp slot) :
    OpenSafe r k l slot := by
  obtain ⟨dst,abi,out⟩ := res
  have off : ∀ x, authority x ∨ pipeTable x → ¬ arena sp (extraOpen slot dst) x := by
    rintro x h h'
    have inside : x.toNat < 0x222ae0 := by
      rcases h with ⟨s,_,hi⟩|⟨_,hi⟩
      · have := Dispatch.procAddr_val s; have := s.isLt; omega
      · exact hi
    rcases h' with ⟨a,_⟩|⟨a,_⟩|⟨i,_,b⟩|⟨f,_,b⟩
    · omega
    · omega
    · have := ofileAddr_bounds i
      unfold OfileBytes RangeMask at b
      rcases h with ⟨s,_,hi⟩|⟨lo,_⟩
      · have := Dispatch.procAddr_val s; have := s.isLt; omega
      · omega
    · have := procFdBytes_bounds _ (fdSlotBytes_toProcFd _ _ b)
      rcases h with ⟨s,a,hi⟩|⟨lo,_⟩
      · have := Dispatch.procAddr_val s; omega
      · have := slot.isLt; omega
  have kept (s : Fin 16) (j : Fin 32) (ne : dst ≠ some j ∨ s ≠ slot) :
      fdOfile (r.state l).cpu.external s j = fdOfile (r.state k).cpu.external s j ∧
      fdFlags (r.state l).cpu.external s j = fdFlags (r.state k).cpu.external s j := by
    apply fdReadPreserved_of_flow abi.flow
    intro b hb mask
    have := fdAddr_bounds s j; have := Pipes.small_add (a := fdAddr s j) (i := b) (by omega)
    rcases mask with ⟨a,_⟩|⟨a,_⟩|⟨i,_,z⟩|⟨f,eq,z⟩
    · omega
    · omega
    · have := ofileAddr_bounds i; unfold OfileBytes RangeMask at z; omega
    · have nf : s ≠ slot ∨ j ≠ f := ne.elim (fun h => .inr (fun e => h (e.symm ▸ eq))) Or.inl
      have := fdAddr_disjoint nf; unfold FdSlotBytes RangeMask at z; omega
  refine ⟨silent abi.flow off,?_,?_,?_⟩
  · intro s j h; apply kept
    by_cases e : s = slot
    · subst s; left; intro same; subst dst; exact h.resolve_left (by simp) out.2.1.1
    · exact .inr e
  · intro i hi j a b x hx
    have := ofileAddr_bounds i; unfold OfileBytes RangeMask at hx
    apply abi.flow.tick _ a b _ (by omega)
    rintro (⟨l,_⟩|⟨l,_⟩|⟨i',hi',z⟩|⟨f,_,z⟩)
    · omega
    · omega
    · have ne : i ≠ i' := by intro eq; subst i'; omega
      have := ofileAddr_disjoint ne; unfold OfileBytes RangeMask at z; omega
    · have := fdAddr_bounds slot f; unfold FdSlotBytes RangeMask at z; omega
  · intro cf s j d wr val
    by_cases e : dst = some j ∧ s = slot
    · obtain ⟨rfl,rfl⟩ := e
      obtain ⟨_,_,i,h,num,_⟩ := out
      have := h.high; have := (Pipes.object d wr).isLt
      omega
    have h := kept s j (Classical.or_iff_not_imp_left.mpr (by intro x y; exact e ⟨Classical.byContradiction x,y⟩))
    rw [h.1] at val; rw [h.2]; exact cf s j d wr val

end RamfsMut
end JobChannel.HTTPS.Agent.Low
