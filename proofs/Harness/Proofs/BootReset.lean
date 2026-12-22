import Harness.Proofs.FamilyChoice
import Harness.Proofs.BootResetCore

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

noncomputable section

namespace JobChannel.HTTPS.Agent.Release

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Low Low.Loop Low.Channel
open Low.Sched (M D R)
open Low.Direct (Flow StackPart Protected)

variable {r : KernelRun} {k l depth : Nat} {root ret sp : Word} {s : Fin 16}

open Kernel.Spec.Elf
open Low.ElfExec (Point commitFrame Committed ResetArgs Prologue)

namespace BootReset
theorem canonical {m : Ram} (loaded : Image m) : LowSpan m 0x20c040 512 := by
  refine ⟨by decide,by decide,?_⟩
  intro j hj
  let ph := parsePhdr large.kernelBytes 1
  let v := baByte large.kernelBytes (ph.pOffset + (64+j))
  have byte : ElfReadOnlyByte large.kernelBytes (0x20c040 + num j) v := by
    refine ⟨1,64+j,?_,?_,?_,rfl⟩
    · simp only [ElfReadOnlyLoad,kernelHeaders.count,kernelHeaders.ro]
      decide
    · rw [kernelHeaders.ro]
      change _ < 0x578
      omega
    · rw [kernelHeaders.ro]
      apply BitVec.eq_of_toNat_eq
      have addr : ((0x20c040 : Word) + num j).toNat = 0x20c040+j :=
        Pipes.small_add (a := 0x20c040) (by change 0x20c040+j < 0x1600000; omega)
      rw [addr,BitVec.toNat_ofNat]
      change 0x20c040+j = (0x20c000 + (64+j)) % 2^64
      omega
  rw [loaded _ _ byte]
  rfl

theorem inactive (o : Ordinary r) (h : Reached r k root 0x2017b4)
    (bx : R r k 3 = Roles.procAddr s) (room : Space (M r k) (R r k 4) 3)
    (src : Backed (M r k) (R r k 15) 8) (saved : Backed (M r k) (R r k 5-48) 8)
    (live : LiveTables (M r k)) (idle : currentWord (M r k) ≠ slotWord s)
    (bp : R r k 5 = R r k 4 + 64) (limit : (R r k 4).toNat + 24 ≤ 0x1600000) :
    ∃ l, Reached r l root 0x20185a ∧ R r l 4 = R r k 4 ∧ R r l 3 = Roles.procAddr s ∧
      R r l 15 = R r k 15 ∧
      Sched.Trail r k l (fun y => Sched.localStack (R r k 4) y ∨ ElfExec.resetChanges s y) ∧
      D r l (Sched.field s 648) 64 = D r k (R r k 15) 64 ∧
      D r l (Sched.field s 672) 64 = D r k (R r k 5-48) 64 := by
  letI := binding r k
  have lo := room.fst.lo
  have hi := room.fst.hi
  rw [BitVec.toNat_sub,show (8 : Word).toNat = 8 from rfl] at lo hi
  have addr : (R r k 5-48).toNat = (R r k 4).toNat + 16 := by
    rw [bp,BitVec.sub_eq_add_neg,BitVec.add_assoc,show (64 : Word) + -48 = 16 from rfl]
    exact Pipes.small_add (i := 16) (by omega)
  exact procResetRun o h rfl rfl bx rfl room src saved live (canonical (image o.booted.confinement r k h.covered))
    (by omega) (by omega) (by omega) (fun eq => False.elim (idle eq))

theorem current {base : Word} (tr : Sched.Trail r k l (ElfExec.commitChanges s base)) :
    currentWord (M r l) = currentWord (M r k) := by
  apply tr.read 0x20d1f0 32 (by decide)
  intro y hit
  change 0x20d1f0 ≤ y ∧ y < 0x20d1f0 + 4 at hit
  have layout := ElfExec.layoutData s
  unfold ElfExec.commitChanges ElfExec.loadChanges Sched.localStack ElfExec.pageChanges
    ElfExec.leaves ElfExec.userBytes ElfExec.resetChanges ElfExec.procBytes Sched.area
  omega

def Frame (r : KernelRun) (k : Nat) (root : Word) (s : Fin 16) : Prop :=
  ∀ {j}, Point (commitFrame r k root s) j 0x2017b4 →
    LiveTables (M r j) ∧ R r j 5 = R r (k+8) 5

theorem bootReset (o : Ordinary r) (pro : Prologue r k root ret 0x2016e1 24)
    (idle : currentWord (M r k) ≠ slotWord s) (frame : Frame r k root s)
    (a : Point (commitFrame r k root s) l 0x2017b4) (g : ResetArgs (commitFrame r k root s) l) :
    ∃ j, Point (commitFrame r k root s) j 0x20185a := by
  obtain ⟨di,room,info,slot,le⟩ := g
  obtain ⟨live,base⟩ := frame a
  have tr : Sched.Trail r k l (ElfExec.commitChanges s (R r k 4)) :=
    (ElfExec.trailOfFlow pro.flow (fun _ hit => Or.inl (Or.inl hit))).trans
      (a.trail.widen (ElfExec.widenStack .commit s (R r k 2) pro.le))
  have inactiveSlot : currentWord (M r l) ≠ slotWord s := by rw [current tr]; exact idle
  have ptr : R r l 4 = R r k 4 - 48 - 24 := a.ptr.trans pro.ptr
  have bp : R r l 5 = R r l 4 + 64 := by
    rw [base,pro.base,ptr,BitVec.sub_eq_add_neg _ 24,BitVec.add_assoc]; rfl
  have limit : (R r l 4).toNat + 24 ≤ 0x1600000 := by
    have lo := pro.words.first.lo
    have hi := pro.words.first.hi
    rw [ptr,BitVec.toNat_sub,show (24 : Word).toNat = 24 from rfl]
    omega
  obtain ⟨j,d,p,_,_,w,_,_⟩ := inactive (s := s) o a.dest di room info slot live inactiveSlot bp limit
  refine ⟨j,d,a.trail.trans (w.widen ?_),p.trans a.ptr, (by intro eq; cases eq),by intro eq; cases eq⟩
  rintro y (st|hit)
  · exact .inl (.inl ⟨st.1,Nat.lt_of_lt_of_le st.2 le⟩)
  · exact .inr (.inl hit)

end BootReset

open Low.ElfExec
theorem boot_image_commit {file : FileData} (o : Ordinary r) (unmap : UnmapAllCb r root)
    (cb : RamfsReadCb r (afterUnmap (M r k) root s) depth file)
    (maps : UserMapPageCb r (afterUnmap (M r k) root s))
    (idle : currentWord (M r k) ≠ slotWord s) (frame : BootReset.Frame r k root s)
    (a : Entering r k root 0x2016d0 ret 11) (di : R r k 7 = Roles.procAddr s)
    (g : ElfExec.CommitAccess (commitFrame r k root s) depth file) :
    ∃ l, Committed r k l root ret s := by
  have pro : Prologue r k root ret 0x2016e1 24 :=
    enterSix o ⟨a.dest,a.stack.limit (by decide),a.low⟩ 0x18
      b2016d0 b2016d1 b2016d4 b2016d6 b2016d8 b2016da b2016dc b2016dd
  obtain ⟨_,start⟩ := enterCommit o unmap a di pro
  refine commitBody_with (z := ∃ l, Committed r k l root ret s) o cb maps
    (fun a => BootReset.bootReset o pro idle frame a) g ?_ start
  intro j h
  have tr : Sched.Trail r (k+8) j (Phase.commit.mask (bodyScope (R r k 4) (R r k 2) s)) := h.trail
  have out : Unwound r k j (j+8) (afterUnmap (M r k) root s) ret (R r j 0) :=
    leaveSix o h.dest 0x18 (h.ptr.trans pro.ptr)
      (savedFrame tr (by intro eq; cases eq) pro.words) a.low
      b201872 b201876 b201877 b201879 b20187b b20187d b20187f b201880
  have all : Sched.Trail r k (j+8) (commitChanges s (R r k 4)) :=
    ((trailOfFlow pro.flow (A := commitChanges s (R r k 4)) fun _ hit => .inl (.inl hit)).trans
      (tr.widen (widenStack .commit s (R r k 2) pro.le))).trans (trailStill out.steps)
  have lim : (R r k 4).toNat + 8 ≤ 0x1600000 := a.stack.words.first.hi
  exact ⟨_,⟨out.dest,out.ptr,out.saved,all⟩,commitTrail_preserves_tables all (by omega)⟩

end JobChannel.HTTPS.Agent.Release
