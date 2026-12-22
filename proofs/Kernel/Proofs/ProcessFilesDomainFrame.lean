import Kernel.Proofs.ProcessBoundary
import Kernel.Proofs.ProcessFilesDomain
import Kernel.Proofs.ProcessFilesBirth
import Kernel.Proofs.ProcessFileRegularState

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Inode generation nameAt inode parent mode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n : Ram} {u : Inode} {a : List UInt8}

theorem Fields.symm {i : Nat} (f : Fields m n i) : Fields n m i :=
  fun c bits ok => (f c bits ok).symm

theorem Fields.dword (f : Fields m n u.val) (off : Nat) (bound : off ≤ 28) :
    ramReadU32 m (inode u + BitVec.ofNat 64 off) =
      ramReadU32 n (inode u + BitVec.ofNat 64 off) :=
  UInt32.toBitVec_inj.mp ((field32 m u off (by omega)).symm.trans
    ((f off 32 (by omega)).trans (field32 n u off (by omega))))

theorem Fields.gen (f : Fields m n u.val) : generation m u = generation n u := by
  rw [generation_read,generation_read,f.id]

theorem Fields.perm (f : Fields m n u.val) : mode m u = mode n u :=
  congrArg UInt32.toNat (f.dword 16 (by decide))

theorem Fields.parentEq (f : Fields m n u.val) : parent m u = parent n u :=
  congrArg UInt32.toNat (f.dword 24 (by decide))

theorem Fields.name (f : Fields m n u.val) (h : nameAt m u a) :
    nameAt n u a := by
  have same (j : Nat) (hj : j ≤ 60) :
      ramReadByte n (inode u + BitVec.ofNat 64 (40+j)) =
        ramReadByte m (inode u + BitVec.ofNat 64 (40+j)) := by
    have eq := f (40+j) 8 (by omega)
    have read (r : Ram) := storedByte_memLoad r (inodeAddr u.val + BitVec.ofNat 64 (40+j))
      (n := 8) 0 (by decide)
    have x := read m
    have y := read n
    rw [eq,BitVec.add_zero] at x
    rw [BitVec.add_zero] at y
    exact y.symm.trans x
  refine ⟨h.1,h.2.1,(same _ h.1).trans h.2.2.1,?_⟩
  intro j hj
  exact (same _ (Nat.le_trans (Nat.le_of_lt hj) h.1)).trans (h.2.2.2 j hj)

structure OldLink (m n : Ram) (u : Inode) : Prop where
  live : generation m u ≠ 0
  count : ramReadU32 m (inode u + 28) = ramReadU32 n (inode u + 28)
  up : parent m u = parent n u
  label : ∀ a, nameAt m u a ↔ nameAt n u a

theorem Domain.transport (h : Domain m) (root : inoParent n 0 = 0)
    (next : memLoad n 0x4292e0 64 ≠ 0)
    (old : ∀ u : Inode, u ≠ 0 → generation n u ≠ 0 → ramReadU32 n (inode u + 28) ≠ 0 →
      OldLink m n u) : Domain n := by
  refine ⟨⟨root,?_⟩,?_,?_,next⟩
  · intro v nr id count
    rw [← generation_read] at id
    have nz : ramReadU32 n (inode v + 28) ≠ 0 :=
      fun eq => count ((nlink_read n v).symm.trans (congrArg UInt32.toBitVec eq))
    have info := old v nr id nz
    have same : inoNlink m v.val = inoNlink n v.val :=
      (nlink_read m v).symm.trans ((congrArg UInt32.toBitVec info.count).trans (nlink_read n v))
    rw [← same] at count ⊢
    exact h.links.single v nr (by rw [← generation_read]; exact info.live) count
  · intro x y name nx ny gx gy lx ly up bx byName
    have p := old x nx gx (by rw [lx]; decide)
    have q := old y ny gy (by rw [ly]; decide)
    exact h.siblings x y name nx ny p.live q.live (p.count.trans lx) (q.count.trans ly)
      (p.up.trans (up.trans q.up.symm)) ((p.label _).mpr bx) ((q.label _).mpr byName)
  · intro v nr id count
    have info := old v nr id count
    obtain ⟨name,label⟩ := h.named v nr info.live (by rw [info.count]; exact count)
    exact ⟨name,(info.label _).mp label⟩

theorem Domain.keep (h : Domain m) (root : inoParent m 0 = inoParent n 0)
    (next : memLoad n 0x4292e0 64 = memLoad m 0x4292e0 64)
    (saved : ∀ u : Inode, generation n u ≠ 0 → Fields m n u.val) : Domain n := by
  refine h.transport (root.symm.trans h.links.root) (by rw [next]; exact h.next) ?_
  intro v _ live _
  have f := saved v live
  exact ⟨fun eq => live (f.gen.symm.trans eq), f.dword 28 (by decide), f.parentEq,
    fun _ => ⟨f.name,f.symm.name⟩⟩

theorem Domain.frame (h : Domain m) (fr : Frame FsRun.Metadata m n) : Domain n := by
  have table : Frame (Window 0x222ae0 0x206800) m n := by
    refine fr.mono fun p hp => .inr ?_
    unfold Window at hp
    omega
  have counter : Inside FsRun.Metadata 0x4292e0 8 := by
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    exact .inr ⟨by omega,by omega⟩
  exact h.keep (Fields.table table (i := 0) (by decide) 24 32 (by decide))
    (fr.load counter) (fun v _ => Fields.table table v.isLt)

theorem domainFramed : Regular.Framed Domain :=
  fun fr h => h.frame (fr.mono fun _ hp => FsRun.TableBytes.records (.inl hp))

variable [Kernel.Proofs.NetworkConfig]

theorem domainOfUsers {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} (all : Regular.AtUser Domain) : DomainAtCall w e sig b := by
  intro i j hb cov call
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  have cut := cov.mono (Nat.le_succ j)
  have user := call.1
  rw [sim.state cut] at user ⊢
  exact all hb (sim.covered.mp cut) user

end Kernel.Proofs.Direct.ProcessFiles
