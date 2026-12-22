import Kernel.Proofs.ProcessSetupExitSpec
import Kernel.Proofs.ProcessFilesRelease
import Kernel.Proofs.ProcessRunCleanup

namespace Kernel.Proofs.Direct.ProcessSetup
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open Kernel.Proofs.Direct.ProcessFiles (Initial Fields size_read)
open SlotModel.FsRecovery.Close
open Direct.FsRecovery.Inode (Stack saved saved_frame Effects)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {m n : Ram} {words q k nk : Nat} {s bp bx r14 ksz : Addr}
  {i : Fin 16} {d : Fin 32} {j : Fin 128} {execOnly : Bool}

namespace Exit

def Retained (p : Addr) : Prop :=
  0x222ae0 ≤ p.toNat ∧ p.toNat < 0x4292e8 ∧
    ∀ q : Nat, q < 256 → ¬ Window (q * 8296 + 0x222b00) 4 p

theorem fields (fr : Frame Retained m n) (hi : q < 256) : Fields m n q := by
  intro c bits fit
  symm
  apply fr.load
  unfold Inside
  rw [fieldAddr_toNat hi (by omega),inodeAddr_toNat hi]
  refine ⟨by omega,by omega,?_⟩
  intro p lo up
  refine ⟨by omega,by omega,?_⟩
  intro r hr
  unfold Window
  omega

theorem initial (fr : Frame Retained m n) (h : Initial m) : Initial n := by
  obtain ⟨len,r,installed,origin⟩ := h.origin
  have root := fields fr (q := 0) (by decide)
  have work := fields fr (q := 3) (by decide)
  refine ⟨(work 24 32 (by decide)).symm.trans h.workParent,
    (work 40 40 (by decide)).symm.trans h.workName,
    fun _ lo hi => (fields fr hi).id.symm.trans (h.free _ lo hi),?_,
    (root 16 64 (by decide)).symm.trans h.rootModeUid,
    (work 16 64 (by decide)).symm.trans h.workModeUid,?_,len,r,installed,
    origin.trans (fr.mono fun _ hp => ⟨hp.1.1,hp.1.2.1,hp.2⟩)⟩
  · intro v hv
    refine Eq.trans ?_ (h.empty v hv)
    rw [size_read,size_read]
    exact congrArg BitVec.toNat ((fields fr v.isLt) 8 64 (by decide)).symm
  refine (fr.load (n := 64) ?_).trans h.next
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  simp only [BitVec.reduceToNat] at lo hi
  refine ⟨by omega,by omega,?_⟩
  intro v hv
  unfold Window
  omega

def LinkedInodes (m : Ram) : Prop :=
  ∀ q, q < 256 → q ≠ 0 → inoId m q ≠ 0 → inoNlink m q ≠ 0

theorem linked (h : Initial m) (work : FsRun.WorkDir m) (sec : SecretInv nk ksz m) :
    LinkedInodes m := by
  intro v hv nz used
  have low : v < 4 := Nat.lt_of_not_ge fun lo => used (h.free v lo hv)
  rcases (show v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl
  · rw [sec.dir_nlink]; decide
  · rw [sec.key_nlink]; decide
  rw [work.nlink]; decide

theorem LinkedInodes.frame (h : LinkedInodes m) (fr : Frame Retained m n) : LinkedInodes n := by
  intro v hi nz
  rw [← (fields fr hi).id,← (fields fr hi).links]
  exact h v hi nz

theorem off {a len : Nat} (h : RamWriteFrame m n [⟨a,len⟩])
    (sep : a + len ≤ 0x222ae0 ∨ 0x4292e8 ≤ a) : Frame Retained m n := by
  rintro p ⟨lo,hi,_⟩
  apply h.outside
  simp only [outside_cons,outside_nil]
  omega

theorem save (st : Stack s) (m : Ram) (bp : Addr) : Frame Retained m (saved m s bp) := by
  have := st.prev
  unfold Stack at st
  exact off (saved_frame st m bp) (.inr (by omega))

theorem release (h : LinkedInodes m) (e : Effects words q m s bp n) (hi : q < 256)
    (st : Stack s) : Frame Retained m n := by
  have f := save st m bp
  have same := e.intact fun ready =>
    (h.frame f) _ hi ready.1 ready.2.1 ready.2.2.1
  rw [same]
  exact f

theorem inodeEntryFrame (hi : q < 256) (st : Room s 16) (m : Ram) :
    Frame Retained m (inodeEntry m s q) := by
  have loc := refsOffset hi
  rw [inodeAddr_toNat hi] at loc
  have fr : RamWriteFrame m (decInode m q) [⟨(inodeRefs q).toNat,4⟩] :=
    store_frame _ _ _ (by omega)
  refine Frame.trans ?_ (save (st.inode (by decide)) (decInode m q) 0x202274)
  intro p hp
  have except := hp.2.2 q hi
  apply fr.outside
  simp only [outside_cons,outside_nil]
  unfold Window at except
  omega

theorem released {v o : BitVec 32} (h : LinkedInodes m) (eff : Released m s bp v o words n)
    (st : Room s 16) : Frame Retained m n := by
  cases eff with
  | pipe offset kind valid eq =>
    rw [eq]
    have f := pipe_frame m valid (off := offset) (by rcases kind with h | h <;> omega)
    unfold pipeWrites at f
    exact off f (.inl (by omega))
  | inode _ hi _ eff =>
    have fr := inodeEntryFrame hi st m
    exact fr.trans (release (h.frame fr) eff hi ((Room.next (n := 8) st).inode (by decide)))

theorem put (h : LinkedInodes m) (eff : PutEffect m s bp bx j words n) (st : Room s 40) :
    Frame Retained m n := by
  have dec : Frame Retained m (decremented m j) := by
    have := fileField_toNat (i := j.val) (off := 0) (by omega)
    exact off (dec_frame m j) (.inl (by omega))
  cases eff with
  | shared _ _ eq => rw [eq]; exact dec
  | last _ mid rel eq =>
    rw [eq]
    have saves : Frame Retained (decremented m j) (pushed m s bp bx j) := by
      have := st.three (by decide)
      apply off (save3_frame st (by decide) _ _ _ _)
      unfold Room at st
      omega
    have := fileField_toNat (i := j.val) (off := 4) (by omega)
    have pre := dec.trans saves
    exact (pre.trans (released (h.frame pre) rel st.after3)).trans
      (off (untag_frame mid j) (.inl (by omega)))

theorem cell (h : LinkedInodes m) (eff : CellEffect m execOnly s bp i d words n)
    (st : Room s 48) : Frame Retained m n := by
  have clearFrame : Frame Retained m (clear m i d) :=
    (clear_table m i d).mono fun _ hp => .inr (by have := hp.1; omega)
  cases eff with
  | kept _ => exact .refl _
  | empty _ _ => exact clearFrame
  | put _ _ effect =>
    have fr := clearFrame.trans (save (st.inode (by decide)) _ (backPc execOnly))
    exact fr.trans (put (h.frame fr) effect (Room.next (n := 40) st))

theorem sweep (h : LinkedInodes m) (eff : Sweep m execOnly s bp i words k n)
    (st : Room s 48) : Frame Retained m n := by
  induction eff with
  | zero => exact .refl _
  | step _ _ effect ih => exact ih.trans (cell (h.frame ih) effect st)

theorem result (h : LinkedInodes m) (eff : Result m execOnly s bp r14 bx i words n)
    (st : Room s 72) : Frame Retained m n := by
  have fr : Frame Retained m (save3 m s bp r14 bx) :=
    (saved_three_low st m bp r14 bx).mono fun _ hp => by have := hp.2.1; omega
  exact fr.trans (sweep (h.frame fr) eff.sweep st.loop)

end Exit

end Kernel.Proofs.Direct.ProcessSetup
