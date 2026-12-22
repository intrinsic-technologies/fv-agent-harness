import Kernel.Proofs.ProcessFileRegularCountFrame
import Kernel.Proofs.ProcessFilesForkTail
import Kernel.Proofs.FsRecoveryForkEndpoints
import Kernel.Proofs.FamilyForkSuccessTables
import Kernel.Proofs.FsRecoveryClear

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open Kernel.Spec.Guarantees
open ProcessView.Files (Description Inode)
open SlotModel.ProcessRun (cwd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem child {m r : Ram} {p c : Fin 16}
    (old : account m) (parent : active m p) (free : ¬ active m c)
    (now : active r c) (copy : cwd r c = cwd m p)
    (peers : ∀ i, i ≠ c → (active r i ↔ active m i) ∧ cwd r i = cwd m i)
    (rows : ∀ u, desc r u = desc m u)
    (ids : ∀ j, j < 256 → inoId r j = inoId m j)
    (refs : ∀ u : Inode, inoRefs r u.val = inoRefs m u.val +
      (if u.val = (cwd m p).toNat then 1 else 0)) : account r := by
  have delta (u : Inode) : count r u = count m u +
      (if u.val = (cwd m p).toNat then 1 else 0) := by
    have step := exchange (dir m u) (dir r u) c (by
      intro i ne
      obtain ⟨live,same⟩ := peers i ne
      unfold active at live
      simp only [dir,live,same])
    have before : dir m u c = 0 := by
      unfold dir
      exact ite_eq_right (fun h => free h.1)
    have after : dir r u c = if u.val = (cwd m p).toNat then 1 else 0 := by
      unfold active at now
      simp only [dir,now,true_and,copy,show (cwd m p).toNat = u.val ↔
        u.val = (cwd m p).toNat from eq_comm]
    rw [before,after,Nat.add_zero] at step
    unfold count
    rw [rows u,step,Nat.add_assoc]
  refine acquire old (cwd m p).toNat ids ?_ ?_ ?_
  · intro u hi eq
    apply (old.2 u hi).2
    have has : dir m u p = 1 := by
      unfold dir
      exact ite_eq_left ⟨parent,eq.symm⟩
    have pos := member (dir m u) p 16 p.isLt (Nat.le_refl _)
    rw [has] at pos
    exact Nat.le_trans pos (Nat.le_add_left _ _)
  · intro u _ eq
    rw [refs u,delta u,ite_eq_left eq,ite_eq_left eq]
    exact ⟨rfl,rfl⟩
  · intro u _ ne
    rw [refs u,delta u,ite_eq_right ne,ite_eq_right ne]
    exact ⟨BitVec.add_zero _,Nat.add_zero _⟩

open SlotModel.ProcessRun (contextRam filesRam tailRam cwdKeep cwdKeep_frame context_frame
  outsideContext context_cwd contextRuntime contextPresent cwdRuntime cwd_words
  files_bound files_fds published_frame publish_word tail_cwd tail_other openRefs_addr)
open SlotModel.FsRecovery.Close (ObjectArea same_file)
open Direct.FsRecovery.Fork (output output_files output_frame)

variable {w : InitialWorld} {m : Ram} {p c : Fin 16}

private theorem tailRows (rt : FsRun.RuntimeTables w m) (pr : Direct.Present m)
    (diff : p ≠ c) (small : (cwd m p).toNat < 256) (bound : Direct.FsRecovery.Bounded m p)
    (empty : ∀ f, (ramReadU16 m (Transport.fdAddr FsRun.lm c f)).toNat = 0)
    (bp : Addr) : ∀ u, desc (tailRam m bp p c) u = desc m u := by
  have hi : (cwd (contextRam m p c) p).toNat < 256 := by rw [context_cwd]; exact small
  have rtC := contextRuntime (i := p) (c := c) rt
  have bal := (cwdRuntime (c := c) rtC (contextPresent pr) hi).1.balanced
  have before : Frame ObjectArea m (filesRam m p c) := by
    refine Frame.trans (m' := contextRam m p c) ((context_frame m p c).mono ?_)
      ((cwdKeep_frame (c := c) hi).mono ?_)
    · intro q h
      unfold ObjectArea at h
      unfold outsideContext Window
      constructor <;> omega
    intro q h
    unfold ObjectArea at h
    unfold cwdKeep Window
    refine ⟨?_,?_,?_⟩ <;> omega
  have after : Frame ObjectArea (output (filesRam m p c) bp p c) (tailRam m bp p c) := by
    apply (published_frame _ c).mono
    intro q h
    unfold ObjectArea at h
    unfold Window
    omega
  have vacant (f : Fin 32) :
      (ramReadU16 (filesRam m p c) (Transport.fdAddr FsRun.lm c f)).toNat = 0 := by
    have same := SlotModel.ProcessRun.same_entry (files_fds c c small) f
    rw [← Direct.FsRecovery.entry_number,same,Direct.FsRecovery.entry_number]
    exact empty f
  apply sameDescriptions
  intro k
  have act := output_files diff (files_bound c small bound) vacant bal bp k
  rw [same_file before k] at act
  rw [same_file after k]
  exact act

private theorem tailNumbers (diff : p ≠ c) (small : (cwd m p).toNat < 256)
    (bound : Direct.FsRecovery.Bounded m p) (bp : Addr) :
    (∀ j, j < 256 → inoId (tailRam m bp p c) j = inoId m j) ∧
    (∀ u : Inode, inoRefs (tailRam m bp p c) u.val = inoRefs m u.val +
      (if u.val = (cwd m p).toNat then 1 else 0)) := by
  have hi : (cwd (contextRam m p c) p).toNat < 256 := by rw [context_cwd]; exact small
  have pre : Frame (Window 0x222ae0 0x206800) m (contextRam m p c) := by
    refine (context_frame m p c).mono ?_
    intro q h
    unfold Window at h
    unfold outsideContext Window
    constructor <;> omega
  have post : Frame (Window 0x222ae0 0x206800) (filesRam m p c) (tailRam m bp p c) := by
    refine Frame.trans ((output_frame diff (files_bound c small bound) bp).mono ?_)
      ((published_frame _ c).mono ?_)
    · intro q h
      unfold Window at h
      exact ⟨Direct.FsRecovery.fixed_high c (by omega),.inl (by omega)⟩
    intro q h
    unfold Window at *
    omega
  have edit : Frame (cwdKeep m p c) (contextRam m p c) (filesRam m p c) := by
    apply (cwdKeep_frame (c := c) hi).mono
    intro q h
    unfold cwdKeep
    rw [context_cwd]
    exact h
  constructor
  · intro j hj
    have span : Inside (Window 0x222ae0 0x206800) (inodeAddr j) 8 := by
      unfold Inside Window
      rw [inodeAddr_toNat hj]
      exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩
    unfold inoId
    rw [post.load (n := 64) span,← pre.load (n := 64) span]
    apply edit.load
    unfold Inside
    rw [inodeAddr_toNat hj]
    refine ⟨by omega,by omega,?_⟩
    intro q lo upper
    unfold cwdKeep Window
    by_cases eq : j ≤ (cwd m p).toNat <;> refine ⟨?_,?_,?_⟩ <;> omega
  intro u
  have addr : (inodeAddr u.val + 32).toNat = (inodeAddr u.val).toNat + 32 :=
    fieldAddr_toNat u.isLt (c := 32) (by decide)
  have base := inodeAddr_toNat u.isLt
  have span : Inside (Window 0x222ae0 0x206800) (inodeAddr u.val + 32) 4 := by
    unfold Inside Window
    exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩
  unfold inoRefs
  rw [post.load (n := 32) span,← pre.load (n := 32) span]
  by_cases eq : u.val = (cwd m p).toNat
  · rw [ite_eq_left eq]
    have step := (cwd_words c hi).2
    have a : KernelObjects.Proc.inodeRefs (cwd (contextRam m p c) p) = inodeAddr u.val + 32 := by
      apply BitVec.eq_of_toNat_eq
      rw [openRefs_addr hi,context_cwd,← eq,addr]
    rw [a] at step
    exact step
  rw [ite_eq_right eq]
  refine Eq.trans ?_ (BitVec.add_zero (memLoad (contextRam m p c) (inodeAddr u.val + 32) 32)).symm
  apply edit.load
  unfold Inside
  refine ⟨by omega,by omega,?_⟩
  intro q lo upper
  unfold cwdKeep Window
  by_cases lt : u.val < (cwd m p).toNat <;> refine ⟨?_,?_,?_⟩ <;> omega

theorem forkTail (rt : FsRun.RuntimeTables w m) (pr : Direct.Present m)
    (diff : p ≠ c) (small : (cwd m p).toNat < 256) (bound : Direct.FsRecovery.Bounded m p)
    (empty : ∀ f, (ramReadU16 m (Transport.fdAddr FsRun.lm c f)).toNat = 0)
    (parent : active m p) (free : ¬ active m c) (bp : Addr) (old : account m) :
    account (tailRam m bp p c) := by
  obtain ⟨ids,refs⟩ := tailNumbers diff small bound bp
  refine child old parent free (.inl (publish_word c _)) ?_ ?_
    (tailRows rt pr diff small bound empty bp) ids refs
  · rw [tail_cwd diff small bound,ite_eq_left rfl]
  intro i ne
  have peer : SlotModel.Schedule.stateWord (tailRam m bp p c) i =
      SlotModel.Schedule.stateWord m i := by
    apply (tail_other diff small bound bp i ne).load
    unfold Inside Window
    rw [Direct.ProcessRun.field_nat i (by decide)]
    exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩
  unfold active
  rw [peer,tail_cwd diff small bound,ite_eq_right ne]
  exact ⟨Iff.rfl,rfl⟩

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
