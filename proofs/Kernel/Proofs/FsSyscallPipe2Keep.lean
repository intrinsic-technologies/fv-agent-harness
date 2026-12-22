import Kernel.Proofs.FsSyscallPipe2Seg
import Kernel.Proofs.FsSyscallPipe2Runtime
import Kernel.Proofs.FsSyscallPipe2CopyAt

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def Pipe2Keep (i : Fin 16) (q : Addr) : Prop := Inputs q ∧ BodyKeep q ∧ ¬ CallerPrivate i q

variable {i : Fin 16} {q : Addr} {m m0 a : Ram}

theorem Pipe2Keep.bounds (h : Pipe2Keep i q) :
    q.toNat < 0x211d60 ∨ (0x62a9d8 ≤ q.toNat ∧ q.toNat < 0x62a9ec) ∨
      (0x123ff48 ≤ q.toNat ∧ q.toNat < 0x123ff50) ∨ (0x1a00000 ≤ q.toNat ∧ q.toNat < 0x21a00000) := by
  rcases h.2.1 with h | h | h | h
  · omega
  · omega
  · unfold BootPT.area at h
    omega
  · omega

theorem Pipe2Keep.outside (h : Pipe2Keep i q) :
    ¬ Window (0x20d210 + 912*i.val + 768) 136 q := h.2.2

theorem keep_stack (m : Ram) (s : Addr) {k : Nat} (v : BitVec k) (lo : 0x1000000 ≤ s.toNat)
    (hi : s.toNat + k/8 ≤ 0x123ff48) : Frame (Pipe2Keep i) m (memStore m s v) :=
  Frame.afterWrite _ _ _ (.refl _) (by omega) fun p hp l u => by
    have := hp.bounds
    omega

theorem keep_installed {f0 f1 : Nat} (A0 A1 : BitVec 16) (F0 F1 : BitVec 8) (hf0 : f0 < 32)
    (hf1 : f1 < 32) : Frame (Pipe2Keep i) a (SlotModel.FsRun.Pipe2.installed a i f0 f1 A0 A1 F0 F1) := by
  have s0 := SlotModel.FsRun.Fcntl.slot_nat i (SlotModel.FsRun.Pipe2.fd_small hf0)
  have s1 := SlotModel.FsRun.Fcntl.slot_nat i (SlotModel.FsRun.Pipe2.fd_small hf1)
  have g0 := SlotModel.FsRun.Fcntl.flag_nat i (SlotModel.FsRun.Pipe2.fd_small hf0)
  have g1 := SlotModel.FsRun.Fcntl.flag_nat i (SlotModel.FsRun.Pipe2.fd_small hf1)
  rw [SlotModel.FsRun.Pipe2.ofNat64 hf0] at s0
  rw [SlotModel.FsRun.Pipe2.ofNat64 hf1] at s1
  have hi := i.isLt
  unfold SlotModel.FsRun.Pipe2.installed
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _
    (Frame.afterWrite _ _ _ (.refl _) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_
  all_goals first
    | (intro p hp l u; have := hp.outside; unfold Window at this; omega)
    | omega

theorem keep_alloc {q j1 j2 : Nat} (hq : q < 16) (h1 : j1 < 128) (h2 : j2 < 128) :
    Frame (Pipe2Keep i) m0 (SlotModel.FsRun.Pipe2.allocRam m0 q j1 j2) := by
  have f0 : Frame (Pipe2Keep i) m0 (SlotModel.FsRun.Pipe2.hdrRam m0 q) :=
    (SlotModel.FsRun.Pipe2.header_frame (m := m0) hq).mono fun _ hp w => by
      have := hp.bounds
      unfold Window at w
      omega
  have f1 : Frame (Pipe2Keep i) (SlotModel.FsRun.Pipe2.hdrRam m0 q)
      (FsRun.writeEnd (SlotModel.FsRun.Pipe2.hdrRam m0 q) (Transport.openFileAddr FsRun.lm j1) q false) :=
    (SlotModel.FsRun.Pipe2.row_frame h1 false).mono fun _ hp w => by
      have := hp.bounds
      unfold Window at w
      omega
  have f2 : Frame (Pipe2Keep i) (SlotModel.FsRun.Pipe2.midRam m0 q j1)
      (FsRun.writeEnd (SlotModel.FsRun.Pipe2.midRam m0 q j1) (Transport.openFileAddr FsRun.lm j2) q true) :=
    (SlotModel.FsRun.Pipe2.row_frame h2 true).mono fun _ hp w => by
      have := hp.bounds
      unfold Window at w
      omega
  unfold SlotModel.FsRun.Pipe2.allocRam
  refine (((f0.trans f1).trans ?_).trans f2).trans (keep_stack _ _ _ (by decide) (by decide))
  unfold SlotModel.FsRun.Pipe2.midRam
  exact keep_stack _ _ _ (by decide) (by decide)

theorem keep_saved (x : View) :
    Frame (Pipe2Keep i) x.ram (Direct.UserCopy.saved 0x123fee8 x) := by
  unfold Direct.UserCopy.saved
  repeat' first
    | exact Frame.refl _
    | refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
  all_goals
    intro p hp lo hi
    have := hp.bounds
    simp only [BitVec.reduceAdd,BitVec.reduceToNat] at lo hi
    omega

theorem keep_window {s n : Nat} (lo : 0x1000000 ≤ s) (hi : s + n ≤ 0x123ff48) (p : Addr)
    (hp : Pipe2Keep i p) : ¬ Window s n p := by
  have := hp.bounds
  unfold Window
  omega

theorem keep_copy {va : Addr} {n : Nat} (p : Addr) (hp : Pipe2Keep i p) :
    ¬ Direct.UserCopy.Bulk.scratch 0x123fe80 p ∧ ¬ Direct.UserCopy.Bulk.dest true i va n p := by
  have b := hp.bounds
  refine ⟨?_,fun d => ?_⟩
  · unfold Direct.UserCopy.Bulk.scratch Window
    rw [show ((0x123fe80 : Addr) - 16).toNat = 0x123fe70 from rfl]
    omega
  · have c : (c6iMetalLayout.slotRange i).contains p := by
      simpa [Direct.UserCopy.Bulk.dest] using d
    have := Direct.UserCopy.Bulk.slot_high c
    omega

theorem records_copy {va : Addr} {n : Nat} (p : Addr) (hp : FsRun.Records p) :
    ¬ Direct.UserCopy.Bulk.scratch 0x123fe80 p ∧ ¬ Direct.UserCopy.Bulk.dest true i va n p := by
  unfold FsRun.Records at hp
  refine ⟨?_,fun d => ?_⟩
  · unfold Direct.UserCopy.Bulk.scratch Window
    rw [show ((0x123fe80 : Addr) - 16).toNat = 0x123fe70 from rfl]
    omega
  · have c : (c6iMetalLayout.slotRange i).contains p := by
      simpa [Direct.UserCopy.Bulk.dest] using d
    have := Direct.UserCopy.Bulk.slot_high c
    omega

theorem records_window {s n : Nat} (lo : 0x629300 ≤ s) (p : Addr) (hp : FsRun.Records p) :
    ¬ Window s n p := by
  unfold FsRun.Records at hp
  unfold Window
  omega

theorem records_saved (x : View) :
    Frame FsRun.Records x.ram (Direct.UserCopy.saved 0x123fee8 x) := by
  unfold Direct.UserCopy.saved
  repeat' first
    | exact Frame.refl _
    | refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
  all_goals
    intro p hp lo hi
    unfold FsRun.Records at hp
    simp only [BitVec.reduceAdd,BitVec.reduceToNat] at lo hi
    omega

end Kernel.Proofs.Direct.RunGuardCold.Fresh
