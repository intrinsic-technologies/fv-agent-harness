import Kernel.Proofs.FamilyExecPreVectors
import Kernel.Proofs.FamilyExecPreHandoff

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def VecKeep (p : Addr) : Prop := Window 0x123fedc 4 p ∨ ¬ ExecPreScratch p

theorem vec_store {m : Ram} (a : Addr) {k : Nat} (v : BitVec k)
    (away : (0x1220000 ≤ a.toNat ∧ a.toNat + k/8 ≤ 0x123fedc) ∨
      (0x123fee0 ≤ a.toNat ∧ a.toNat + k/8 ≤ 0x123fee8) ∨
      (0x210b10 ≤ a.toNat ∧ a.toNat + k/8 ≤ 0x211c20))
    (bounded : a.toNat + k/8 ≤ 2^64) :
    Frame VecKeep m (memStore m a v) :=
  Frame.afterWrite m a v (Frame.refl _) bounded fun p hp lo hi => by
    simp only [VecKeep, ExecPreScratch, Window] at hp
    omega

theorem vec_start (m : Ram) (v : Addr) :
    Frame VecKeep m (memStore (resetArgs m) 0x123fee0 v) := by
  unfold resetArgs
  refine (((vec_store _ _ (by decide) (by decide)).trans
    (vec_store _ _ (by decide) (by decide))).trans
    (vec_store _ _ (by decide) (by decide))).trans (vec_store _ _ (by decide) (by decide))

theorem vec_ret (m : Ram) (v : Addr) : Frame VecKeep m (memStore m 0x123fe98 v) :=
  vec_store _ _ (by decide) (by decide)

theorem vec_ptr {i : Fin 16} {va ret : Addr} {x y : View}
    (r : Direct.UserCopy.Bulk.Result false i va 0x123fec0 8 0x123fe50 ret x y) :
    Frame VecKeep x.ram y.ram := by
  have e3 : ((0x123fe50 : Addr) - 16).toNat = 0x123fe40 := by decide
  have e4 : (0x123fec0 : Addr).toNat = 0x123fec0 := by decide
  have e5 : (8 : Addr).toNat = 8 := by decide
  refine r.frame.mono fun p hp => ?_
  unfold Direct.UserCopy.Bulk.scratch Direct.UserCopy.Bulk.dest Window
  simp only [Bool.false_eq_true, ↓reduceIte, e3, e4, e5]
  simp only [VecKeep, ExecPreScratch, Window] at hp
  omega

theorem vec_str {i : Fin 16} {x y : View} {L ret : Addr}
    (post : Direct.UserCopy.Str.Post i 0x123fe60 ret x y) (dst : x.regs[6] = L + 0x210b20)
    (room : x.regs[1] = 0x1000 - L) (len : L.toNat ≤ 0x1000) :
    Frame VecKeep x.ram y.ram := by
  obtain ⟨e1, e2⟩ := strbuf_bounds len
  have e3 : ((0x123fe60 : Addr) - 16).toNat = 0x123fe50 := by decide
  refine post.frame.mono fun p hp => ?_
  unfold Direct.UserCopy.Str.outside Direct.UserCopy.Str.scratch Window
  rw [dst,room,e1,e2,e3]
  simp only [VecKeep, ExecPreScratch, Window] at hp
  omega

theorem vec_next {m n : Ram}
    (fr : Frame (fun p => ¬ Window 0x210b10 4 p ∧ ¬ Window 0x210b18 8 p ∧
      ¬ Window 0x211b20 0x100 p) m n) : Frame VecKeep m n :=
  fr.mono fun p hp => by
    simp only [VecKeep, ExecPreScratch, Window] at hp
    unfold Window
    omega

theorem vec_nextE {m n : Ram}
    (fr : Frame (fun p => ¬ Window 0x210b14 4 p ∧ ¬ Window 0x210b18 8 p ∧
      ¬ Window 0x211b20 0x100 p) m n) : Frame VecKeep m n :=
  fr.mono fun p hp => by
    simp only [VecKeep, ExecPreScratch, Window] at hp
    unfold Window
    omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
