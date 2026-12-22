import Kernel.Proofs.FsRecoveryPutBalance
import Kernel.Proofs.FsRecoveryPutFiles

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.FsRun (Ends contributes)
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

variable {m n : Ram} {words : Nat} {s bp bx : Addr} {j : Fin 128} {p : Fin 16}

theorem adjusted_surviving (ends : Ends m) (same : SameEnds m n p)
    (live : (openFile m j).refs ≠ 0) (still : (openFile n j).refs ≠ 0)
    (kind : (openFile n j).kind = (openFile m j).kind)
    (object : (openFile n j).obj = (openFile m j).obj) : Adjusted m n p j := by
  apply same.adjusted ends <;> simp [contributes,kind,object,live,still]

theorem adjusted_inode (ends : Ends m) (same : SameEnds m n p)
    (free : (openFile n j).refs = 0) (which : tag m j = 1 ∨ tag m j = 2) :
    Adjusted m n p j := by
  have kind : (openFile m j).kind = 1 ∨ (openFile m j).kind = 2 := by
    change (tag m j).toNat = 1 ∨ (tag m j).toNat = 2
    rcases which with e | e <;> rw [e] <;> decide
  rcases kind with h | h <;> apply same.adjusted ends <;> simp [contributes,h,free]

theorem adjusted_pipe {l mid : Ram} {off : Nat}
    (ends : Ends m) (before : SameEnds m l p) (after : SameEnds mid n p)
    (old : (openFile m j).refs ≠ 0) (free : (openFile n j).refs = 0)
    (which : (tag m j = 3 ∧ off = 4) ∨ (tag m j = 4 ∧ off = 8))
    (bound : (obj m j).toNat < 16) (mem : mid = pipeMemory l (obj m j).toNat off) :
    Adjusted m n p j := by
  have ho : off = 4 ∨ off = 8 := which.imp And.right And.right
  let q : Fin 16 := ⟨(obj m j).toNat,bound⟩
  have eq : (openFile m j).obj = q.val := rfl
  rw [mem] at after
  by_cases matchPipe : p = q
  · subst p
    have update := (pipe_reduced l q ho).transport ho before after
    rcases which with ⟨kind,rfl⟩ | ⟨kind,rfl⟩
    · exact update.read ends old free (congrArg BitVec.toNat kind) eq
    · exact update.write ends old free (congrArg BitVec.toNat kind) eq
  · have other : (openFile m j).obj ≠ p.val := fun e => matchPipe (Fin.ext (e.symm.trans eq))
    have same := (before.trans (pipe_other l matchPipe ho)).trans after
    apply same.adjusted ends <;> simp [contributes,other,free]

theorem PutEffect.adjusted (h : PutEffect m s bp bx j words n) (st : Room s 40)
    (ends : Ends m) (p : Fin 16) : Adjusted m n p j := by
  have old := h.live
  have step := h.references st
  have survivor := h.survivor st (k := j)
  cases h with
  | shared live more eq =>
    have still : (openFile n j).refs ≠ 0 := by
      intro zero
      apply more
      apply BitVec.eq_of_toNat_eq
      change (openFile m j).refs = 1
      omega
    have same : SameEnds m n p := by rw [eq]; exact dec_ends _ _ _
    exact adjusted_surviving ends same live still (survivor still).2.1 (survivor still).2.2
  | last one mid rel eq =>
    have free : (openFile n j).refs = 0 := by
      have prior : (openFile m j).refs = 1 := congrArg BitVec.toNat one
      omega
    have before := push_ends m st bp bx j p
    have after : SameEnds mid n p := by rw [eq]; exact untag_ends _ _ _
    cases rel with
    | inode kind bound _ effect =>
      have same := (before.trans (inode_ends bound st.after3 effect p)).trans after
      exact adjusted_inode ends same free kind
    | pipe _ which bound mem => exact adjusted_pipe ends before after old free which bound mem

theorem PutEffect.ends (h : PutEffect m s bp bx j words n) (st : Room s 40)
    (ends : Ends m) : Ends n := by
  have update := h.adjusted st ends
  refine ends.replace j ?_ (fun p => (update p).read) (fun p => (update p).write)
    (fun p => (update p).used)
  intro p kind k ne
  simp only [contributes,h.other st ne]

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
