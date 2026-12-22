import Kernel.Proofs.WordCompareOpenChoose
import Kernel.Proofs.WordCompareOpenBalance
import Kernel.Proofs.FsRecoveryPutFrame

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Linked
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv SecretInv inodeAddr_bounds)
open Direct.FsRecovery.Inode (saved_frame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

local notation "lm" => KernelLinkMap.pinned
variable {x y z : View} {m n : Ram} {i words : Nat} {r : Regs}
variable {p : Fin 16} {d : Fin 32} {j : Fin 128}

theorem Saved.below {ws : List Prelude.MemoryRegion} (h : Saved r m) (f : RamWriteFrame m n ws)
    (low : ∀ w ∈ ws, w.start + w.size ≤ 0x123fee8) : Saved r n := by
  constructor <;> rw [f.load_above low (by decide) (by decide)]
  · exact h.bx
  · exact h.r12
  · exact h.r13
  · exact h.r14
  · exact h.r15
  · exact h.bp
  · exact h.ret

namespace Route

def writes (i : Nat) : List Prelude.MemoryRegion :=
  ⟨0x123fec8,8⟩ :: ⟨0x123fec0,8⟩ :: Truncate.changes i

theorem range (hi : i < 256) :
    ∀ w ∈ writes i, 0x222ae0 ≤ w.start ∧ w.start + w.size ≤ 0x123fed0 := by
  intro w hw
  have := inodeAddr_bounds hi
  simp only [writes,Truncate.changes,List.mem_cons,List.mem_nil_iff,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · dsimp only; omega
  · decide
  · dsimp only; omega

theorem Ready.frame (h : Ready x words i y) : RamWriteFrame x.ram y.ram (writes i) := by
  have e := h.effects
  split at e
  · exact ((pushed_frame x.ram 0x203ea9).trans_append
      (saved_frame Truncate.stack _ x.regs[5])).trans_append e.writes
  · rw [e]
    exact .refl _ _

theorem Ready.tables (h : Ready x words i y) (hi : i < 256) : PreservesTables x.ram y.ram :=
  FsRecovery.Close.tables_high h.frame (fun w hw => (range hi w hw).1)

theorem Ready.pending (h : Ready x words i y) (hi : i < 256) (before : Pending m x.ram j) :
    Pending m y.ram j :=
  before.high h.frame (fun w hw => (range hi w hw).1)

theorem Ready.saved (h : Ready x words i y) (hi : i < 256) (before : Saved r x.ram) :
    Saved r y.ram :=
  before.below h.frame (fun w hw => Nat.le_trans (range hi w hw).2 (by decide))

theorem Ready.fd (h : Ready x words i y) (hi : i < 256) :
    memLoad y.ram 0x123fed8 64 = memLoad x.ram 0x123fed8 64 :=
  h.frame.load_above (fun w hw => (range hi w hw).2) (by decide) (by decide)

theorem Ready.inv (h : Ready x words i y) (before : RamfsInv words x.ram) :
    RamfsInv words y.ram := by
  have e := h.effects
  split at e
  · exact e.inv
  · rw [e]; exact before

theorem Ready.secret {nk : Nat} {ksz : Addr} (h : Ready x words i y)
    (key : Mode.bits x.ram i ≠ 0x4000 → i ≠ 2) (before : SecretInv nk ksz x.ram) :
    SecretInv nk ksz y.ram := by
  have e := h.effects
  split at e
  · rename_i needed
    exact e.secret nk ksz (key needed.2.2) (before.frame_high (pushed_frame _ _) ret_high)
  · rw [e]; exact before

def Success (r : Regs) (x : View) (words i : Nat) (p : Fin 16) (d : Fin 32) (j : Fin 128)
    (z : View) := ∃ y, Ready x words i y ∧ Publish.Complete r y p d j z

end Route
end Kernel.Proofs.Direct.SlotModel.FsRun.Open
