import Kernel.Proofs.FsRecoveryCloseCall
import Kernel.Proofs.FsRecoveryPutWork

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {x : View} {i : Fin 16} {d : Fin 32} {execOnly : Bool}
  {s bp bx r14 dest : Addr}

open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs X86Proofs.Refine
open Kernel.Proofs.Direct.FsRun (Balanced Ends)
open Kernel.Proofs.Direct.FsRecovery.Inode (saved saved_frame saved_high)
open Kernel.Proofs.Direct.FsRecovery (descriptor_nat)
variable {m n : Ram} {words nk : Nat} {ksz : Addr}

structure Valid (words : Nat) (m : Ram) : Prop where
  tables : FdTables m
  bal : Balanced m
  inv : RamfsInv words m

def putEntry (m : Ram) (i : Fin 16) (d : Fin 32) (s dest : Addr) :=
  saved (clear m i d) s dest

theorem saved_low (st : Room s 48) (m : Ram) (dest : Addr) :
    Frame BelowFiles m (saved m s dest) := by
  intro a ha
  have := (st.inode (by decide)).prev
  apply (saved_frame (st.inode (by decide)) m dest).outside
  simp only [outside_cons,outside_nil]
  unfold Room at st
  unfold BelowFiles at ha
  omega

theorem putEntry_objects (st : Room s 48) (m : Ram) (i : Fin 16) (d : Fin 32) (dest : Addr) :
    Frame ObjectArea m (putEntry m i d s dest) :=
  (clear_objects m i d).trans (saved_objects st _ dest)

theorem putEntry_tables (st : Room s 48) (m : Ram) (i : Fin 16) (d : Fin 32) (dest : Addr) :
    PreservesTables m (putEntry m i d s dest) :=
  Linked.PreservesTables.trans (clear_tables m i d) (saved_tables st _ dest)

theorem clear_work (m : Ram) (i : Fin 16) (d : Fin 32) :
    WorkFrame m (clear m i d) := by
  have := descriptor_nat i d
  exact WorkFrame.off (clear_frame m i d) (.inl (by omega))

inductive CellEffect (m : Ram) (execOnly : Bool) (s bp : Addr) (i : Fin 16)
    (d : Fin 32) (words : Nat) : Ram → Prop where
  | kept (test : skip execOnly m i d) : CellEffect m execOnly s bp i d words m
  | empty (test : ¬ skip execOnly m i d) (zero : handle m i d = 0) :
      CellEffect m execOnly s bp i d words (clear m i d)
  | put {n : Ram} (test : ¬ skip execOnly m i d) (nz : handle m i d ≠ 0)
      (effect : PutEffect (putEntry m i d s (backPc execOnly)) (s-8) bp (proc lm i)
        (fileIndex (handle m i d)) words n) : CellEffect m execOnly s bp i d words n

theorem CellEffect.valid (h : CellEffect m execOnly s bp i d words n) (st : Room s 48)
    (v : Valid words m) : Valid words n := by
  cases h with
  | kept _ => exact v
  | empty _ zero =>
    exact ⟨(clear_tables m i d).1 v.tables,balanced_empty v.bal zero,clear_inv v.inv i d⟩
  | put _ nz effect =>
    have t := Room.next (n := 40) st
    have rt := st.inode (by decide)
    exact ⟨(effect.tables t).1 ((putEntry_tables st _ _ _ _).1 v.tables),
      balanced_put v.bal (index_handle v.tables nz) (saved_low st _ _) (putEntry_objects st _ _ _ _) effect t,
      effect.inv t ((clear_inv v.inv i d).frame_high (saved_frame rt _ _) (saved_high rt))⟩

theorem CellEffect.ends (h : CellEffect m execOnly s bp i d words n) (st : Room s 48)
    (ends : Ends m) : Ends n := by
  cases h with
  | kept _ => exact ends
  | empty _ _ => exact keep_ends (clear_objects m i d) ends
  | put _ _ effect =>
    exact effect.ends (Room.next (n := 40) st) (keep_ends (putEntry_objects st _ _ _ _) ends)

theorem CellEffect.secret (h : CellEffect m execOnly s bp i d words n) (st : Room s 48)
    (sec : SecretInv nk ksz m) : SecretInv nk ksz n := by
  cases h with
  | kept _ => exact sec
  | empty _ _ => exact clear_secret sec i d
  | put _ _ effect =>
    have rt := st.inode (by decide)
    exact effect.secret (Room.next (n := 40) st)
      ((clear_secret sec i d).frame_high (saved_frame rt _ _) (saved_high rt))

theorem CellEffect.workFrame (h : CellEffect m execOnly s bp i d words n) (st : Room s 48) :
    WorkFrame m n := by
  cases h with
  | kept _ => exact .refl _
  | empty _ _ => exact clear_work m i d
  | put _ _ effect =>
    exact ((clear_work m i d).trans (work_saved (st.inode (by decide)) _ _)).trans
      (effect.workFrame (Room.next (n := 40) st))

def cellMemory (m : Ram) (execOnly : Bool) (s bp : Addr) (i : Fin 16) (d : Fin 32) :=
  if skip execOnly m i d then m else
  if handle m i d = 0 then clear m i d else
  putMemory (putEntry m i d s (backPc execOnly)) (s-8) bp (proc lm i) (fileIndex (handle m i d))

theorem CellEffect.ram (h : CellEffect m execOnly s bp i d words n) :
    n = cellMemory m execOnly s bp i d := by
  unfold cellMemory
  cases h with
  | kept test => rw [ite_eq_left test]
  | empty test zero => rw [ite_eq_right test,ite_eq_left zero]
  | put test nz effect => rw [ite_eq_right test,ite_eq_right nz]; exact effect.ram

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
