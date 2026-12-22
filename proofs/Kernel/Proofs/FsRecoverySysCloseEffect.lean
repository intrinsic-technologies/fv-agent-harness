import Kernel.Proofs.FsRecoverySysCloseCall
import Kernel.Proofs.FsRecoverySysCloseClear

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRecovery (descriptor_nat same_entry)
open Kernel.Proofs.Direct.FsRecovery.Inode (saved)
open Kernel.Proofs.Direct.FsRun (Balanced Ends RuntimeTables poolWords)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {m n : Ram} {i q : Fin 16} {d f : Fin 32} {j : Fin 128}
  {s bp bx dest ksz : Addr} {words nk : Nat} {x y z : View}

theorem nested (st : Room s 56) : Room (s-8-8) 40 :=
  Room.next (n := 40) (Room.next (n := 48) st)

theorem pair_frame (st : Room s 56) (m : Ram) (bp : Addr) :
    RamWriteFrame m (savePair m s bp) [⟨(s-8-8).toNat,16⟩] := by
  have := st.three (by decide)
  unfold Room at st
  refine ((RamWriteFrame.refl _ _).memStore _ ?_).memStore _ ?_ <;>
    exact KernelObjects.Ramfs.inRegions_head (by dsimp only; omega)

theorem pair_high (st : Room s 56) :
    ∀ r ∈ ([⟨(s-8-8).toNat,16⟩] : List Prelude.MemoryRegion), 0x629300 ≤ r.start := by
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact Nat.le_trans (by decide) (nested st).1

theorem pair_low (st : Room s 56) (m : Ram) (bp : Addr) :
    Frame (fun a => a.toNat < 0x629300) m (savePair m s bp) := by
  intro a ha
  have := (nested st).1
  apply (pair_frame st m bp).outside
  simp only [outside_cons,outside_nil]
  omega

theorem pair_words (st : Room s 56) (m : Ram) (bp : Addr) :
    memLoad (savePair m s bp) (s-8) 64 = bp ∧
    memLoad (savePair m s bp) (s-8-8) 64 = 0x202b1d := by
  have := st.three (by decide)
  unfold Room at st
  unfold savePair saved
  refine ⟨?_,memLoad_memStore_same64 _ _ _⟩
  rw [Linked.load_apart _ (by omega) (by omega) (by omega),memLoad_memStore_same64]

def entryRam (m : Ram) (i : Fin 16) (d : Fin 32) (s bp : Addr) :=
  savePair (Close.clear m i d) s bp

theorem entry_tables (st : Room s 56) (m : Ram) (i : Fin 16) (d : Fin 32) (bp : Addr) :
    PreservesTables m (entryRam m i d s bp) :=
  Linked.PreservesTables.trans (clear_tables m i d)
    (tables_high (pair_frame st _ _) (fun r hr => Nat.le_trans (by decide) (pair_high st r hr)))

theorem entry_inv (st : Room s 56) (inv : RamfsInv words m) (i : Fin 16) (d : Fin 32) (bp : Addr) :
    RamfsInv words (entryRam m i d s bp) :=
  (clear_inv inv i d).frame_high (pair_frame st _ _) (pair_high st)

theorem entry_slots (st : Room s 56) (m : Ram) (i : Fin 16) (d : Fin 32) (bp : Addr) :
    Frame BelowFiles (Close.clear m i d) (entryRam m i d s bp) :=
  (pair_low st _ _).mono fun _ ha => by unfold BelowFiles at ha; omega

theorem entry_objects (st : Room s 56) (m : Ram) (i : Fin 16) (d : Fin 32) (bp : Addr) :
    Frame ObjectArea m (entryRam m i d s bp) :=
  (clear_objects m i d).trans ((pair_low st _ _).mono fun _ ha => by unfold ObjectArea at ha; omega)

def selected (m : Ram) (i : Fin 16) (d : Fin 32) := fileIndex (handle m i d)

structure Effect (m : Ram) (i : Fin 16) (d : Fin 32) (s bp bx : Addr)
    (words : Nat) (n : Ram) : Prop where
  nz : handle m i d ≠ 0
  put : PutEffect (entryRam m i d s bp) (s-8-8) (s-8) bx (selected m i d) words n

theorem Effect.valid (h : Effect m i d s bp bx words n) (st : Room s 56)
    (v : Valid words m) : Valid words n :=
  ⟨(h.put.tables (nested st)).1 ((entry_tables st _ _ _ _).1 v.tables),
   balanced_put v.bal (index_handle v.tables h.nz) (entry_slots st _ _ _ _)
     (entry_objects st _ _ _ _) h.put (nested st),
   h.put.inv (nested st) (entry_inv st v.inv i d bp)⟩

theorem Effect.ends (h : Effect m i d s bp bx words n) (st : Room s 56)
    (ends : Ends m) : Ends n :=
  h.put.ends (nested st) (keep_ends (entry_objects st _ _ _ _) ends)

theorem Effect.secret (h : Effect m i d s bp bx words n) (st : Room s 56)
    (sec : SecretInv nk ksz m) : SecretInv nk ksz n :=
  h.put.secret (nested st) ((clear_secret sec i d).frame_high (pair_frame st _ _) (pair_high st))

theorem Effect.workFrame (h : Effect m i d s bp bx words n) (st : Room s 56) :
    WorkFrame m n :=
  ((clear_work m i d).trans (WorkFrame.off (pair_frame st _ _)
    (.inr (Nat.le_trans (by decide) (nested st).1)))).trans (h.put.workFrame (nested st))

theorem Effect.survivors (h : Effect m i d s bp bx words n) (st : Room s 56) :
    Survivors m n :=
  (Survivors.of_frame (entry_objects st m i d bp)).trans
    (fun _ nz => h.put.survivor (nested st) nz)

theorem Effect.slots (h : Effect m i d s bp bx words n) (st : Room s 56) :
    Frame BelowFiles (Close.clear m i d) n :=
  (entry_slots st m i d bp).trans (h.put.low (nested st))

theorem Effect.other (h : Effect m i d s bp bx words n) (st : Room s 56)
    (ne : q ≠ i ∨ f ≠ d) : Direct.FsRecovery.entry n q f = Direct.FsRecovery.entry m q f :=
  cleared_other (h.slots st) ne

theorem Effect.cleared (h : Effect m i d s bp bx words n) (st : Room s 56) :
    (ramReadU16 n (fdAddr lm i d)).toNat = 0 ∧ flags n i d = 0 := by
  rw [← handle_read,low_handle (h.slots st),low_flags (h.slots st),(clear_zero m i d).1]
  exact ⟨rfl,(clear_zero m i d).2⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
