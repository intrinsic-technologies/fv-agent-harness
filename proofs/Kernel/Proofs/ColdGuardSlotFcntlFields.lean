import Kernel.Proofs.ColdGuardSlotFcntlTransfer

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def packed (old : BitVec 32) (n : BitVec 16) (b : BitVec 8) : BitVec 32 :=
  (old &&& 0xff000000) ||| (b.setWidth 32 <<< 16) ||| n.setWidth 32

def entry (m : Ram) (p : Fin 16) (fd : Addr) := memLoad m (slotAddr (procAddr p) fd) 32

theorem pack_fields (old word : BitVec 32) (pad : word.extractLsb' 24 8 = old.extractLsb' 24 8) :
    word = packed old (word.extractLsb' 0 16) (word.extractLsb' 16 8) := by
  unfold packed
  bv_kernel

theorem pack_byte (m : Ram) (a : Addr) : (memLoad m a 32).extractLsb' 24 8 =
    memLoad m (a+3) 8 :=
  extractLsb'_memLoad m a (n := 32) 24 8 (by decide) (by decide) (by decide)

theorem pack_flag (m : Ram) (p : Fin 16) (fd : Addr) :
    (entry m p fd).extractLsb' 16 8 = flags m p fd := by
  rw [flags,flag_offset]
  exact extractLsb'_memLoad _ _ (n := 32) 16 8 (by decide) (by decide) (by decide)

variable {p : Fin 16} {fd : Addr} {n : BitVec 16} {m r : Ram} {b : BitVec 8}

structure Written (m r : Ram) (p : Fin 16) (fd : Addr) (n : BitVec 16) (b : BitVec 8) : Prop where
  number : file r p fd = n
  flag : flags r p fd = b
  dword : entry r p fd = packed (entry m p fd) n b

theorem written (small : fd.toNat < 32) (number : file r p fd = n) (flag : flags r p fd = b)
    (frame : Frame (fun a => ¬ Window (slotAddr (procAddr p) fd).toNat 3 a) m r) :
    Written m r p fd n b := by
  have base := slot_nat p small
  have pad : (entry r p fd).extractLsb' 24 8 = (entry m p fd).extractLsb' 24 8 := by
    rw [entry,entry,pack_byte,pack_byte]
    apply frame.load
    have eq : (slotAddr (procAddr p) fd + 3).toNat = (slotAddr (procAddr p) fd).toNat + 3 :=
      addr_sum _ 3 (by omega)
    exact ⟨by omega,by omega,fun _ _ _ h => by unfold Window at h; omega⟩
  have lo : (entry r p fd).extractLsb' 0 16 = n := (ForkTables.narrower_load r _).symm.trans number
  exact ⟨number,flag,by rw [← lo,← flag,← pack_flag]; exact pack_fields _ _ pad⟩

theorem Written.prior {l : Ram} (w : Written m r p fd n b) (same : entry m p fd = entry l p fd) :
    Written l r p fd n b :=
  ⟨w.number,w.flag,by rw [w.dword,same]⟩

theorem put_written (m : Ram) (p : Fin 16) (small : fd.toNat < 32) (n : BitVec 16) (b : BitVec 8) :
    Written m (put m p fd n b) p fd n b := by
  have base := slot_nat p small
  have fl := flag_nat p small
  refine written small ?_ (read_back (k := 8) _ _ _ (by decide) (by decide)) (put_frame m p small n b)
  unfold put file
  rw [read_past _ _ _ _ _ (by unfold Separate; omega)]
  exact read_back (k := 16) _ _ _ (by decide) (by decide)

theorem set_frame (m : Ram) (p : Fin 16) (small : fd.toNat < 32) (arg : Addr) :
    Frame (fun a => a ≠ flagAddr p fd) m (setRam m p fd arg) := by
  have low := (flag_inside p small).1
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro a ne l u
  exact ne (addr_eq.mpr (by omega))

theorem set_written (m : Ram) (p : Fin 16) (small : fd.toNat < 32) (arg : Addr) :
    Written m (setRam m p fd arg) p fd (file m p fd) (setFlag (flags m p fd) arg) := by
  have base := slot_nat p small
  have fl := flag_nat p small
  refine written small ?_ (read_back (k := 8) _ _ _ (by decide) (by decide)) ?_
  · exact read_past _ _ _ _ _ (by unfold Separate; omega)
  · apply (set_frame m p small arg).mono
    intro a h e
    subst a
    exact h ⟨by omega,by omega⟩

theorem set_mark (b : BitVec 8) (arg : Addr) : setFlag b arg &&& 2 = b &&& 2 := by
  rw [setFlag,BitVec.or_comm]
  apply Direct.FsRecovery.keep_flag
  bv_kernel

theorem dup_mark (b : BitVec 8) (cmd : Addr) : copiedFlag b cmd &&& 2 = b &&& 2 := by
  apply Direct.FsRecovery.keep_flag
  unfold closeFlag
  split <;> simp

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
