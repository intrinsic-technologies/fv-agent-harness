import Kernel.Proofs.FsRecoveryCloseTable
import Kernel.Proofs.FsRunTables

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRecovery (descriptor_nat descriptor_reads entry_flag same_entry)
open Kernel.Proofs.Direct.FsRecovery.Inode (saved saved_frame saved_high)
open Kernel.Proofs.Direct.FsRun (Balanced Ends)
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {m n r : Ram} {execOnly : Bool} {i q : Fin 16} {d f : Fin 32} {j : Fin 128}
  {s bp bx dest ksz : Addr} {words k nk : Nat}

open Kernel.Spec.World (InitialWorld)
open Kernel.Proofs.Direct.FsRun (RuntimeTables poolWords slot_read)
open Kernel.Proofs.Direct.FsRecovery (kernel_flag_iff)
variable {r14 : Addr} {w : InitialWorld}

theorem runtime_valid (h : RuntimeTables w m) : Valid poolWords m :=
  ⟨h.files,h.balanced,h.boot.fs⟩

theorem Result.stack (h : Result m execOnly s bp r14 bx i words n) (st : Room s 72) :
    Frame (fun p => s.toNat ≤ p.toNat) m n :=
  (h.frame st).mono fun _ ha => fixed_high st ha

theorem Result.low (h : Result m execOnly s bp r14 bx i words n) (st : Room s 72) :
    Frame (fun p => p.toNat < 0x20d210) m n :=
  (h.frame st).mono fun _ ha => fixed_low st (.inl (by omega)) (by omega)

theorem Result.proc (h : Result m execOnly s bp r14 bx i words n) (st : Room s 72) :
    Frame (fun a => ∃ q : Fin 16, Window (0x20d210 + 912*q.val) 776 a) m n := by
  apply (h.frame st).mono
  rintro a ⟨q,ha⟩
  unfold Window at ha
  exact fixed_low st (by unfold OutsideTable; omega) (by omega)

theorem Result.runtime (h : Result m execOnly s bp r14 bx i poolWords n) (st : Room s 72)
    (rt : RuntimeTables w m) : RuntimeTables w n := by
  have v := h.valid st (runtime_valid rt)
  have fr := h.workFrame st
  have base : poolBase n = poolBase m := by
    unfold poolBase
    apply (h.low st).load
    refine ⟨by decide,by decide,fun p _ hi => ?_⟩
    change p.toNat < 0x20d000 + 8 at hi
    omega
  exact ⟨⟨v.inv,h.secret st rt.boot.key,rt.boot.work.frame fr.index,base.trans rt.boot.pool⟩,
    rt.dir.frame (fr.work (by rw [rt.dir.nlink]; decide)),v.tables,v.bal,h.ends st rt.ends⟩

theorem handle_read (m : Ram) (i : Fin 16) (d : Fin 32) :
    (handle m i d).toNat = (ramReadU16 m (fdAddr lm i d)).toNat :=
  (number_eq m i d).trans (slot_read m i d)

theorem Result.all (h : Result m false s bp r14 bx i words n) (st : Room s 72)
    (d : Fin 32) : (ramReadU16 n (fdAddr lm i d)).toNat = 0 ∧ flags n i d = 0 := by
  have out := h.outcome st d
  rw [Outcome,ite_eq_right (show ¬ skip false m i d from fun t => Bool.false_ne_true t.1)] at out
  rw [← handle_read,out.1]
  exact ⟨rfl,out.2⟩

theorem Result.exec (h : Result m true s bp r14 bx i words n) (st : Room s 72)
    (d : Fin 32) (marked : ramReadU32 m (fdAddr lm i d) &&& 0x20000 = 0x20000) :
    (ramReadU16 n (fdAddr lm i d)).toNat = 0 ∧ flags n i d = 0 := by
  have mask (f : BitVec 8) (set : f &&& 2 ≠ 0) : f &&& 3 ≠ 0 := by bv_kernel
  have test : ¬ skip true m i d :=
    fun t => mask _ ((kernel_flag_iff m i d).mp marked) t.2
  have out := h.outcome st d
  rw [Outcome,ite_eq_right test] at out
  rw [← handle_read,out.1]
  exact ⟨rfl,out.2⟩

theorem Result.retained (h : Result m execOnly s bp r14 bx i words n) (st : Room s 72)
    (live : (ramReadU16 n (fdAddr lm q d)).toNat ≠ 0) :
    ramReadU16 n (fdAddr lm q d) = ramReadU16 m (fdAddr lm q d) ∧
    ramReadU32 n (fdAddr lm q d) = ramReadU32 m (fdAddr lm q d) ∧
    (q = i → execOnly = true ∧ flags m q d &&& 3 = 0) := by
  by_cases ne : q ≠ i
  · obtain ⟨lo,full⟩ := same_entry (h.other st ne d)
    exact ⟨lo,full,fun e => (ne e).elim⟩
  have eq : q = i := by omega
  subst q
  have out := h.outcome st d
  unfold Outcome at out
  split at out
  next test =>
    obtain ⟨lo,full⟩ := same_entry out
    exact ⟨lo,full,fun _ => test⟩
  next =>
    rw [← handle_read,out.1] at live
    exact False.elim (live rfl)

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
