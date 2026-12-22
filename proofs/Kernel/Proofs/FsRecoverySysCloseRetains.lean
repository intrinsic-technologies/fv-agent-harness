import Kernel.Proofs.FsRecoverySysClosePlan
import Kernel.Proofs.FsRunActive

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport Kernel.Spec.World
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.FsRun (RuntimeTables TableBytes Balanced number fileKind object fd_low
  slot_read file_read active_refs active_pipe)
open Kernel.Proofs.Direct.FsRecovery (reference_nat)
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {m n r : Ram} {i q : Fin 16} {f d : Fin 32} {s bp r14 bx dest : Addr}
  {words idx : Nat} {execOnly : Bool} {w : InitialWorld}

structure Retains (m n : Ram) : Prop where
  slot : ∀ (q : Fin 16) (f : Fin 32), number n q f ≠ 0 →
    ramReadU16 n (fdAddr lm q f) = ramReadU16 m (fdAddr lm q f) ∧
    ramReadU32 n (fdAddr lm q f) = ramReadU32 m (fdAddr lm q f)
  files : Survivors m n

theorem Retains.trans (h : Retains m n) (g : Retains n r) : Retains m r := by
  refine ⟨?_,h.files.trans g.files⟩
  intro q f nz
  obtain ⟨lo,full⟩ := g.slot q f nz
  have old : number n q f ≠ 0 := by unfold number; rw [← lo]; exact nz
  obtain ⟨lo',full'⟩ := h.slot q f old
  exact ⟨lo.trans lo',full.trans full'⟩

theorem Retains.of_frame (fr : Frame TableBytes m n) : Retains m n := by
  refine ⟨?_,?_⟩
  · intro q f _
    have eq := (TableBytes.channels fr).fd q f
    exact ⟨by rw [fd_low,fd_low,eq],eq.symm⟩
  · intro j live
    rw [TableBytes.ofile fr] at live ⊢
    exact ⟨live,rfl,rfl⟩

theorem Result.retains (h : Result m execOnly s bp r14 bx i words n) (st : Room s 72) :
    Retains m n := by
  refine ⟨?_,h.survivors st⟩
  intro q f nz
  obtain ⟨lo,full,_⟩ := h.retained st (q := q) (d := f) nz
  exact ⟨lo,full⟩

theorem read_dword (m : Ram) (a : Addr) (low : a.toNat + 4 ≤ 2^30) :
    (memLoad m a 32).toNat = (ramReadU32 m a).toNat := by
  let bus : Uart.Bus := ⟨m,0,[],[]⟩
  have eq : memLoad m a 32 = (ramReadU32 m a).toBitVec :=
    (BusMemory.load_ram bus a 32 low).symm.trans (BusMemory.load_dword bus a low)
  rw [eq]
  rfl

theorem file_fields (m : Ram) (j : Fin 128) (eq : idx = j.val + 1) :
    (openFile m j).kind = fileKind m idx ∧ (openFile m j).obj = object m idx := by
  have a := reference_nat j.isLt
  have four : (openFileAddr lm j.val + 4).toNat = (openFileAddr lm j.val).toNat + 4 :=
    addr_sum _ 4 (by omega)
  have eight : (openFileAddr lm j.val + 8).toNat = (openFileAddr lm j.val).toNat + 8 :=
    addr_sum _ 8 (by omega)
  rw [file_read,fileKind,object,eq,Nat.add_sub_cancel]
  exact ⟨read_dword m (openFileAddr lm j.val + 4) (by rw [four,a]; omega),
    read_dword m (openFileAddr lm j.val + 8) (by rw [eight,a]; omega)⟩

theorem file_index (rt : RuntimeTables w n) (nz : number n q f ≠ 0) :
    ∃ j : Fin 128, number n q f = j.val + 1 := by
  have b := rt.files.slots q f
  rw [slot_read] at b
  change number n q f ≤ 128 at b
  exact ⟨⟨number n q f - 1,by omega⟩,by change number n q f = number n q f - 1 + 1; omega⟩

theorem Retains.description (h : Retains m n) (rt : RuntimeTables w n)
    (nz : number n q f ≠ 0) :
    fileKind m (number n q f) = fileKind n (number n q f) ∧
    object m (number n q f) = object n (number n q f) := by
  obtain ⟨j,idx'⟩ := file_index rt nz
  have live := active_refs rt.balanced (i := q) (fd := f) (j := j)
    (by rw [slot_read]; exact idx')
  obtain ⟨_,kind,obj⟩ := h.files j live
  obtain ⟨a,b⟩ := file_fields m j idx'
  obtain ⟨c,d⟩ := file_fields n j idx'
  exact ⟨a.symm.trans (kind.symm.trans c),b.symm.trans (obj.symm.trans d)⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
