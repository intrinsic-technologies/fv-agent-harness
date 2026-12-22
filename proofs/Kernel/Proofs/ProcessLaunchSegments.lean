import Kernel.Proofs.ProcessLaunchHoles
import Kernel.Proofs.ProcessLaunchStack
import Kernel.Proofs.ProcRecoveryLoadStartup

namespace Kernel.Proofs.Direct.ProcessLaunch
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Elf
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader
open ProcRecovery UserMap RoleLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {i : Fin 16} {m : Ram} {b : ByteArray} {j v : Nat} {va : Addr}
  {s src info : Addr} {x y z t : View} {w : InitialWorld} {r : Role}

structure Headers (m : Ram) (info : Addr) (b : ByteArray) : Prop where
  valid : ValidUserElf b
  count : Load.headerCount m info = elfPhCount b
  table : TableBytes m b

theorem limits (valid : ValidUserElf b) (hi : j < elfPhCount b)
    (hit : ProcessView.covers (parsePhdr b j) v) :
    0x100000000 ≤ v ∧ v < 0x102000000 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,all,_⟩ := valid
  have load : (parsePhdr b j).pType = 1 := beq_iff_eq.mp hit.1
  obtain ⟨_,_,_,lo,_,top⟩ := (all j hi).2.2 load
  exact ⟨Nat.le_trans lo hit.2.1,Nat.lt_of_lt_of_le hit.2.2 top⟩

theorem Headers.contains (h : Headers m info b) (hi : j < elfPhCount b) (v : Addr) :
    Load.Contains m j v ↔ ProcessView.covers (parsePhdr b j) v.toNat := by
  obtain ⟨ty,_,base,_,mem⟩ := h.table.fields hi
  have kind : phType m (phAt j) = 1 ↔ (parsePhdr b j).isLoad = true := by
    rw [Elf64Phdr.isLoad,beq_iff_eq,← ty]
    exact ⟨fun k => congrArg BitVec.toNat k,fun k => BitVec.eq_of_toNat_eq k⟩
  by_cases load : phType m (phAt j) = 1
  · have ok : HeaderAccepted m (phAt j) (BitVec.ofNat 64 b.size) :=
      (headerAccepted_iff _ _ _).mpr (((h.table.valid h.valid).2.2 j hi).2.2 load)
    unfold Load.Contains ProcessView.covers ProcRecovery.Check.endVal
    rw [ok.segment_end.1,base,mem,kind]
  · exact ⟨fun p => (load p.1).elim,fun p => (load (kind.mpr p.1)).elim⟩

theorem installedEmpty (init : SlotInit.Installed i m) (sm : Small va) :
    WordAt m (pte i va) 0 := by
  have start := init (3+(dir va).val) (by have := sm.dir_lt; omega) (idx va)
  have zero : SlotMap.initialWord i 0x1a02023 SlotInit.shared (3+(dir va).val) (idx va) = 0 := by
    simp [SlotMap.initialWord,SlotMap.nextPage,
      show 3+(dir va).val ≠ 1 by omega,show 3+(dir va).val ≠ 2 by omega]
  rw [zero] at start
  exact start

theorem segmentPages (h : Headers x.ram info b) (caller : Load.Caller i s src info x)
    (init : SlotInit.Installed i x.ram) (out : Load.BootPost i s info x y)
    (va : Addr) (sm : Small va) :
    Mapped y.ram i va ↔ SegmentPage b ((va.toNat-USER_VA_BASE)/4096) := by
  constructor
  · intro mapped
    apply Classical.byContradiction
    intro absent
    have zero := out.empty caller sm (installedEmpty init sm) (by
      intro j hj v hit same
      rw [h.count] at hj
      have covered := (h.contains hj v).mp hit
      refine absent ⟨j,hj,v.toNat,covered,?_⟩
      have := limits h.valid hj covered
      unfold Small at sm
      unfold USER_VA_BASE
      omega)
    have bad : (0 : Addr) = frameBase i va ||| 0x67 := zero.unique mapped
    bv_kernel
  · rintro ⟨j,hj,v,hit,same⟩
    have lohi := limits h.valid hj hit
    have nv : (BitVec.ofNat 64 v).toNat = v := addr_nat (by omega)
    have got := (h.contains hj (BitVec.ofNat 64 v)).mpr (by rw [nv]; exact hit)
    have ok := (out.segment caller (by rw [h.count]; exact hj) got).2
    apply ok.same_page
    rw [nv]
    unfold Small at sm
    unfold USER_VA_BASE at same
    omega

end Kernel.Proofs.Direct.ProcessLaunch
