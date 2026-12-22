import Kernel.Proofs.SysCallDup2UsedPipes
import Kernel.Proofs.FsRecoverySysCloseRetains
import Kernel.Proofs.FsRecoveryPutFiles
import Kernel.Proofs.LoaderSpanRelocate

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport (fdAddr)
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.Direct.FsRun (number fd_low)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (Retains Survivors ObjectArea PutEffect Room)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (Valid counted refAddr ref_nat slot_nat flag_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
local notation "lm" => KernelLinkMap.pinned

variable {m r : Ram} {n : BitVec 16} {p : Fin 16}

structure RetainsExcept (i : Fin 16) (d : Fin 32) (m r : Ram) : Prop where
  slot : ∀ (q : Fin 16) (f : Fin 32), (q,f) ≠ (i,d) → number r q f ≠ 0 →
    ramReadU16 r (fdAddr lm q f) = ramReadU16 m (fdAddr lm q f) ∧
    ramReadU32 r (fdAddr lm q f) = ramReadU32 m (fdAddr lm q f)
  files : Survivors m r

theorem slot_same {P : Addr → Prop} (fr : Frame P m r) (q : Fin 16) (f : Fin 32)
    (inside : ∀ k, k < 4 → P (fdAddr lm q f + BitVec.ofNat 64 k)) :
    ramReadU16 r (fdAddr lm q f) = ramReadU16 m (fdAddr lm q f) ∧
    ramReadU32 r (fdAddr lm q f) = ramReadU32 m (fdAddr lm q f) := by
  have e := LoaderSpan.word32 fr _ inside
  exact ⟨by rw [fd_low,fd_low,e],e⟩

theorem slot_low (q : Fin 16) (f : Fin 32) (k : Nat) (hk : k < 4) :
    (fdAddr lm q f + BitVec.ofNat 64 k).toNat = 0x20d210 + 912*q.val + 776 + 4*f.val + k := by
  have a := FsRecovery.Close.fd_nat q f
  have := q.isLt
  have := f.isLt
  rw [addr_sum _ _ (by omega),a]

theorem Retains.of_low (fr : Frame (fun a => a.toNat < 0x211d60) m r) (sv : Survivors m r) :
    Retains m r := by
  refine ⟨fun q f _ => slot_same fr q f fun k hk => ?_,sv⟩
  rw [slot_low q f k hk]
  have := q.isLt
  have := f.isLt
  omega

theorem counted_survivors (ok : Valid n)
    (live : (openFile m ⟨n.toNat-1,by have := ok.2; omega⟩).refs ≠ 0) :
    Survivors m (counted m n) := by
  intro j lj
  have hj := j.isLt
  have hn := ok.2
  have rn := ref_nat ok
  have f0 := fileField_toNat (i := j.val) (off := 0) (by omega)
  have f4 := fileField_toNat (i := j.val) (off := 4) (by omega)
  have f8 := fileField_toNat (i := j.val) (off := 8) (by omega)
  have far (off : Nat) (h4 : 4 ≤ off) (h8 : off ≤ 8) :
      memLoad (counted m n) (fileField j.val off) 32 = memLoad m (fileField j.val off) 32 := by
    have fo := fileField_toNat (i := j.val) (off := off) (by omega)
    unfold counted
    apply read_past
    unfold Separate
    rw [rn,fo]
    by_cases e : j.val = n.toNat - 1 <;> omega
  refine ⟨?_,?_,?_⟩
  · by_cases e : j.val = n.toNat - 1
    · have : j = ⟨n.toNat-1,by omega⟩ := Fin.ext e
      rw [this]; exact live
    · rw [refs_load] at lj ⊢
      unfold counted at lj
      rw [read_past] at lj
      · exact lj
      · unfold Separate
        rw [rn,f0]
        omega
  · rw [Linked.openFile_eq,Linked.openFile_eq,far 4 (by decide) (by decide)]
  · rw [Linked.openFile_eq,Linked.openFile_eq,far 8 (by decide) (by decide)]

theorem counted_retains (ok : Valid n)
    (live : (openFile m ⟨n.toNat-1,by have := ok.2; omega⟩).refs ≠ 0) :
    Retains m (counted m n) := by
  have rn := ref_nat ok
  have hn := ok.2
  refine Retains.of_low ?_ (counted_survivors ok live)
  unfold counted
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro q hq lo _
  omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
