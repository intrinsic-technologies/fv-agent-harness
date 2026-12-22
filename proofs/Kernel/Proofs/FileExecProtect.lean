import Kernel.Proofs.ProcessExecValidateDriver

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open SlotModel.SysTransition (Caller)
open Schedule (cell procTF procTF_nat)
open Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 480000

open SlotModel.SysTransition.Driver.Framed.ExecValidation (Protected)

theorem protect {a : Addr} {n : Nat} {v : BitVec n}
    (old : Avoids SlotModel.SysTransition.Driver.Framed.Protected (Write.store a v).journal)
    (hi : a.toNat + n/8 ≤ 2^64)
    (apart : 0x629300 ≤ a.toNat ∨ 0x20d008 ≤ a.toNat ∧ a.toNat + n/8 ≤ 0x222ae0) :
    Avoids Protected (Write.store a v).journal := by
  refine ⟨old.1,?_⟩
  rintro p b mem (prior | inode)
  · exact old.2 p b mem prior
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff _ p v b).mp mem
  unfold FsRun.Metadata Window at inode
  rw [addr_sum _ _ (by omega)] at inode
  omega

theorem protectedSavedRsp (v : Addr) : Avoids Protected (Write.store 0x62a980 v).journal :=
  protect (SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedSavedRsp v)
    (by decide) (by decide)

theorem protectedFrameWord {k : Nat} (i : Fin 16) (hk : k < 22) (v : Addr) :
    Avoids Protected (Write.store (cell (procTF i) k) v).journal := by
  have base := procTF_nat i
  have low : (cell (procTF i) k).toNat = (procTF i).toNat + 8*k :=
    addr_sum _ _ (by omega)
  exact protect (SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedFrameWord i hk v)
    (by omega) (by omega)

theorem pushLog {i : Fin 16} {x : View} {ret : Addr} (h : Caller i ret x) (v : Addr) :
    Avoids Protected (Write.store (x.regs[4]-8) v).journal := by
  have lo := h.lo
  have hi := h.hi
  exact protect (SlotModel.SysTransition.Driver.Framed.Safe.pushLog h v)
    (by rw [h.sp]; omega) (by rw [h.sp]; omega)

end Kernel.Proofs.Direct.ProcessFiles.Exec
