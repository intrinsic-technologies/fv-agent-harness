import Kernel.Proofs.ProcRecoveryLoadDestination
import Kernel.Proofs.ProcRecoveryLoadCopySites
import Kernel.Proofs.ProcRecoverySrcFlags

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Reading (i : Fin 16) (s done d count : Addr) (y t : View) : Prop
    extends Cursor i s done t where
  pc : t.pc = 0x206415
  ptr : t.regs[2] = HighCopy.kva d
  bytes : t.regs[3] = count
  frame : Frame (offLookup s) y.ram t.ram

variable {i : Fin 16} {s src info done va len off filesz size count : Addr} {x y z : View}

theorem fileSize (c : CopyStep va len off filesz size done count)
    (early : done.toNat < filesz.toNat) : (done+off).toNat+count.toNat ≤ size.toNat := by
  have range := (oob_flag_or_eq_zero_iff size (done+off) count).mp (c.file early).2.2
  omega

theorem fileCount (va len : Addr) (early : done.toNat < filesz.toNat) :
    let first := pageChunk (done+va) (len-done)
    (if condHolds 2#4 (cmpSpec first (filesz-done)) then first else filesz-done) =
      copyCount va len filesz done := by
  have skip := mt (zero_fill_iff filesz done).mp (Nat.not_le.mpr early)
  dsimp only [copyCount]
  exact (ite_eq_right skip).symm

theorem selectFile (a : Clipped i s done len va filesz y z)
    (early : done.toNat < filesz.toNat)
    (c : CopyStep va len off filesz size done (copyCount va len filesz done)) :
    Cert 10 z (Reading i s done (physical i (done+va)) (copyCount va len filesz done) y) := by
  have pc : z.pc = 0x2063ee := by rw [a.pc,ite_eq_right (Nat.not_le.mpr early)]
  have hi := beq_eq_false_iff_ne.mpr (target i c).shift
  have selected := fileCount va len early
  dsimp only at selected
  have ne : copyCount va len filesz done ≠ 0#64 := by
    intro eq
    have := c.positive
    rw [eq] at this
    exact (by decide : ¬ 0 < (0#64).toNat) this
  have nz (af : Bool) : condHolds 4#4 (testSpec af (copyCount va len filesz done)
      (copyCount va len filesz done)) = false :=
    (Form.test_equal _ _).trans (beq_eq_false_iff_ne.mpr ne)
  apply Cert.atPc pc
  reg_step ip2063ee with [Form.cmp64,a.file,a.bytes]
  reg_step ip2063f1 with [a.file,a.bytes,selected]
  direct_step ip2063f5
  reg_step ip2063f8 with [a.pa]
  reg_step ip2063fc with [hi]
  reg_step ip206406 with [a.pa]
  reg_step ip206409 with [hi]
  reg_step ip20640c with [hi,a.pa]
  reg_step ip206410 with [selected]
  direct_jcc ip206413 to 0x206399 else 0x206415
  apply Cert.done
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_,?_,?_,a.frame⟩
  · simpa using a.sp
  · simpa using a.bp
  · simpa using a.proc
  · simpa using a.progress
  · exact ite_eq_right (Bool.eq_false_iff.mp (nz _))
  · simp [HighCopy.kva]
    exact (Form.test_equal _ _).trans hi
  · simp

end Kernel.Proofs.Direct.ProcRecovery.Load
