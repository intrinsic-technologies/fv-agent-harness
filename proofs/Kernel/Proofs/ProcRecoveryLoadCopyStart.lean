import Kernel.Proofs.ProcRecoveryLoadLoopSites
import Kernel.Proofs.ProcRecoveryChunk
import Kernel.Proofs.ProcRecoveryLoadEnter

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Cursor (i : Fin 16) (s done : Addr) (y : View) : Prop extends Base i s y where
  progress : y.regs[15] = done

structure CopyHead (i : Fin 16) (s done : Addr) (y : View) : Prop extends Cursor i s done y where
  pc : y.pc = 0x2063a6

structure Checked (i : Fin 16) (s done len : Addr) (y z : View) : Prop extends Cursor i s done z where
  pc : z.pc = if len.toNat ≤ done.toNat then 0x2064c3 else 0x2063b3
  left : z.regs[14] = len-done
  mem : z.ram = y.ram

def errorMem (s : Addr) (m : Ram) := memStore m (s-48) negEnomem

variable {i : Fin 16} {s src info done len : Addr} {x y : View} {m : Ram}

theorem Caller.stackInput (h : Caller i s src info x) (k : Nat) (small : k ≤ 256) :
    Inside Inputs (s-bump k) 8 :=
  (h.stackArea k 8 small (by omega)).mono fun _ hp => by unfold Inputs; grind

theorem copyStart (h : Caller i s src info x) (a : Base i s y) (pc : y.pc = 0x206360) :
    Cert 3 y (fun z => CopyHead i s 0 z ∧ z.ram = errorMem s y.ram) := by
  have addr : s+0xffffffffffffffd0#64 = s-48 := by bv_omega
  apply Cert.atPc pc
  direct_step ip206360
  · rw [a.bp,addr]; exact h.stackArea 48 8 (by decide) (by decide)
  reg_step ip206368 with [PrepCert.Form.xor32X,a.bp,addr]
  direct_jump ip20636b to 0x2063a6
  apply Cert.done
  refine ⟨⟨⟨⟨?_,?_,?_⟩,?_⟩,rfl⟩,?_⟩
  · simpa using a.sp
  · simpa using a.bp
  · simpa using a.proc
  · simp
  · rfl

theorem errorFrame (h : Caller i s src info x) (m : Ram) :
    Frame (fun p => ¬ Window (s.toNat-48) 8 p) m (errorMem s m) := by
  have a : (s-48).toNat = s.toNat-48 := h.below 48 (by decide)
  have := h.stack
  have := h.dest
  have := h.high
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
    fun _ f lo hi => f ⟨by omega,by omega⟩

theorem copyTest (h : Caller i s src info x) (a : CopyHead i s done y)
    (read : memLoad y.ram (s-112#64) 64 = len) :
    Cert 3 y (Checked i s done len y) := by
  have addr : s+0xffffffffffffff90#64 = s-112 := by bv_omega
  apply Cert.atPc a.pc
  read_step ip2063a6 with [a.bp,addr,read]
  · exact h.stackInput 112 (by decide)
  reg_step ip2063aa with [UserMap.sub64,UserMap.sub_value,a.progress]
  direct_jcc32 ip2063ad to 0x2064c3 else 0x2063b3
  apply Cert.done
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_,?_,rfl⟩
  · simpa using a.sp
  · simpa using a.bp
  · simpa using a.proc
  · simpa using a.progress
  · change (if condHolds 6 (subSpec len done).2 then _ else _) = _
    simp only [zero_fill_iff]
    by_cases b : len.toNat ≤ done.toNat <;> simp [b]
  · simp

end Kernel.Proofs.Direct.ProcRecovery.Load
