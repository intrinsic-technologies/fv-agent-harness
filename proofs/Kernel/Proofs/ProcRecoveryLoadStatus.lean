import Kernel.Proofs.ProcRecoveryLoadCopyStart
import Kernel.Proofs.ProcRecoveryLoadRow

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def statusWords (s p : Addr) := Window (s.toNat-48) 8 p ∨ Window (s.toNat-64) 8 p

def statusMem (s : Addr) (m : Ram) (v : Addr) := memStore (memStore m (s-48) 0#64) (s-64) v

variable {i : Fin 16} {s src info : Addr} {x y : View} {m : Ram} {j : Nat}

theorem statusFrame (h : Caller i s src info x) (m : Ram) (v : Addr) :
    Frame (fun p => ¬ statusWords s p) m (statusMem s m v) := by
  have := h.stack
  have := h.dest
  have := h.high
  have l : (s-48).toNat = s.toNat-48 := h.below 48 (by decide)
  have r : (s-64).toNat = s.toNat-64 := h.below 64 (by decide)
  refine Frame.afterWrite _ _ _ ?_ (by omega) ?_
  · exact Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
      fun _ n lo hi => n (.inl ⟨by omega,by omega⟩)
  · exact fun _ n lo hi => n (.inr ⟨by omega,by omega⟩)

theorem Caller.statusArea (h : Caller i s src info x) (k : Nat) (lo : 72 ≤ k) (hi : k ≤ 112) :
    Inside (fun p => ¬ statusWords s p) (s-bump k) 8 := by
  have area := h.stackInput k (by omega)
  have := h.below k (by omega)
  have := h.low
  refine ⟨area.1,area.2.1,?_⟩
  intro p l u bad
  unfold statusWords Window at bad
  omega

theorem status (h : Caller i s src info x) (a : Base i s y) (pc : y.pc = 0x2064c3)
    (ptr : memLoad y.ram (s-72) 64 = info) (index : memLoad y.ram (s-80) 64 = bump j) :
    Cert 12 y (fun z => Bottom i s info j z ∧ Frame (fun p => ¬ statusWords s p) y.ram z.ram) := by
  have l : s+0xffffffffffffffd0#64 = s-48 := by bv_omega
  have r : s+0xffffffffffffffc0#64 = s-64 := by bv_omega
  have p : s+0xffffffffffffffb8#64 = s-72 := by bv_omega
  have q : s+0xffffffffffffffb0#64 = s-80 := by bv_omega
  have loadInfo (v : Addr) : memLoad (statusMem s y.ram v) (s-72#64) 64 = info :=
    ((statusFrame h _ v).load (n := 64) (h.statusArea 72 (by decide) (by decide))).trans ptr
  have loadIndex (v : Addr) : memLoad (statusMem s y.ram v) (s-80#64) 64 = bump j :=
    ((statusFrame h _ v).load (n := 64) (h.statusArea 80 (by decide) (by decide))).trans index
  unfold statusMem at loadInfo loadIndex
  have clear (af : Bool) : condHolds 5#4 (testSpec af 0#64 0#64) = false := by rfl
  apply Cert.atPc pc
  direct_step ip2064c3
  read_step ip2064c5 with [a.bp,l,Form.xor_self]
  · exact h.stackArea 48 8 (by decide) (by decide)
  direct_jump ip2064c9 to 0x2064d3
  direct_step ip2064d3
  read_step ip2064d5 with [a.bp,l,word64_at,Form.xor_self]
  · exact h.stackInput 48 (by decide)
  reg_step ip2064d9 with [Form.test64]
  reg_step ip2064dc with [PrepCert.Form.setByte,PrepParams.byteWrite,clear]
  read_step ip2064df with [a.bp,r]
  · exact h.stackInput 64 (by decide)
  reg_step ip2064e3 with [clear]
  read_step ip2064e7 with [a.bp,r]
  · exact h.stackArea 64 8 (by decide) (by decide)
  read_step ip2064eb with [a.bp,p,loadInfo]
  · exact h.stackInput 72 (by decide)
  read_step ip2064ef with [a.bp,q,loadIndex]
  · exact h.stackInput 80 (by decide)
  apply Cert.done
  refine ⟨⟨⟨?_,?_,?_⟩,rfl,?_,?_,?_⟩,?_⟩
  · simpa using a.sp
  · simpa using a.bp
  · simpa using a.proc
  · simp [setWidth8_mergeGPR8,setccSpec]
  · simp
    exact loadInfo _
  · simp
    exact loadIndex _
  · exact statusFrame h _ _

end Kernel.Proofs.Direct.ProcRecovery.Load
