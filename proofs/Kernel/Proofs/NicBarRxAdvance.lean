import Kernel.Proofs.NicBarRxTail
import Kernel.Proofs.NicBarArithmetic

namespace Kernel.Proofs.Direct.NicBar.Rx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open NicExec (GuardCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {k : Nat} {x : View}

def update (m : Ram) (n : Nat) := memStore m 0x62a9ea (BitVec.ofNat 16 n)
def nextPc (n : Nat) : Addr := if n = 32 then 0x2091ae else 0x209149

theorem nextId (h : k < 32) :
    ((bump k).setWidth 32 + 1#32).setWidth 64 = bump (k+1) := by
  rw [bump,BitVec.setWidth_ofNat_of_le (by decide)]
  change (BitVec.ofNat 32 k + BitVec.ofNat 32 1).setWidth 64 = _
  rw [← BitVec.ofNat_add,BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]
  rfl

theorem nextBuffer (h : k < 32) :
    ((buffer k).setWidth 32 + 0x800#32).setWidth 64 = buffer (k+1) := by
  change ((bump (0x1610000 + k * 2048)).setWidth 32 + BitVec.ofNat 32 2048).setWidth 64 =
    bump (0x1610000 + (k+1) * 2048)
  rw [bump,BitVec.setWidth_ofNat_of_le (by decide),← BitVec.ofNat_add,
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]
  exact congrArg bump (by omega)

theorem branch (h : k ≤ 32) :
    (if condHolds 5 (cmpSpec ((buffer k).setWidth 32) 0x1620000#32) then
      0x209149#64 else 0x2091ae) = nextPc k := by
  have eq : (buffer k).setWidth 32 = 0x1620000#32 ↔ k = 32 := by
    constructor
    · intro e
      change (BitVec.ofNat 64 (0x1610000 + k*2048)).setWidth 32 = _ at e
      rw [BitVec.setWidth_ofNat_of_le (by decide)] at e
      have a := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at a
      change _ = 0x1620000 at a
      omega
    · rintro rfl; rfl
  rw [neq_branch]
  unfold nextPc
  by_cases hk : k = 32
  · rw [eq.mpr hk,ite_eq_left hk]; rfl
  · simp [mt eq.mp hk,hk]

theorem advance (hk : k < 32) (pc : x.pc = 0x209197)
    (si : x.regs[6] = bump k) (id : x.regs[1] = bump k) (buf : x.regs[0] = buffer k) :
    GuardCert 6 x (fun y => y.pc = nextPc (k+1) ∧ y.regs[0] = buffer (k+1) ∧
      y.regs[1] = bump (k+1) ∧ KeepsRegs [0,1,6] x.regs y.regs ∧
      y.ram = update x.ram (k+1)) := by
  have short : (bump (k+1)).setWidth 16 = BitVec.ofNat 16 (k+1) := by
    rw [bump,BitVec.setWidth_ofNat_of_le (by decide)]
  apply GuardCert.atPc pc
  guard_step ip209197 with [si,nextId hk]
  refine saveHalf ip209199 0x2091a0 (by decide +kernel) rfl rfl ?_
  direct_regs [short]
  guard_step ip2091a0 with [PrepMemory.addEax,buf,nextBuffer hk]
  guard_step ip2091a5 with [id,nextId hk]
  guard_step ip2091a7 with [PrepPci.cmpEax]
  refine GuardCert.jcc ip2091ac 0x209149 0x2091ae (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply GuardCert.done
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact branch hk
  · simp
  · simp
  · intro j hj keep
    simp at keep
    simp (disch := omega)
  · rfl

end Kernel.Proofs.Direct.NicBar.Rx
