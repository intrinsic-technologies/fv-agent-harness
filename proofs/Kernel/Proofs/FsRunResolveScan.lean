import Kernel.Proofs.FsRunResolveSlashes
import Kernel.Proofs.FsRunResolveScanSites
import Kernel.Proofs.SlotEntry

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Scanning (x : View) (k : Nat) (ip : Addr) (y : View) : Prop where
  pc : y.pc = ip
  index : y.regs[1] = bump k
  rest : KeepsRegs [1] x.regs y.regs
  ram : y.ram = x.ram

variable {x y z : View} {a : Addr} {k r : Nat}

theorem below_limit (hk : k < 256) :
    condHolds 7 (cmpSpec ((bump k).setWidth 32) 255#32) = false := by
  rw [Direct.PrepParams.cmp_ja]
  have val : (bump k).toNat = k := addr_nat (by omega)
  simp only [BitVec.toNat_setWidth,val]
  change decide (255 < k % 2^32) = false
  exact decide_eq_false (by omega)

theorem scan_enter (pc : x.pc = 0x203f99) (pos : x.regs[13] = bump k) (hk : k < 256) :
    Cert 4 x (Scanning x k 0x203fb0) := by
  have low := SlotInit.move_low (k := k) (by omega)
  apply Cert.atPc pc
  slot_step ip203f99 with [Direct.PrepMap.cmpImm32X,pos]
  refine Cert.jcc32 ip203fa0 0x20421b 0x203fa6 (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  erw [below_limit hk]
  simp only [Bool.false_eq_true,ite_false]
  slot_step ip203fa6 with [Direct.PrepCert.Form.move32X,pos,low]
  slot_step ip203fa9 with []
  apply Cert.done
  refine ⟨rfl,by simp,?_,rfl⟩
  intro l hl free
  simp at free
  simp [Ne.symm free]

theorem scan_test (h : Scanning x k 0x203fb0 y)
    (reg : x.regs[12] = a) (buf : Buffer a) (hk : k < 256) :
    Cert 2 y (Scanning x k
      (if memLoad x.ram (a+bump k) 8 = 0x2f then 0x203fb7 else 0x203fc8)) := by
  have base := (h.rest 12 (by decide) (by decide)).trans reg
  apply Cert.atPc h.pc
  slot_step ip203fb0 with [Direct.Form.cmpMem8Imm8X,Direct.Form.memCmp,
    Direct.Form.memCmpByte,h.index,base,h.ram]
  · exact buf.input hk
  refine Cert.jcc ip203fb5 0x203fc8 0x203fb7 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,h.index,h.rest,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,neq_branch]
  simp

theorem scan_next (h : Scanning x k 0x203fb7 y) (lt : k+1 < 256) :
    Cert 3 y (Scanning x (k+1) 0x203fb0) := by
  apply Cert.atPc h.pc
  slot_step ip203fb7 with [h.index,bump_next]
  slot_step ip203fba with [bump_next]
  refine Cert.jcc ip203fc1 0x203fb0 0x203fc3 (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,by simp,?_,h.ram⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    exact (bump_branch (limit := 256) (k+1) (by omega) (by decide) _ _).trans
      (ite_eq_right (Nat.ne_of_lt lt))
  · intro l hl free
    have ne : 1 ≠ l := fun eq => free (by simp [eq])
    simpa [ne] using h.rest l hl free

theorem scan_loop (h : Scanning x k 0x203fb0 y)
    (reg : x.regs[12] = a) (buf : Buffer a) (run : Slashes x.ram a k r) :
    Cert (5*(r-k)+2) y (Scanning x r 0x203fc8) := by
  suffices ∀ fuel, r ≤ k+fuel → Cert (5*(r-k)+2) y (Scanning x r 0x203fc8) from
    this r (by omega)
  intro fuel
  induction fuel generalizing y k with
  | zero =>
    intro bound
    have le := run.le
    have eq : k = r := by omega
    subst k
    have step := scan_test h reg buf run.small
    rw [ite_eq_right run.stop] at step
    simpa using step
  | succ fuel ih =>
    intro bound
    have le := run.le
    have lim := run.small
    have step := scan_test h reg buf (by omega)
    by_cases same : k = r
    · subst k
      rw [ite_eq_right run.stop] at step
      simpa using step
    have lt : k < r := by omega
    rw [ite_eq_left (run.run k (Nat.le_refl _) lt)] at step
    rw [show 5*(r-k)+2 = 2+(3+(5*(r-(k+1))+2)) by omega]
    refine step.bind fun _ branch => ?_
    refine (scan_next branch (by omega)).bind fun _ next => ?_
    exact ih next (run.tail lt) (by omega)

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
