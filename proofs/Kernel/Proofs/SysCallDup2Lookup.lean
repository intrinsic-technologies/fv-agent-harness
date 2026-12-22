import Kernel.Proofs.SysCallDup2Sites
import Kernel.Proofs.ColdGuardSlotFcntlLookup

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (lookupResult lookupCost status status_eq
  file slot_inside)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x : View} {p : Fin 16}

structure Checked (x : View) (next ax : Addr) (y : View) : Prop where
  pc : y.pc = next
  result : y.regs[0] = ax
  regs : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = x.ram

theorem checkBound (pc : x.pc = 0x202df0) :
    Cert 3 x (Checked x (if 31 < x.regs[6].toNat then 0x202e1a else 0x202dfd) (-9)) := by
  apply Cert.atPc pc
  slot_step ip202df0 with []
  slot_step ip202df7 with []
  refine Cert.jcc ip202dfb 0x202e1a 0x202dfd (by decide) rfl (by decide) rfl ?_
  apply Cert.done
  refine ⟨?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_ja,decide_eq_true_eq,BitVec.reduceToNat]
    rfl
  · simp
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1]

theorem checkWord (pc : x.pc = 0x202dfd) (arg : x.regs[7] = procAddr p)
    (small : x.regs[6].toNat < 32) :
    Cert 7 x (Checked x 0x202e1a (status (file x.ram p x.regs[6]))) := by
  have safe := (slot_inside p _ small).mono (fun _ => Workspace.input)
  apply Cert.atPc pc
  slot_step ip202dfd with []
  slot_step ip202e02 with [Direct.RandomRun.addLoad32,arg]
  · exact safe
  slot_step ip202e09 with []
  slot_step ip202e0b with [Direct.WordCompare.regImm8]
  slot_step ip202e0f with [Direct.PrepCert.Form.setByte,Direct.PrepParams.byteWrite]
  slot_step ip202e12 with []
  slot_step ip202e16 with []
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp only [Vector.getElem_set_self]
    exact status_eq x.ram (slotAddr (procAddr p) x.regs[6])
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2]

def next (ax : Addr) : Addr := if ax = 0 then 0x202e20 else 0x202e1f

theorem testResult (pc : x.pc = 0x202e1a) :
    Cert 2 x (fun y => y.pc = next x.regs[0] ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip202e1a with []
  refine Cert.jcc ip202e1d 0x202e20 0x202e1f (by decide) rfl (by decide) rfl ?_
  refine .done ⟨?_,rfl,rfl⟩
  simp only [next,StatusFlags.ofRFLAGS_store,Direct.Form.test_equal,beq_iff_eq]

theorem lookup (pc : x.pc = 0x202df0) (arg : x.regs[7] = procAddr p) :
    Cert (lookupCost x) x (Checked x (next (lookupResult p x)) (lookupResult p x)) := by
  have first : Cert (3 + (if 31 < x.regs[6].toNat then 0 else 7)) x
      (Checked x 0x202e1a (lookupResult p x)) := by
    refine (checkBound pc).bind ?_
    intro y h
    have ip := h.pc
    unfold lookupResult
    by_cases bad : 31 < x.regs[6].toNat
    · rw [ite_eq_left bad] at ip
      rw [ite_eq_left bad,ite_eq_left bad]
      exact .done ⟨ip,h.result,h.regs,h.ram⟩
    · rw [ite_eq_right bad] at ip
      rw [ite_eq_right bad,ite_eq_right bad]
      have fd := h.regs 6 (by decide) (by decide)
      have w := checkWord ip ((h.regs 7 (by decide) (by decide)).trans arg)
        (by rw [fd]; omega)
      rw [fd,h.ram] at w
      exact w.weaken fun _ r => ⟨r.pc,r.result,h.regs.trans r.regs,r.ram.trans h.ram⟩
  refine first.bind fun y h => (testResult h.pc).weaken ?_
  rintro z ⟨ip,reg,mem⟩
  exact ⟨by rw [ip,h.result],by rw [reg,h.result],by rw [reg]; exact h.regs,mem.trans h.ram⟩

theorem newBound (pc : x.pc = 0x202e20) :
    Cert 3 x (Checked x (if 31 < x.regs[2].toNat then 0x202e1f else 0x202e2d) (-9)) := by
  apply Cert.atPc pc
  slot_step ip202e20 with []
  slot_step ip202e27 with []
  refine Cert.jcc ip202e2b 0x202e1f 0x202e2d (by decide) rfl (by decide) rfl ?_
  apply Cert.done
  refine ⟨?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_ja,decide_eq_true_eq,BitVec.reduceToNat]
    rfl
  · simp
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1]

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
