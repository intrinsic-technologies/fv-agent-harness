import Kernel.Proofs.FsSyscallSeekLookup
import Kernel.Proofs.DwordCompareWriteKind
import Kernel.Proofs.PrepMapSeekChoice

namespace Kernel.Proofs.Direct.SlotModel.SysSeek.Body
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open DwordCompare.Write (row)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {k : Fin 128}

theorem avoid_high {a : Addr} {n : Nat} {v : BitVec n}
    (mac : Separate a (n/8) 0x62a9c6 6) (flag : Separate a (n/8) 0x62a9d8 4)
    (check : decide (0x222ae0 ≤ a.toNat ∧ a.toNat + n/8 ≤ 2^64) = true) :
    Avoids ReleaseAll (Write.store a v).journal := by
  obtain ⟨lo,hi⟩ := of_decide_eq_true check
  refine .store (.store mac flag) ?_ hi
  rintro p hp (⟨j,role⟩ | ⟨q,_,used⟩)
  · have := j.isLt
    unfold Window at hp role
    omega
  · have := q.isLt
    unfold BootRow Window at hp used
    omega

theorem or_je (af : Bool) (a b : Addr) : condHolds 4 (orSpec af a b).2 = (a ||| b == 0) := rfl

structure Pushed (x y : View) : Prop where
  pc : y.pc = 0x202b75
  sp : y.regs[4] = 0x123ff10
  bp : y.regs[5] = 0x123ff10
  keep : KeepsRegs [4,5] x.regs y.regs
  ram : y.ram = memStore x.ram 0x123ff10 x.regs[5]

theorem push (pc : x.pc = 0x202b71) (sp : x.regs[4] = 0x123ff18) : Cert 2 x (Pushed x) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202b71 rfl unchanged) with [sp]
  · slot_guard [sp]
  · exact avoid_high (by decide) (by decide) (by decide)
  slot_avoid_step (mark _ _ ip202b72 rfl unchanged) with [sp]
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,?_,by simp⟩
  intro t ht keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

structure Kind (x : View) (k : Fin 128) (y : View) : Prop where
  pc : y.pc = if ofKind x.ram k.val = 1 then 0x202b97 else 0x202b7d
  di : y.regs[7].setWidth 32 = ofKind x.ram k.val
  keep : KeepsRegs [7] x.regs y.regs
  ram : y.ram = x.ram

theorem loadKind (pc : x.pc = 0x202b75) (ptr : x.regs[6] = ofileAddr k.val) :
    Cert 3 x (Kind x k) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202b75 rfl unchanged) with [ptr]
  · exact ((row k).sub 4 4 (by decide)).mono fun _ => Workspace.input
  slot_avoid_step (mark _ _ ip202b78 rfl unchanged) with []
  refine AvoidCert.jcc (mark _ _ ip202b7b rfl unchanged) 0x202b97 0x202b7d
    (by decide) (by decide) (by decide) rfl (.done ?_)
  refine ⟨?_,by simp [ofKind],?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_je,beq_iff_eq]
    rfl
  intro j hj free
  simp at free
  simp [Ne.symm free]

theorem invalidRet (pc : x.pc = 0x202b51) (sp : x.regs[4] = 0x123ff18)
    (top : memLoad x.ram 0x123ff18 64 = 0x200cae) :
    Cert 4 x (fun y => y.pc = 0x200cae ∧ y.regs[4] = 0x123ff20 ∧
      KeepsRegs [4,7] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202b51 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip202b53 rfl unchanged) with [PrepCert.Form.testBytesX,
    PrepParams.low_byte]
  refine AvoidCert.jcc (mark _ _ ip202b56 rfl unchanged) 0x202b71 0x202b58
    (by decide) (by decide) (by decide) rfl ?_
  rw [StatusFlags.ofRFLAGS_store]
  refine AvoidCert.retTo (mark _ _ ip202b58 rfl unchanged) 0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · simpa [sp] using top
  apply AvoidCert.done
  refine ⟨rfl,by simp [sp],?_,rfl⟩
  intro t ht keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

theorem popRet (pc : x.pc = 0x202b95) (sp : x.regs[4] = 0x123ff10)
    (top : memLoad x.ram 0x123ff18 64 = 0x200cae) :
    Cert 2 x (fun y => y.pc = 0x200cae ∧ y.regs[4] = 0x123ff20 ∧
      y.regs[5] = memLoad x.ram 0x123ff10 64 ∧ KeepsRegs [4,5] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202b95 rfl unchanged) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (mark _ _ ip202b96 rfl unchanged) 0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · simpa [sp] using top
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,?_,rfl⟩
  intro t ht keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

theorem other (pc : x.pc = 0x202b7d) :
    Cert 3 x (fun y => y.pc = (if x.regs[7].setWidth 32 = 2 then 0x202b89 else 0x202b95) ∧
      y.regs[0] = SysSeek.unseekable ∧ KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202b7d rfl unchanged) with []
  slot_avoid_step (mark _ _ ip202b84 rfl unchanged) with []
  refine AvoidCert.jcc (mark _ _ ip202b87 rfl unchanged) 0x202b95 0x202b89
    (by decide) (by decide) (by decide) rfl (.done ?_)
  refine ⟨?_,by simp [SysSeek.unseekable],?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,neq_branch,Bool.not_eq_true',beq_eq_false_iff_ne,ite_not]
    rfl
  intro j hj free
  have ne : 0 ≠ j := fun e => free (by simp [e])
  simp [ne]

theorem directory (pc : x.pc = 0x202b89) :
    Cert 3 x (fun y => y.pc = (if x.regs[1] ||| x.regs[2] = 0 then 0x202bb5 else 0x202b95) ∧
      y.regs[0] = SysSeek.invalid ∧ KeepsRegs [0,1] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202b89 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip202b90 rfl unchanged) with [Direct.Form.or64]
  refine AvoidCert.jcc (mark _ _ ip202b93 rfl unchanged) 0x202bb5 0x202b95
    (by decide) (by decide) (by decide) rfl (.done ?_)
  refine ⟨?_,by simp [SysSeek.invalid],?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,or_je,beq_iff_eq]
    change (if (x.regs[1] ||| x.regs[2]) = 0 then (0x202bb5 : Addr) else 0x202b95) = _
    simp
  intro j hj free
  simp at free
  simp [Ne.symm free.1,Ne.symm free.2]

end Kernel.Proofs.Direct.SlotModel.SysSeek.Body
