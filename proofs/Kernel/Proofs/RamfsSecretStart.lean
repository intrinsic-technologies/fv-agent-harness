import Kernel.Proofs.RamfsJournalSites
import Kernel.Proofs.RamfsNames
import Kernel.Proofs.Fill

namespace Kernel.Proofs.Direct.Ramfs
open NicExec (GuardCert)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

structure SecretFilling (x y : View) : Prop where
  call : Fill.Caller 0x123ff80 0x203889 0x224b48 0x2068 y
  zero : Fill.value y = 0
  unused : y.regs[12] = 0
  offset : y.regs[13] = 0x2068
  base : y.regs[14] = 0x224b48
  keep : KeepsRegs [2,4,6,7,12,13,14] x.regs y.regs
  mem : y.ram = memStore x.ram 0x123ff88 0x203889#64

variable {x y z : View}

theorem secretCall (pc : x.pc = 0x203860) (sp : x.regs[4] = 0x123ff90)
    (bx : x.regs[3] = 1) (vacant : memLoad x.ram 0x224b48 64 = 0) :
    GuardCert 9 x (SecretFilling x) := by
  have empty : memLoad x.ram 0x224b48#64 64 = 0#64 := vacant
  apply GuardCert.atPc pc
  journal_rf_secret_test [bx,empty]
  journal_rf_secret_call [sp]
  apply GuardCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,by decide,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · simp [sp]
  · simp
  · simp [bump]
  · intro _
    direct_bounds
  · direct_bounds
  · intro _
    decide
  · simp [sp,word64_at]
  · simp [Fill.value,Form.xor_self] <;> rfl
  · simp
  · simp
  · simp
  · intro j hj keep
    simp at keep
    simp (disch := omega)
  · simp [sp]

structure SecretCleared (x y : View) : Prop where
  pc : y.pc = 0x203889
  sp : y.regs[4] = 0x123ff90
  unused : y.regs[12] = 0
  offset : y.regs[13] = 0x2068
  base : y.regs[14] = 0x224b48
  keep : KeepsRegs [0,1,2,4,6,7,12,13,14] x.regs y.regs
  num : memLoad y.ram 0x4292e0 64 = 2
  clear : Bytes y.ram 0x224b48 0x2068 (fun _ => 0)
  frame : Frame (fun p => ¬ Window 0x123ff80 16 p ∧ ¬ Window 0x224b48 0x2068 p) x.ram y.ram

theorem secretCleared (a : SecretFilling x y)
    (b : Fill.Post 0x123ff80 0x203889 0x224b48 0x2068 y z)
    (num : memLoad x.ram 0x4292e0 64 = 2) : SecretCleared x z := by
  have before : Frame (fun p => ¬ Window 0x123ff80 16 p) x.ram y.ram := by
    rw [a.mem]
    direct_frame []
  have frame : Frame (fun p => ¬ Window 0x123ff80 16 p ∧ ¬ Window 0x224b48 0x2068 p)
      x.ram z.ram := by
    refine (before.mono (fun _ h => h.1)).trans (b.frame.mono ?_)
    intro p hp
    refine ⟨hp.2,?_⟩
    change ¬ Window 0x123ff80 8 p
    unfold Window at *
    omega
  refine ⟨b.pc,b.sp,(b.regs 12 (by decide) (by decide)).trans a.unused,
    (b.regs 13 (by decide) (by decide)).trans a.offset,
    (b.regs 14 (by decide) (by decide)).trans a.base,?_,?_,?_,frame⟩
  · exact (a.keep.mono (by simp)).trans (b.regs.mono (by simp))
  · rw [frame.load,num]
    simp [Inside,Window]; intros; omega
  · have h := b.filled
    rw [a.zero] at h
    exact h

end Kernel.Proofs.Direct.Ramfs
