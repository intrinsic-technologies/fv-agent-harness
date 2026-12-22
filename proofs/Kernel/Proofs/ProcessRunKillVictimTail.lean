import Kernel.Proofs.ProcessRunKillScan
import Kernel.Proofs.PrepMsrKillReply

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtSchedule AnswerWords OrdinaryAt CallFrame)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {z u : View}

theorem victimReturn (pc : z.pc = 0x201e09) (sp : z.regs[4] = 0x123fee0) :
    SysTransition.History.Safe.Proof 8 z (fun u => u.pc = 0x201e40 ∧ u.regs[4] = 0x123fee8 ∧
      u.regs[0] = 0 ∧ u.ram = z.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e09 rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e0b rfl sameMx) with []
  refine AvoidCert.jump (stamp _ _ SlotModel.ProcessKill.ip201e0d rfl sameMx) 0x201e20
    (by decide) (by decide) rfl ?_
  refine AvoidCert.bind (k := 2) (scanAnswer rfl (by simp)) fun v ⟨vpc,v14,vkeep,vram⟩ => ?_
  have v0 : v.regs[0] = 0 := by
    rw [vkeep 0 (by decide) (by decide)]
    simp
  have v4 : v.regs[4] = 0x123fee0 := by
    rw [vkeep 4 (by decide) (by decide)]
    simpa using sp
  apply AvoidCert.atPc vpc
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e39 rfl sameMx) with [v14,v0]
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e3c rfl sameMx) with [v4]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simp
  · simp
  · simpa using vram

theorem victimPops {y : View} (pc : u.pc = 0x201e40) (sp : u.regs[4] = 0x123fee8)
    (words : Kernel.Proofs.Direct.UserCopy.Words 0x123fee8 0x200cae y u.ram) :
    SysTransition.History.Safe.Proof 7 u (Kernel.Proofs.Direct.UserCopy.Returned 0x123fee8 0x200cae y u) := by
  have w0 : memLoad u.ram 0x123fee8 64 = y.regs[3] := words.bx
  have w8 : memLoad u.ram 0x123fef0 64 = y.regs[12] := words.r12
  have w16 : memLoad u.ram 0x123fef8 64 = y.regs[13] := words.r13
  have w24 : memLoad u.ram 0x123ff00 64 = y.regs[14] := words.r14
  have w32 : memLoad u.ram 0x123ff08 64 = y.regs[15] := words.r15
  have w40 : memLoad u.ram 0x123ff10 64 = y.regs[5] := words.bp
  have w48 : memLoad u.ram 0x123ff18 64 = 0x200cae := words.target
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e40 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e41 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e43 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e45 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e47 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e49 rfl sameMx) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (stamp _ _ SlotModel.ProcessKill.ip201e4a rfl sameMx)
    0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · first | exact w48 | simpa [sp] using w48
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,rfl,rfl⟩
  · simp
  · simpa [sp] using w0
  · simpa [sp] using w8
  · simpa [sp] using w16
  · simpa [sp] using w24
  · simpa [sp] using w32
  · simpa [sp] using w40
  · intro t ht keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2.1,Ne.symm keep.2.2.2.1,
      Ne.symm keep.2.2.2.2.1,Ne.symm keep.2.2.2.2.2.1,Ne.symm keep.2.2.2.2.2.2]

theorem victimTail {s : TraceStates} {j : Nat} {p : Fin 16} {x y : View}
    (args : OrdinaryAt s j p x y) (saved : Kill.Saved p x y z.ram)
    (ready : Kill.stateWord z.ram p = 1) (pc : z.pc = 0x201e09) (sp : z.regs[4] = 0x123fee0) :
    SysTransition.History.Safe.Proof (8 + (7 + 14)) z (fun t => AtSchedule t ∧
      AnswerWords p x 0 t.ram ∧ CallFrame p z.ram t.ram) := by
  refine AvoidCert.bind (victimReturn pc sp) fun u ⟨upc,usp,u0,uram⟩ => ?_
  have words : Kernel.Proofs.Direct.UserCopy.Words 0x123fee8 0x200cae y u.ram := by
    rw [uram]
    exact saved.pops
  refine AvoidCert.bind (victimPops upc usp words) fun w out => ?_
  have sv : Kill.Saved p x y u.ram := by
    rw [uram]
    exact saved
  have rd : Kill.stateWord u.ram p = 1 := by
    rw [uram]
    exact ready
  refine (Kill.replyProof args sv rd u0 out).weaken fun t ⟨sched,ans,fr⟩ => ⟨sched,ans,?_⟩
  rw [out.mem,uram] at fr
  exact fr

end Kernel.Proofs.Direct.SlotModel.ProcessKill
