import Kernel.Proofs.FamilyVectorIOWriteStack
import Kernel.Proofs.FamilyVectorIOPlanPost

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.StackCopy (SCert bool_true_rfl)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {f y : View} {n : Addr}

structure Out (v : Addr) (f z : View) : Prop where
  pc : z.pc = 0x202a9f
  r12 : z.regs[12] = v
  sp : z.regs[4] = f.regs[4]
  ram : z.ram = f.ram

structure Next (f z : View) : Prop where
  pc : z.pc = 0x202a30
  bx : z.regs[3] = f.regs[3] - 1
  r14 : z.regs[14] = f.regs[14] + 16
  r13 : z.regs[13] = f.regs[13] + f.regs[0]
  keep : KeepsRegs [0,1,2,3,13,14] f.regs z.regs
  ram : z.ram = f.ram

theorem shortJumpK (pc : y.pc = 0x202a6b) :
    SCert 1 y (fun z => z.pc = 0x202a93 ∧ z.regs = y.regs ∧ z.ram = y.ram) := by
  apply StackCopy.SCert.atPc pc
  exact StackCopy.Rules.jump VectorIO.ip202a6b 0x202a93 (by decide +kernel) (by decide) rfl bool_true_rfl
    (.done ⟨rfl,rfl,rfl⟩)

theorem blockedK (pc : f.pc = 0x202a43) (hv : f.regs[0] = 0x4000000000000000) :
    SCert (3+(7+3)) f (Out (pick f.regs[13] f.regs[0]) f) := by
  refine StackCopy.SCert.bind (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.blockTest pc)
    fun y1 h1 => ?_
  have p1 : y1.pc = 0x202a70 := by rw [h1.1,ite_eq_left hv]
  refine StackCopy.SCert.bind (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.errorPick p1)
    fun y2 h2 => ?_
  refine StackCopy.SCert.weaken
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.finalPick h2.1) fun z h3 => ⟨h3.1,?_,?_,?_⟩
  · rw [h3.2.1,h2.2.2.1,ite_eq_right one_not_two,h2.2.1,h1.2.1 13 (by decide) (by decide),
      h1.2.1 0 (by decide) (by decide)]
  · rw [h3.2.2.1,h2.2.2.2.2.1,h1.2.1 4 (by decide) (by decide)]
  · rw [h3.2.2.2,h2.2.2.2.2.2,h1.2.2]

theorem failedK (pc : f.pc = 0x202a43) (hk : f.regs[0] ≠ 0x4000000000000000)
    (neg : f.regs[0].msb = true) :
    SCert (3+(2+(7+3))) f (Out (pick f.regs[13] f.regs[0]) f) := by
  refine StackCopy.SCert.bind (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.blockTest pc)
    fun y1 h1 => ?_
  have r0 : y1.regs[0] = f.regs[0] := h1.2.1 0 (by decide) (by decide)
  have p1 : y1.pc = 0x202a52 := by rw [h1.1,ite_eq_right hk]
  refine StackCopy.SCert.bind (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.signTest p1)
    fun y2 h2 => ?_
  have p2 : y2.pc = 0x202a70 := by rw [h2.1,r0,ite_eq_left neg]
  refine StackCopy.SCert.bind (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.errorPick p2)
    fun y3 h3 => ?_
  refine StackCopy.SCert.weaken
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.finalPick h3.1) fun z h4 => ⟨h4.1,?_,?_,?_⟩
  · rw [h4.2.1,h3.2.2.1,ite_eq_right one_not_two,h3.2.1,h2.2.1,h1.2.1 13 (by decide) (by decide),r0]
  · rw [h4.2.2.1,h3.2.2.2.2.1,h2.2.1,h1.2.1 4 (by decide) (by decide)]
  · rw [h4.2.2.2,h3.2.2.2.2.2,h2.2.2,h1.2.2]

theorem shortK (pc : f.pc = 0x202a43) (hk : f.regs[0] ≠ 0x4000000000000000)
    (pos : f.regs[0].msb = false) (len : memLoad f.ram f.regs[14] 64 = n)
    (rd : Inside Inputs f.regs[14] 8) (lt : f.regs[0].toNat < n.toNat) :
    SCert (3+(2+(8+(1+3)))) f (Out (f.regs[13] + f.regs[0]) f) := by
  refine StackCopy.SCert.bind (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.blockTest pc)
    fun y1 h1 => ?_
  have r0 : y1.regs[0] = f.regs[0] := h1.2.1 0 (by decide) (by decide)
  have r14 : y1.regs[14] = f.regs[14] := h1.2.1 14 (by decide) (by decide)
  have p1 : y1.pc = 0x202a52 := by rw [h1.1,ite_eq_right hk]
  refine StackCopy.SCert.bind (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.signTest p1)
    fun y2 h2 => ?_
  have p2 : y2.pc = 0x202a57 := by simp [h2.1,r0,pos]
  have m2 : y2.ram = f.ram := h2.2.2.trans h1.2.2
  have q0 : y2.regs[0] = f.regs[0] := by rw [h2.2.1,r0]
  have q14 : y2.regs[14] = f.regs[14] := by rw [h2.2.1,r14]
  refine StackCopy.SCert.bind (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.okLow (n := n) p2
    (by rw [m2,q14]; exact len) (by rw [q14]; exact rd) (by rw [q0]; exact lt)) fun y3 h3 => ?_
  refine StackCopy.SCert.bind (shortJumpK h3.1) fun y4 h4 => ?_
  refine StackCopy.SCert.weaken
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.finalPick h4.1) fun z h5 => ⟨h5.1,?_,?_,?_⟩
  · rw [h5.2.1,h4.2.1,h3.2.1,ite_eq_left two_two,h3.2.2.1,q0,h2.2.1,h1.2.1 13 (by decide) (by decide)]
  · rw [h5.2.2.1,h4.2.1,h3.2.2.2.1 4 (by decide) (by decide),h2.2.1,
      h1.2.1 4 (by decide) (by decide)]
  · rw [h5.2.2.2,h4.2.2,h3.2.2.2.2,m2]

theorem fullK (pc : f.pc = 0x202a43) (hk : f.regs[0] ≠ 0x4000000000000000)
    (pos : f.regs[0].msb = false) (len : memLoad f.ram f.regs[14] 64 = n)
    (rd : Inside Inputs f.regs[14] 8) (ge : n.toNat ≤ f.regs[0].toNat) :
    SCert (3+(2+(8+3))) f (fun z => z.pc = (if f.regs[3] - 1 = 0 then 0x202a8e else 0x202a30) ∧
      z.regs[3] = f.regs[3] - 1 ∧ z.regs[14] = f.regs[14] + 16 ∧
      z.regs[13] = f.regs[13] + f.regs[0] ∧ KeepsRegs [0,1,2,3,13,14] f.regs z.regs ∧
      z.ram = f.ram) := by
  refine StackCopy.SCert.bind (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.blockTest pc)
    fun y1 h1 => ?_
  have r0 : y1.regs[0] = f.regs[0] := h1.2.1 0 (by decide) (by decide)
  have r14 : y1.regs[14] = f.regs[14] := h1.2.1 14 (by decide) (by decide)
  have p1 : y1.pc = 0x202a52 := by rw [h1.1,ite_eq_right hk]
  refine StackCopy.SCert.bind (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.signTest p1)
    fun y2 h2 => ?_
  have p2 : y2.pc = 0x202a57 := by simp [h2.1,r0,pos]
  have m2 : y2.ram = f.ram := h2.2.2.trans h1.2.2
  have q0 : y2.regs[0] = f.regs[0] := by rw [h2.2.1,r0]
  have q14 : y2.regs[14] = f.regs[14] := by rw [h2.2.1,r14]
  refine StackCopy.SCert.bind (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.okHigh (n := n) p2
    (by rw [m2,q14]; exact len) (by rw [q14]; exact rd) (by rw [q0]; exact ge)) fun y3 h3 => ?_
  have k3 : ∀ j (hj : j < 32), j ∉ [1,2,13] → y3.regs[j] = f.regs[j] := by
    intro j hj nj
    rw [h3.2.2.1 j hj nj,h2.2.1]
    exact h1.2.1 j hj (by simp at nj ⊢; exact nj.1)
  refine StackCopy.SCert.weaken
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.advance h3.1)
    fun z h4 => ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [h4.1,k3 3 (by decide) (by decide)]
  · rw [h4.2.2.1,k3 3 (by decide) (by decide)]
  · rw [h4.2.1,k3 14 (by decide) (by decide)]
  · rw [h4.2.2.2.1 13 (by decide) (by decide),h3.2.1,q0,h2.2.1,
      h1.2.1 13 (by decide) (by decide)]
  · intro j hj nj
    simp at nj
    rw [h4.2.2.2.1 j hj (by simp; omega),k3 j hj (by simp; omega)]
  · rw [h4.2.2.2.2,h3.2.2.2,m2]

theorem moreK (pc : f.pc = 0x202a43) (hk : f.regs[0] ≠ 0x4000000000000000)
    (pos : f.regs[0].msb = false) (len : memLoad f.ram f.regs[14] 64 = n)
    (rd : Inside Inputs f.regs[14] 8) (ge : n.toNat ≤ f.regs[0].toNat)
    (rest : f.regs[3] - 1 ≠ 0) : SCert (3+(2+(8+3))) f (Next f) :=
  StackCopy.SCert.weaken (fullK pc hk pos len rd ge) fun _ h =>
    ⟨by rw [h.1,ite_eq_right rest],h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩

theorem lastK (pc : f.pc = 0x202a43) (hk : f.regs[0] ≠ 0x4000000000000000)
    (pos : f.regs[0].msb = false) (len : memLoad f.ram f.regs[14] 64 = n)
    (rd : Inside Inputs f.regs[14] 8) (ge : n.toNat ≤ f.regs[0].toNat)
    (rest : f.regs[3] - 1 = 0) :
    SCert ((3+(2+(8+3)))+(1+3)) f (Out (f.regs[13] + f.regs[0]) f) := by
  refine StackCopy.SCert.bind (fullK pc hk pos len rd ge) fun y1 h1 => ?_
  have p1 : y1.pc = 0x202a8e := by rw [h1.1,ite_eq_left rest]
  refine StackCopy.SCert.bind (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.lastCount p1)
    fun y2 h2 => ?_
  refine StackCopy.SCert.weaken
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.finalPick h2.1) fun z h3 => ⟨h3.1,?_,?_,?_⟩
  · rw [h3.2.1,h2.2.1,ite_eq_left two_two,h2.2.2.1 13 (by decide) (by decide),h1.2.2.2.1]
  · rw [h3.2.2.1,h2.2.2.1 4 (by decide) (by decide),h1.2.2.2.2.1 4 (by decide) (by decide)]
  · rw [h3.2.2.2,h2.2.2.2,h1.2.2.2.2.2]

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
