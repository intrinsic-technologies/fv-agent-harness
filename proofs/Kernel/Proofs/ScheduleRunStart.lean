import Kernel.Proofs.ScheduleRunSites
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.Schedule
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3400000

def firstStack (x : View) :=
  memStore (memStore (memStore x.ram 0x123ffc8 0x208162#64)
    0x123ff48 0x2071e4#64) 0x123ff40 x.regs[5]

theorem firstStack_frame (x : View) :
    Frame (fun p => ¬Window 0x123ff40 16 p ∧ ¬Window 0x123ffc8 8 p)
      x.ram (firstStack x) := by
  unfold firstStack
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _
    (Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_) (by decide) ?_) (by decide) ?_
  all_goals simp only [Window,BitVec.reduceToNat]; intros; omega

structure First (x y : View) : Prop where
  pc : y.pc = 0x2020a5
  sp : y.regs[4] = 0x123ff48
  arg : y.regs[7] = 0x123ff50
  keep : KeepsRegs [4,7] x.regs y.regs
  fl : y.flags = x.flags
  ram : y.ram = firstStack x

theorem start {x : View} (pc : x.pc = 0x20815d) (sp : x.regs[4] = 0x123ffd0) :
    Cert 7 x (First x) := by
  apply Cert.atPc pc
  schedule_start [sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl,?_⟩
  · simp
  · simp
  · intro j hj keep
    simp at keep
    by_cases bp : j = 5
    · subst j
      direct_readback [sp]
    · simp [Ne.symm keep.1,Ne.symm keep.2,Ne.symm bp]
  · simp [firstStack]

def pickStack (x : View) :=
  memStore (memStore (memStore (memStore (memStore (memStore x.ram
    0x123ff40 x.regs[5]) 0x123ff38 x.regs[15]) 0x123ff30 x.regs[14])
    0x123ff28 x.regs[12]) 0x123ff20 x.regs[3]) 0x123ff18 0x201f43#64

theorem pickStack_frame (x : View) :
    Frame (fun p => ¬Window 0x123ff18 48 p) x.ram (pickStack x) := by
  direct_frame [pickStack]

structure Pick (x y : View) : Prop where
  pc : y.pc = 0x208510
  tf : y.regs[3] = 0x123ff50
  sp : y.regs[4] = 0x123ff18
  bp : y.regs[5] = 0x123ff40
  keep : KeepsRegs [3,4,5] x.regs y.regs
  fl : y.flags = x.flags
  ram : y.ram = pickStack x

theorem call_pick {x : View} (pc : x.pc = 0x201f30) (sp : x.regs[4] = 0x123ff48)
    (tf : x.regs[7] = 0x123ff50) : Cert 8 x (Pick x) := by
  apply Cert.atPc pc
  schedule_call [sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl,?_⟩
  · simp [tf]
  · simp
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]
  · simp [pickStack]

end Kernel.Proofs.Direct.Schedule
