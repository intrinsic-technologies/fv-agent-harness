import Kernel.Proofs.ProcessPipeCallSilent

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop} {K : Addr → Prop}
  {J : Addr → UInt8 → Prop} {x : View} {j n : Nat}
  {b a start : PlatformState} {p : Fin 16}

structure HeadValue (p : Fin 16) (n : Nat) (x y : View) : Prop where
  pc : y.pc = 0x20265b
  regs : KeepsRegs [0] x.regs y.regs
  value : y.regs[0].setWidth 32 = Pipe.newHead p n x.ram
  ram : y.ram = x.ram

theorem headValuePlan (avoid : ReadAvoid K p)
    (handler : Trap.Handler w e sig) (safe : Direct.HighCert.Protects w J)
    (cur : ReadCursor w e sig b start j x a) (ip : x.pc = 0x20264f)
    (reg : x.regs[12] = Pipe.countAddr p) (len : x.regs[3] = bump n) :
    Resume.PlanCost e sig (ConsumeCheck C K J w e sig b p) 3 j a
      (fun t c => ∃ y, ReadCursor w e sig b start t y c ∧ HeadValue p n x y) := by
  let load := Direct.RandomRun.load32X 0x41 0 (.sib 12 none 0 (.d8 0xfc))
  have guard : load.guard x := by
    tame_regs [load,Direct.RandomRun.load32X,reg,Pipe.head_back]
    exact (Pipe.head_inside p).mono fun _ => SlotModel.Workspace.input
  refine Resume.PlanCost.bind (m := 2) (silentRead avoid handler safe ip20264f
    (StackCopy.tame_auto ip20264f rfl StackCopy.mxField_rfl)
    (by decide) (by decide) cur ip guard (fun _ => rfl)) ?_
  rintro l d ⟨v,loaded⟩
  let x₁ := (load.eval x v).apply x
  have pc₁ : x₁.pc = 0x202654 := by
    change x.pc + 5 = _
    rw [ip]
    rfl
  refine Resume.PlanCost.bind (m := 1) (silentRead avoid handler safe ip202654
    (StackCopy.tame_auto ip202654 rfl StackCopy.mxField_rfl)
    (by decide) (by decide) loaded pc₁ trivial (fun _ => rfl)) ?_
  rintro i f ⟨u,added⟩
  let x₂ := ((Direct.PrepMap.add32 0xd8).eval x₁ u).apply x₁
  have pc₂ : x₂.pc = 0x202656 := by
    change x₁.pc + 2 = _
    rw [pc₁]
    rfl
  refine (silentRead (C := C) avoid handler safe ip202656
    (StackCopy.tame_auto ip202656 rfl StackCopy.mxField_rfl)
    (by decide) (by decide) added pc₂ trivial (fun _ => rfl)).weaken ?_
  rintro t c ⟨r,afterMask⟩
  let y := ((Direct.PrepPci.andEax 0xfff).eval x₂ r).apply x₂
  refine ⟨y,afterMask,?_,?_,?_,rfl⟩
  · change x₂.pc + 5 = _
    rw [pc₂]
    rfl
  · intro i hi keep
    have ne : 0 ≠ i := fun h => keep (by simp [h])
    tame_regs [y,x₂,x₁,load,Direct.PrepPci.andEax,Direct.PrepMap.add32,
      Direct.RandomRun.load32X,ne]
  · tame_regs [y,x₂,x₁,load,Direct.PrepPci.andEax,Direct.PrepMap.add32,Direct.RandomRun.load32X,
      Pipe.and_value,Pipe.low32,Pipe.narrow,reg,len,Pipe.head_back,Pipe.newHead,Pipe.head]

end Kernel.Proofs.Direct.SlotModel.SysTransition
