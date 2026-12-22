import Kernel.Proofs.PrepCopySimdRegs
import Kernel.Proofs.FxStateUserInstrAfter
import X86Proofs.Core.Gpr

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x b : BitVec 8} {keep : Bool}

namespace FxMove

theorem Loaded.sets {op : Opcode i s true c ip x n j keep} {target : Addr}
    {act : Fx.Action Unit} (d : DecoderState inst i s) (canon : Canonical target)
    (body : Fx.Sets target act) : Loaded op k act := by
  intro decode
  let u := dataAccess (afterFetches s k) "load"
  let e : MemEffect := ⟨u.oracle,["load"],[]⟩
  refine body.afterRead op d u e (.refl _) id (by intro _ h; cases h) canon ?_
  intro z v
  rw [decode z v]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem Selected.gpr32 {op : Opcode i s true c ip x n j keep} (d : DecoderState inst i s)
    (r : BitVec 5) {f : BitVec 32 → Fx.Action Unit} (cont : ∀ val, Selected op k (f val)) :
    Selected op k (Read_GPR r 32 >>= f) := by
  refine Selected.step (s.GPR[gprIndex r].setWidth 32) ?_ (cont _)
  intro z v
  rw [readGPR32_run _ _ (d.mode.after v k)]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem Selected.gpr64 {op : Opcode i s true c ip x n j keep} (d : DecoderState inst i s)
    (r : BitVec 5) {f : BitVec 64 → Fx.Action Unit} (cont : ∀ val, Selected op k (f val)) :
    Selected op k (Read_GPR r 64 >>= f) := by
  refine Selected.step s.GPR[gprIndex r] ?_ (cont _)
  intro z v
  rw [readGPR64_run _ _ (d.mode.after v k)]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

end FxMove
end Kernel.Proofs.Direct.UserInstr
