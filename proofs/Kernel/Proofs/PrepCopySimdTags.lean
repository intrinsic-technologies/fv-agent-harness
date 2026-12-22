import Kernel.Proofs.PrepCopySimdMmx
import Kernel.Proofs.FxStateUserInstrVector
import Kernel.Proofs.FxStateUserInstrSuccess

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
variable {op : Opcode i s true c ip x n j keep} {target : Addr}

theorem stored (d : DecoderState inst i s) (canon : Canonical target) : Stored op k target := by
  intro ops confined decode
  let t := {UserAccess.afterStore (prepared s k target) ops with FP87_Tag_Word := 0}
  let eff : MemEffect := ⟨t.oracle,["store"],ops⟩
  refine Fx.success_replay op d t eff (.refl _) id confined canon ?_
  intro z v
  rw [decode z v]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem Tagged.store (d : DecoderState inst i s) {seg : Segment} {a pa : Addr}
    (hs : UserAccess.SegmentOK seg a pa) (canon : Canonical target)
    {size : Nat} (w : UserAccess.Width size)
    (value : BitVec size) (alignment : Memory_Alignment_Type) (nt : Bool) :
    Tagged op k target (do
      Logical_Mem_Write (size := size) seg a value alignment false false .Memory_Type_Unknown nt
      FP87_Tag_Word.assign (← Std.Bits.Zero 16)) :=
  Tagged.access d hs w value alignment nt (stored d canon)

end FxMove
end Kernel.Proofs.Direct.UserInstr
