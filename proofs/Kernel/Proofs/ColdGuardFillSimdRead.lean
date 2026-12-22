import Kernel.Proofs.ColdGuardFillSimdSelect
import Kernel.Proofs.ColdGuardFillSimdRegisters
import Kernel.Proofs.PrepCopySimdMmx
import Kernel.Proofs.FxStateUserInstrRead

namespace Kernel.Proofs.Direct.UserInstr.Packed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
open FxMove (Selected)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr}
  {c : Instruction_Context} {x : BitVec 8} {n j k : Nat} {keep : Bool}

theorem Binary.mmRead (f : Binary) (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (md : BitVec 2) (reg rm : BitVec 3) (hm : md ≠ 3) :
    Selected op k (f.mmMem (BitVec.add ip 2#64) c md reg rm) := by
  unfold Binary.mmMem
  refine Selected.address d hm (fun _ _ next _ _ l canon which => ?_)
  refine Selected.mmx reg (fun a => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  unfold mmCheck
  iterate 4 apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.checkPending d
  intro sel
  exact Fx.Selected.read (op := op) (k := l) (N := 64) sel d hs
    (by unfold UserAccess.Width; decide) canon (fun b => f.mmFinish_sets next reg (Runtime.BitSlice.get a 0 64) b)

theorem Binary.xxRead (f : Binary) (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (md : BitVec 2) (reg rm : BitVec 3) (hm : md ≠ 3) :
    Selected op k (f.xxMem (BitVec.add ip 2#64) c md reg rm) := by
  unfold Binary.xxMem
  refine Selected.address d hm (fun _ _ next _ _ l canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun a => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  unfold xxCheck
  iterate 3 apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  intro sel
  exact Fx.Selected.read (op := op) (k := l) (N := 128) sel d hs
    (by unfold UserAccess.Width; decide) canon (fun b => f.xxFinish_sets op.legacy next reg a b)

theorem Binary.replay (f : Binary) (both : Bool) (dispatch : Dispatch x (f.decodeMode both))
    (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  rcases f.selected both dispatch op d with done | ⟨b,k,mm,run⟩
  · exact done
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  unfold Binary.action at run
  dsimp only at run
  split at run
  · split at run
    · rename_i h
      rw [h] at run
      exact (f.xxReg_sets op.legacy _ _ _).replay op d next k run
    · rename_i h
      exact f.xxRead op d extra _ _ _ h run
  · split at run
    · split at run
      · exact (f.mmReg_sets _ c _ _).replay op d next k run
      · rename_i h
        exact f.mmRead op d extra _ _ _ h run
    · exact disabled both op run

end Kernel.Proofs.Direct.UserInstr.Packed
