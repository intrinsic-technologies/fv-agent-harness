import Kernel.Proofs.UserInstrEffects
import Kernel.Proofs.UserInstrOperandState
import Kernel.Proofs.UserAccessRequest

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable [inst : Bindings] {s : BusCpu} {i : Fin 16} {esc keep : Bool} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j : Nat}

theorem Opcode.memory (op : Opcode i s esc c ip x n j keep) (d : DecoderState inst i s)
    (u : Regs) (safe : SafeFlags s.RFLAGS u.flags) (e : MemEffect)
    (confined : UserAccess.Confined i e.stores) (resume : ResumeOK s (e.result u keep s))
    (run : ∀ z, Prefix.Variant i s z →
      (decoder esc ip c).run (afterFetches z n) = some (.ok (),u.apply (e.apply z))) :
    FullReplay i s := by
  have execute (z : BusCpu) (v : Prefix.Variant i s z) :
      Fetch_And_Execute.run z = some (.ok (),e.result u keep z) := by
    rw [op.ok v (run z v),e.completed]
  refine ⟨.ok (),_,execute s (.self i s),
    e.success u keep d.ready d.mode.lma safe confined resume,?_⟩
  intro st m es eq _
  have v : Prefix.Variant i s (perturb s st m es) := ⟨st,m,es,eq,rfl⟩
  exact ⟨_,execute _ v,e.replay u keep confined s st m es,
    e.success u keep (d.ready.variant v) d.mode.lma safe confined resume⟩

theorem Opcode.memoryException (op : Opcode i s esc c ip x n j keep) (d : DecoderState inst i s)
    (u : Regs) (safe : SafeFlags s.RFLAGS u.flags) (e : MemEffect)
    (confined : UserAccess.Confined i e.stores) (info : Exception_Info)
    (hw : UserFault.Hardware info.vector) (ne : info.vector ≠ 1)
    (run : ∀ z, Prefix.Variant i s z → (decoder esc ip c).run (afterFetches z n) =
      some (.error (.raised (.Exception_Info info)),u.apply (e.apply z))) :
    FullReplay i s := by
  have execute (z : BusCpu) (v : Prefix.Variant i s z) :
      Fetch_And_Execute.run z =
        some (.error (.raised (.Exception_Info info)),e.result u true z) :=
    op.error v (run z v)
  refine ⟨_,_,execute s (.self i s),e.exception u d.ready safe confined info hw ne,?_⟩
  intro st m es eq _
  have v : Prefix.Variant i s (perturb s st m es) := ⟨st,m,es,eq,rfl⟩
  exact ⟨_,execute _ v,e.replay u true confined s st m es,
    e.exception u (d.ready.variant v) safe confined info hw ne⟩

theorem Opcode.memoryFault (op : Opcode i s esc c ip x n j keep) (d : DecoderState inst i s)
    (u : Regs) (safe : SafeFlags s.RFLAGS u.flags) (e : MemEffect)
    (confined : UserAccess.Confined i e.stores) {err : Prefix.Error} (fault : UserAccess.DataFault err)
    (run : ∀ z, Prefix.Variant i s z →
      (decoder esc ip c).run (afterFetches z n) = some (.error err,u.apply (e.apply z))) :
    FullReplay i s := by
  obtain ⟨info,rfl,hw,ne⟩ := fault.hardware
  exact op.memoryException d u safe e confined info hw ne run

end Kernel.Proofs.Direct.UserInstr
