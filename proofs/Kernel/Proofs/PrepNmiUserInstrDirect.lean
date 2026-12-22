import Kernel.Proofs.PrepNmiUserInstrFlow
import Kernel.Proofs.UserInstrOperands

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j k : Nat} {keep : Bool}

namespace Branch

theorem fetchFault (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    {e : Prefix.Error} (fault : Prefix.Fault e)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some (.error e,afterFetches z k)) : PathReplay i s := by
  obtain ⟨info,rfl,vector⟩ := fault
  exact (FullReplay.fault d.ready k info (vector.imp_right Or.inl)
    (fun z v => op.error v (run z v))).path

theorem locked (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some (.error Prefix.ud,afterFetches z k)) : PathReplay i s :=
  (FullReplay.fault d.ready k ⟨UD_Exception,0,0⟩ (.inr (.inr rfl))
    (fun z v => op.error v (run z v))).path

theorem replayReturn (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (endIP : Addr) (imm : BitVec 16)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some (runRet c endIP (afterFetches z k) imm)) : PathReplay i s := by
  cases lock : c.lock_prefix_present with
  | true =>
    refine locked (k := k) op d ?_
    intro z v
    have eq := run z v
    unfold runRet at eq
    rw [lock] at eq
    exact eq
  | false =>
    apply (Before.fetched s k endIP).replayRet op d extra imm
    intro z v
    have eq := run z v
    unfold runRet at eq
    rw [lock,Before.fetch_start v] at eq
    exact eq

theorem replayImm (op : Opcode i s false c ip 0xc2 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  obtain ⟨r,l,fault,fetch⟩ := d.fetch (n := j) (BitVec.add ip 1#64) 16 (.inr (.inl rfl))
  cases r with
  | error e =>
    exact fetchFault (k := l) op d (fault e rfl) fun z v =>
      retImm op d.mode d.hardware.machine.env d.ready.fields.stack v (fetch z v)
  | ok imm =>
    exact replayReturn (k := l) op d extra (next ip 16) imm fun z v =>
      retImm op d.mode d.hardware.machine.env d.ready.fields.stack v (fetch z v)

theorem replayRelativeCall (op : Opcode i s false c ip 0xe8 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  obtain ⟨r,l,fault,fetch⟩ := d.fetch (n := j) (BitVec.add ip 1#64) 32 (.inr (.inr (.inl rfl)))
  cases r with
  | error e =>
    exact fetchFault (k := l) op d (fault e rfl) fun z v =>
      callRel op d.mode d.hardware.machine.env v (fetch z v)
  | ok disp =>
    cases lock : c.lock_prefix_present with
    | true =>
      refine locked (k := l) op d ?_
      intro z v
      have eq := callRel op d.mode d.hardware.machine.env v (fetch z v)
      rw [lock] at eq
      exact eq
    | false =>
      apply (Before.fetched s l (next ip 32)).replayCall op d extra (disp.signExtend 64) true
      intro z v
      have eq := callRel op d.mode d.hardware.machine.env v (fetch z v)
      simp only [lock,Bool.false_eq_true,↓reduceIte] at eq
      rw [Before.fetch_start v] at eq
      exact eq

end Branch

def nearPrimary : List (BitVec 8) := [0xe8,0xc2,0xc3]

theorem Opcode.nearPrimary (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (member : x ∈ nearPrimary) : PathReplay i s := by
  simp only [UserInstr.nearPrimary,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · exact Branch.replayRelativeCall op d extra
  · exact Branch.replayImm op d extra
  · exact Branch.replayReturn (k := j) op d extra (BitVec.add ip 1#64) 0 fun _ v =>
      Branch.ret op d.mode d.hardware.machine.env d.ready.fields.stack v

end Kernel.Proofs.Direct.UserInstr
