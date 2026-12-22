import Kernel.Proofs.PrepTablesUserInstrDeny

namespace Kernel.Proofs.Direct.UserInstr.TableCase.Load16
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
  {ip : Addr} {m : BitVec 8} {n j k : Nat} {keep : Bool}

set_option hygiene false in
local macro "load_form" dec:ident sel:ident val:num : tactic => `(tactic| (
  simp only [index] at hr
  have pick : $sel c true m = .ok $val := by
    unfold $sel
    simp [x86_runtime,pure,Except.pure,hm,hr,HAnd.hAnd,AndOp.and,strictAnd]
  simp only [group,TableOp.body]
  unfold $dec
  spec_bind_rfl
  spec_bind_with (h.read z v)
  spec_bind_with (d.mode.after v k)
  spec_bind_with (liftM_run_of_ok pick (afterFetches z k))
  spec_bind_rfl
  exact specM_bind_pure_unit_run _ (afterFetches z k)))

theorem register (op : Load16) (h : TableCase i s op.group c ip m n j k keep)
    (d : DecoderState inst i s) (hr : m.extractLsb' 3 3 = op.index)
    (hm : m.extractLsb' 6 2 = 3) : h.Route k (op.regForm ip c m) := by
  intro z v
  rw [h.dispatch d.mode v]
  apply congrArg some
  cases op
  · load_form Decode_Legacy_1_Opcode_00 Select_Legacy_1_Opcode_00 5
  · load_form Decode_Legacy_1_Opcode_00 Select_Legacy_1_Opcode_00 11
  · load_form Decode_Legacy_1_Opcode_01 Select_Legacy_1_Opcode_01 1

theorem memory (op : Load16) (h : TableCase i s op.group c ip m n j k keep)
    (d : DecoderState inst i s) (hr : m.extractLsb' 3 3 = op.index)
    (hm : m.extractLsb' 6 2 ≠ 3#2) : h.Route k (addrForm ip c m (op.memForm c)) := by
  intro z v
  rw [h.dispatch d.mode v]
  apply congrArg some
  cases op
  · load_form Decode_Legacy_1_Opcode_00 Select_Legacy_1_Opcode_00 6
  · load_form Decode_Legacy_1_Opcode_00 Select_Legacy_1_Opcode_00 12
  · load_form Decode_Legacy_1_Opcode_01 Select_Legacy_1_Opcode_01 2

theorem replay (op : Load16) (h : TableCase i s op.group c ip m n j k keep)
    (d : DecoderState inst i s) (extra : OperandState s) (hr : m.extractLsb' 3 3 = op.index) :
    FullReplay i s := by
  by_cases hm : m.extractLsb' 6 2 = 3
  · exact h.deny d op.escaped (op.register h d hr hm) (op.regDenied ip c m)
  rcases h.address d extra hm _ (op.memory h d hr hm) with done|⟨seg,a,next,_,_,_,_,form⟩
  · exact done
  exact h.deny d op.escaped form (op.memDenied c seg a next)

end Kernel.Proofs.Direct.UserInstr.TableCase.Load16
