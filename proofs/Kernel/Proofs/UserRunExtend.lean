import Kernel.Proofs.UserInstrImmByte
import X86Proofs.Instructions.Cbw.Generated.Acc.Decode
import X86Proofs.Instructions.Cbw.Generated.Acc.Form
import X86Proofs.Instructions.Cwd.Generated.Acc.Decode
import X86Proofs.Instructions.Cwd.Generated.Acc.Form

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep : Bool} {x : BitVec 8}

private theorem extendResult (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) {N : Nat} (reg : BitVec 5) (value : BitVec N)
    (run : ∀ z, Prefix.Variant i s z → (Decode_Legacy_0 ip c).run (afterFetches z n) =
      if c.lock_prefix_present then some (.error Prefix.ud,afterFetches z j)
      else some (.ok (),writeResult (afterFetches z j) (.reg reg) value (BitVec.add ip 1#64))) :
    PathReplay i s := by
  cases lock : c.lock_prefix_present
  · refine op.wrote d j _ (Canonical.next (op.low d) (k := 1) (by decide)) (.reg reg)
      ⟨reg,.inl rfl⟩ value ?_
    intro z v
    have eq := run z v
    rw [lock] at eq
    exact eq
  · refine op.locked d j ?_
    intro z v
    have eq := run z v
    rw [lock] at eq
    exact eq

set_option hygiene false in
local macro "extend_form" step:ident decode:ident form:ident body:ident
    "[" fields:term,* "]" : tactic => do
  let args := fields.getElems
  `(tactic| (
    intro z v
    have m := d.mode.after v j
    rw [$step _ _ _ _ op.legacy.1.1.2.1 (op.read z v) m,
      $decode _ _ _ $args* m (features d.hardware.machine.env _)]
    cases lock : c.lock_prefix_present
    · rw [$form _ _ _ lock $args*]
      obtain ⟨_,_,_,_,rfl⟩ := v
      rfl
    · unfold $body
      rw [lock]
      rfl))

theorem Opcode.extend98 (op : Opcode i s false c ip 0x98 n j keep)
    (d : DecoderState inst i s) : PathReplay i s := by
  rcases (show ∀ w : BitVec 1, w = 0 ∨ w = 1 by decide) c.rex_w with hw | hw
  · cases ho : c.osz_prefix_present
    · refine extendResult op d 0 (cbwSpec 32 ((Operand.reg 0 : Operand 16).read s)) ?_
      extend_form decodeLegacy0_run_of_opcode98 decodeLegacy0Opcode98_run_of_cwde
        cwde_form Instructions.CWDE_2 [ho,hw]
    · refine extendResult op d 0 (cbwSpec 16 ((Operand.reg 0 : Operand 8).read s)) ?_
      extend_form decodeLegacy0_run_of_opcode98 decodeLegacy0Opcode98_run_of_cbw
        cbw_form Instructions.CBW_2 [ho,hw]
  · refine extendResult op d 0 (cbwSpec 64 ((Operand.reg 0 : Operand 32).read s)) ?_
    extend_form decodeLegacy0_run_of_opcode98 decodeLegacy0Opcode98_run_of_cdqe
      cdqe_form Instructions.CDQE [hw]

theorem Opcode.extend99 (op : Opcode i s false c ip 0x99 n j keep)
    (d : DecoderState inst i s) : PathReplay i s := by
  rcases (show ∀ w : BitVec 1, w = 0 ∨ w = 1 by decide) c.rex_w with hw | hw
  · cases ho : c.osz_prefix_present
    · refine extendResult op d 2 (cwdSpec ((Operand.reg 0 : Operand 32).read s)) ?_
      extend_form decodeLegacy0_run_of_opcode99 decodeLegacy0Opcode99_run_of_cdq
        cdq_form Instructions.CDQ_2 [ho,hw]
    · refine extendResult op d 2 (cwdSpec ((Operand.reg 0 : Operand 16).read s)) ?_
      extend_form decodeLegacy0_run_of_opcode99 decodeLegacy0Opcode99_run_of_cwd
        cwd_form Instructions.CWD_2 [ho,hw]
  · refine extendResult op d 2 (cwdSpec ((Operand.reg 0 : Operand 64).read s)) ?_
    extend_form decodeLegacy0_run_of_opcode99 decodeLegacy0Opcode99_run_of_cqo
      cqo_form Instructions.CQO [hw]

end Kernel.Proofs.Direct.UserInstr
