import Kernel.Proofs.PrepRamUserInstrTransfer
import X86Proofs.Step.Decode.Legacy0OpcodeAE
import X86Proofs.Step.Decode.Legacy0OpcodeAF

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 225000
set_option pp.structureInstances false
set_option pp.maxSteps 180

def PortWidth (width : Nat) : Prop := width = 8 ∨ width = 16 ∨ width = 32

variable [inst : Bindings]

noncomputable def portBody (c : Instruction_Context) (input : Bool) (width : Nat) : Walk.Action Unit :=
  if input then Instructions.Operations.IN_STRING c.address_size width c
  else Instructions.Operations.OUT_STRING width c.address_size c.segment

noncomputable def portOnce (width : Nat) (act : Walk.Action Unit) : Walk.Action Unit := do
  Check_IO_Permissions (← Std.Bits.Zero_Extend (source_size := 16) (← DX) 32)
    (← Std.Integer.Positive_Divide width 8)
  act

noncomputable def portRep (a : Int) (width : Nat) (act : Walk.Action Unit) : Walk.Action Unit := do
  let n : Int := Runtime.Unsigned (← (do
    Runtime.assert (a ≤ 64)
    Runtime.assert (0 ≤ a)
    pure (Runtime.BitSlice.get (← RCX) 0 a)))
  if (n == 0) then
    modify ({ · with Repeat_String_Operation := false })
    Check_IO_Permissions (← Std.Bits.Zero_Extend (source_size := 16) (← DX) 32)
      (← Std.Integer.Positive_Divide width 8)
  else
    let stride : Int ← Get_Repeat_String_Stride width n
    Check_IO_Permissions (← Std.Bits.Zero_Extend (source_size := 16) (← DX) 32)
      (← Std.Integer.Positive_Divide width 8)
    for _i in Runtime.intRange (0 : Int) (stride - 1) do
      act
      Write_RCX (size := a) (← Std.Bits.Subtract_int (n := a) (← (do
        Runtime.assert (a ≤ 64)
        Runtime.assert (0 ≤ a)
        pure (Runtime.BitSlice.get (← RCX) 0 a))) 1)
  Repeat_String_Operation.assign (not (← Std.Bits.Is_Zero (size := a) (← (do
    Runtime.assert (a ≤ 64)
    Runtime.assert (0 ≤ a)
    pure (Runtime.BitSlice.get (← RCX) 0 a)))))

noncomputable def portAction (c : Instruction_Context) (input repeated : Bool) (width : Nat) :
    Walk.Action Unit :=
  if repeated then portRep c.address_size width (portBody c input width)
  else portOnce width (portBody c input width)

def PortPlan (i : Fin 16) (s : BusCpu) (ip : Addr) (c : Instruction_Context)
    (n j : Nat) (input : Bool) : Prop :=
  PathReplay i s ∨ ∃ width repeated, PortWidth width ∧
    Decodes i s ip c n j (portAction c input repeated width)

variable {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j : Nat} {keep : Bool}

set_option hygiene false in
local macro "port_dispatch" : tactic =>
  `(tactic| (
    have rex := op.legacy.1.1.2.1
    unfold Decode_Legacy_0
    rw [ite_eq_right (fun h => Bool.false_ne_true (rex.symm.trans h)),
      partialSpecM_liftTotal_bind_run _ _ (op.read z v),
      partialSpecM_liftTotal_bind_run _ _ (d.mode.after v j)]
    rfl))

theorem dispatch6C (op : Opcode i s false c ip 0x6c n j keep) (d : DecoderState inst i s)
    (z : BusCpu) (v : Prefix.Variant i s z) :
    (Decode_Legacy_0 ip c).run (afterFetches z n) =
      some ((Decode_Legacy_0_Opcode_6C ip c).run (afterFetches z j)) := by
  port_dispatch

theorem dispatch6D (op : Opcode i s false c ip 0x6d n j keep) (d : DecoderState inst i s)
    (z : BusCpu) (v : Prefix.Variant i s z) :
    (Decode_Legacy_0 ip c).run (afterFetches z n) =
      some ((Decode_Legacy_0_Opcode_6D ip c).run (afterFetches z j)) := by
  port_dispatch

theorem dispatch6E (op : Opcode i s false c ip 0x6e n j keep) (d : DecoderState inst i s)
    (z : BusCpu) (v : Prefix.Variant i s z) :
    (Decode_Legacy_0 ip c).run (afterFetches z n) =
      some ((Decode_Legacy_0_Opcode_6E ip c).run (afterFetches z j)) := by
  port_dispatch

theorem dispatch6F (op : Opcode i s false c ip 0x6f n j keep) (d : DecoderState inst i s)
    (z : BusCpu) (v : Prefix.Variant i s z) :
    (Decode_Legacy_0 ip c).run (afterFetches z n) =
      some ((Decode_Legacy_0_Opcode_6F ip c).run (afterFetches z j)) := by
  port_dispatch

end Kernel.Proofs.Direct.UserInstr.Strings
