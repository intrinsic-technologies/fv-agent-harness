import Kernel.Proofs.UserInstrCmovCC
import Kernel.Proofs.UserInstrSetCC
import Kernel.Proofs.FxStateControl
import Kernel.Proofs.PrepMsrUserInstrBitmap

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

def Handles (family : Bool → BitVec 8 → Prop) : Prop :=
  ∀ [inst : Bindings] {s : BusCpu} {i : Fin 16} {esc : Bool}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool},
    Opcode i s esc c ip x n j keep → DecoderState inst i s → OperandState s →
    WordAt s.external.ram 0x1200018 0x00cf13000000ffff → PortBitmap s.external.ram →
    FxState.ValidMXCSR s.MXCSR → family esc x → PathReplay i s

theorem Handles.union {f g : Bool → BitVec 8 → Prop} (a : Handles f) (b : Handles g) :
    Handles (fun esc v => f esc v ∨ g esc v) := by
  intro inst s i esc c ip x n j keep op d extra gdt ports mx hit
  rcases hit with left | right
  · exact a op d extra gdt ports mx left
  exact b op d extra gdt ports mx right

def conditionByte (esc : Bool) (v : BitVec 8) : Prop :=
  esc = true ∧
    (v ∈ [0x40,0x41,0x42,0x43,0x44,0x45,0x46,0x47,0x48,0x49,0x4a,0x4b,0x4c,0x4d,0x4e,0x4f] ∨
     v ∈ [0x90,0x91,0x92,0x93,0x94,0x95,0x96,0x97,0x98,0x99,0x9a,0x9b,0x9c,0x9d,0x9e,0x9f])

theorem Handles.conditions : Handles conditionByte := by
  intro inst s i esc c ip x n j keep op d extra _ _ _ hit
  obtain ⟨rfl,mov | set⟩ := hit
  · exact op.cmovCC d extra mov
  exact op.setCC d extra set

end Kernel.Proofs.Direct.UserInstr
