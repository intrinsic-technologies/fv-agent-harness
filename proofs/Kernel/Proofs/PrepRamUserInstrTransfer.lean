import Kernel.Proofs.PrepRamUserInstrBody
import Kernel.Proofs.PrepRamUserInstrRep

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 370000
set_option pp.maxSteps 450

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j : Nat} {x : BitVec 8} {keep : Bool} {width : Nat}

noncomputable def movement (c : Instruction_Context) (width : Nat) (kind : Kind) (repeated : Bool) :
    Walk.Action Unit :=
  if repeated then repTail c.address_size width (body c width kind) else body c width kind

def Decodes (i : Fin 16) (s : BusCpu) (ip : Addr) (c : Instruction_Context)
    (n j : Nat) (act : Walk.Action Unit) : Prop :=
  ∀ z, Prefix.Variant i s z →
    (Decode_Legacy_0 ip c).run (afterFetches z n) =
      if c.lock_prefix_present then some (.error Prefix.ud,afterFetches z j)
      else some (act.run (beginAt z j (ip + 1)))

theorem transfer (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (extra : OrdinaryData s) (w : Size width) (kind : Kind) (repeated : Bool)
    (run : Decodes i s ip c n j (movement c width kind repeated)) : PathReplay i s := by
  cases hl : c.lock_prefix_present with
  | true =>
    refine (op.ud d.ready ?_).path
    intro z v
    have result := run z v
    rw [hl] at result
    exact result
  | false =>
    have result (z : BusCpu) (v : Prefix.Variant i s z) :
        (decoder false ip c).run (afterFetches z n) =
          some ((movement c width kind repeated).run (beginAt z j (ip + 1))) := by
      have eq := run z v
      rw [hl] at eq
      exact eq
    cases repeated with
    | false => exact single op d extra w kind result
    | true =>
      have ha : AddressSize c.address_size := op.legacy.2.2.symm ▸ addressSize c
      have it : Iteration i (beginAt s j (ip + 1)) (body c width kind) :=
        body_step d extra op.legacy w kind j (ip + 1) s.Repeat_String_Operation
      exact liftIteration op d (Canonical.next (k := 1) (op.low d) (by decide))
        (rep (stride d) ha width it) result

theorem unselected (op : Opcode i s false c ip x n j keep)
    (run : ∀ z, Prefix.Variant i s z →
      (Decode_Legacy_0 ip c).run (afterFetches z n) =
        some (.error (.externalFailure "unimplemented feature: unselected instruction form"),
          afterFetches z j)) : PathReplay i s :=
  FullReplay.path (.gap (msg := "unimplemented feature: unselected instruction form")
    (by decide +kernel) j (fun z vz => op.error vz (run z vz)))

end Kernel.Proofs.Direct.UserInstr.Strings
