import Harness.Proofs.ProcessCoreSitesHelpers
import Harness.Proofs.ProcessSlotMiscSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessCore.Sites
open JobChannel.Startup JobChannel.Controller X86Proofs
open _root_.Harness.Proofs.ProcessSlotTransport

private theorem align (pre : List UInt8) (am : AddrMode)
    (hp : ∀ q ∈ pre, NopPrefix q := by decide)
    (hl : pre.length ≤ 7 := by decide)
    (hv : am.Valid := by decide) (hb : am.rexB = 0 := by decide)
    (hx : am.rexX = 0 := by decide) :
    MiscEncoding (encodeNopM pre am) :=
  .nopM pre hp hl am hv hb hx

private theorem misc (transport : MiscTransport) (off : Nat) {bytes : List UInt8}
    (insn : MiscEncoding bytes)
    (compactBytes : Compiled.rawAt .primeCounting off = bytes := by kernel_rfl)
    (extendedBytes : Compiled.rawAt .tokenDenial off = bytes := by kernel_rfl)
    (flow : Compiled.Covers (Compiled.incoming (pcAt off)) (Compiled.outgoing off) := by
      unfold JobChannel.Controller.Compiled.Covers; kernel_rfl) : At off :=
  At.same (AtBytes.preserving (forms := miscForm) transport
    (fun _ _ _ _ _ _ _ => ⟨insn, fun _ bit => bit⟩) flow) compactBytes extendedBytes

theorem miscSites (tr : MiscTransport) : MiscSites := by
  refine Group.cons (misc tr 0x0 .cld) ?_
  refine .cons (misc tr 0x69 (align [] (.base 0 (.d32 0)))) ?_
  refine .cons (misc tr 0xc6 (align [0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0)))) ?_
  refine .cons (misc tr 0x10e .nop66) ?_
  refine .cons (misc tr 0x1a3 (align [0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0)))) ?_
  refine .cons (misc tr 0x215 (align [0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0)))) ?_
  refine .cons (misc tr 0x2bb (align [] (.sib 0 (some 0) 0 (.d8 0)))) ?_
  refine .cons (misc tr 0x30a (align [0x66] (.sib 0 (some 0) 0 (.d8 0)))) ?_
  refine .cons (misc tr 0x32d (align [] (.base 0 .none))) ?_
  refine .cons (misc tr 0x3eb (align [] (.sib 0 (some 0) 0 (.d8 0)))) ?_
  refine .cons (misc tr 0x48e .nop66) ?_
  refine .cons (misc tr 0x4b4 (align [0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0)))) ?_
  refine .cons (misc tr 0x51c (align [] (.base 0 (.d8 0)))) ?_
  refine .cons (misc tr 0x52f .nop) ?_
  refine .cons (misc tr 0x567 (align [0x66] (.sib 0 (some 0) 0 (.d32 0)))) ?_
  refine .cons (misc tr 0x6bc (align [] (.base 0 (.d8 0)))) ?_
  refine .cons (misc tr 0x727 (align [0x66] (.sib 0 (some 0) 0 (.d32 0)))) ?_
  refine .cons (misc tr 0x832 (align [0x66,0x66,0x66,0x66,0x66,0x2e]
    (.sib 0 (some 0) 0 (.d32 0)))) ?_
  refine .cons (misc tr 0x9eb (align [] (.sib 0 (some 0) 0 (.d8 0)))) ?_
  refine .cons (misc tr 0x9fb (align [] (.sib 0 (some 0) 0 (.d8 0)))) ?_
  refine .cons (misc tr 0xaa5 (align [0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0)))) ?_
  refine .cons (misc tr 0xafa (align [0x66] (.sib 0 (some 0) 0 (.d8 0)))) ?_
  refine .cons (misc tr 0xb15 (align [0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0)))) ?_
  refine .cons (misc tr 0xb7c (align [] (.base 0 (.d8 0)))) ?_
  refine .cons (misc tr 0xbac (align [] (.base 0 (.d8 0)))) ?_
  exact .cons (misc tr 0xbe7 (align [0x66] (.sib 0 (some 0) 0 (.d32 0)))) .nil

end JobChannel.HTTPS.Agent.ProcessCore.Sites
