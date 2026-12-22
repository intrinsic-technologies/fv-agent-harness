import Harness.Proofs.ProcessCoreSitesHelpers
import Harness.Proofs.ProcessSlotJumpSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

namespace JobChannel.HTTPS.Agent.ProcessCore.Sites.Branches
open JobChannel.Startup JobChannel.Controller X86Proofs
open _root_.Harness.Proofs.ProcessSlotTransport

private theorem jcc8 (tr : JumpTransport) (off : Nat) (cc : BitVec 4) (disp : BitVec 8)
    (reads : KnownCondition (Compiled.incoming (pcAt off)).getLsbD cc := by
      unfold _root_.Harness.Proofs.ProcessSlotTransport.KnownCondition; decide)
    (bound : (branchTarget (pcAt off) 2 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (flow : Compiled.Covers (Compiled.incoming (pcAt off)) (Compiled.outgoing off) := by
      unfold JobChannel.Controller.Compiled.Covers; kernel_rfl) :
    AtBytes off (jccOpcode8 cc :: immBytes 8 disp) := by
  refine AtBytes.preserving (forms := jumpForm) tr ?_ flow
  intro home live phys s ip _ _
  exact ⟨.jcc8 cc disp reads (fun _ => by rw [ip]; exact bound),fun _ h => h⟩

private theorem jcc32 (tr : JumpTransport) (off : Nat) (cc : BitVec 4) (disp : BitVec 32)
    (reads : KnownCondition (Compiled.incoming (pcAt off)).getLsbD cc := by
      unfold _root_.Harness.Proofs.ProcessSlotTransport.KnownCondition; decide)
    (bound : (branchTarget (pcAt off) 6 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (flow : Compiled.Covers (Compiled.incoming (pcAt off)) (Compiled.outgoing off) := by
      unfold JobChannel.Controller.Compiled.Covers; kernel_rfl) :
    AtBytes off (0x0f :: jccOpcode32 cc :: immBytes 32 disp) := by
  refine AtBytes.preserving (forms := jumpForm) tr ?_ flow
  intro home live phys s ip _ _
  exact ⟨.jcc32 cc disp reads (fun _ => by rw [ip]; exact bound),fun _ h => h⟩

private theorem jmp8 (tr : JumpTransport) (off : Nat) (disp : BitVec 8)
    (bound : (branchTarget (pcAt off) 2 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (flow : Compiled.Covers (Compiled.incoming (pcAt off)) (Compiled.outgoing off) := by
      unfold JobChannel.Controller.Compiled.Covers; kernel_rfl) :
    AtBytes off (0xeb :: immBytes 8 disp) := by
  refine AtBytes.preserving (forms := jumpForm) tr ?_ flow
  intro home live phys s ip _ _
  exact ⟨.jmp8 disp (by rw [ip]; exact bound),fun _ h => h⟩

private theorem jmp32 (tr : JumpTransport) (off : Nat) (disp : BitVec 32)
    (bound : (branchTarget (pcAt off) 5 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (flow : Compiled.Covers (Compiled.incoming (pcAt off)) (Compiled.outgoing off) := by
      unfold JobChannel.Controller.Compiled.Covers; kernel_rfl) :
    AtBytes off (0xe9 :: immBytes 32 disp) := by
  refine AtBytes.preserving (forms := jumpForm) tr ?_ flow
  intro home live phys s ip _ _
  exact ⟨.jmp32 disp (by rw [ip]; exact bound),fun _ h => h⟩

private theorem block0 (tr : JumpTransport) :
    Group ((jumpOffsets.drop 0).take 25) := by
  refine Group.cons (At.same (jcc32 tr 0x58 4 0x3ea)) ?_
  refine Group.cons (At.same (jmp8 tr 0x67 0x1f)) ?_
  refine Group.cons (At.same (jcc32 tr 0x82 4 0x3c6)) ?_
  refine Group.cons (At.same (jcc8 tr 0xa2 4 0xcc)) ?_
  refine Group.cons (At.same (jcc32 tr 0xae 2 0x394)) ?_
  refine Group.cons (At.same (jcc8 tr 0xe2 5 0xec)) ?_
  refine Group.cons (At.same (jcc8 tr 0x102 4 0xc)) ?_
  refine Group.cons (At.same (jcc32 tr 0x106 5 0xad)) ?_
  refine Group.cons (At.same (jmp8 tr 0x10c 0x1e)) ?_
  refine Group.cons (At.same (jcc32 tr 0x126 5 0x8d)) ?_
  refine Group.cons (At.same (jcc8 tr 0x14f 4 0x6)) ?_
  refine Group.cons (At.same (jmp8 tr 0x155 0x59)) ?_
  refine Group.cons (At.same (jcc8 tr 0x166 5 0x4)) ?_
  refine Group.cons (At.same (jcc8 tr 0x16a 4 0x44)) ?_
  refine Group.cons (At.same (jcc8 tr 0x174 5 0x3a)) ?_
  refine Group.cons (At.same (jcc8 tr 0x181 2 0x2d)) ?_
  refine Group.cons (At.same (jcc8 tr 0x1b7 4 0x8)) ?_
  refine Group.cons (At.same (jmp32 tr 0x1bc 0xfffffeb8)) ?_
  refine Group.cons (At.same (jcc8 tr 0x1c9 3 0xb)) ?_
  refine Group.cons (At.same (jmp32 tr 0x1d1 0xfffffea3)) ?_
  refine Group.cons (At.same (jcc32 tr 0x1d9 2 0xfffffe91)) ?_
  refine Group.cons (At.same (jcc8 tr 0x1e9 4 0x77)) ?_
  refine Group.cons (At.same (jcc8 tr 0x205 4 0x68)) ?_
  refine Group.cons (At.same (jcc8 tr 0x230 3 0x4b)) ?_
  refine Group.cons (At.same (jcc8 tr 0x24f 5 0xcf)) ?_
  exact .nil

private theorem block25 (tr : JumpTransport) :
    Group ((jumpOffsets.drop 25).take 24) := by
  refine Group.cons (At.same (jcc32 tr 0x25a 5 0xffffff59)) ?_
  refine Group.cons (At.same (jmp8 tr 0x260 0x2a)) ?_
  refine Group.cons (At.same (jcc32 tr 0x267 5 0xffffff4c)) ?_
  refine Group.cons (At.same (jmp8 tr 0x26d 0x1d)) ?_
  refine Group.cons (At.same (jcc32 tr 0x275 5 0xffffff3e)) ?_
  refine Group.cons (At.same (jmp8 tr 0x27b 0xf)) ?_
  refine Group.cons (At.same (jcc32 tr 0x286 5 0xffffff2d)) ?_
  refine Group.cons (At.same (jcc32 tr 0x29e 2 0xfffffdcc)) ?_
  refine Group.cons (At.same (jcc32 tr 0x2b2 4 0x188)) ?_
  refine Group.cons (At.same (jcc8 tr 0x2d8 5 0x36)) ?_
  refine Group.cons (At.same (jcc32 tr 0x2ff 5 0xf0)) ?_
  refine Group.cons (At.same (jmp32 tr 0x305 0x12e)) ?_
  refine Group.cons (At.same (jcc8 tr 0x342 5 0xec)) ?_
  refine Group.cons (At.same (jcc8 tr 0x368 5 0x20)) ?_
  refine Group.cons (At.same (jcc8 tr 0x38f 5 0x5f)) ?_
  refine Group.cons (At.same (jcc8 tr 0x3ae 5 0x34)) ?_
  refine Group.cons (At.same (jcc8 tr 0x3c3 15 0x1f)) ?_
  refine Group.cons (At.same (jcc8 tr 0x3cc 7 0x16)) ?_
  refine Group.cons (At.same (jcc8 tr 0x3e6 4 0x25)) ?_
  refine Group.cons (At.same (jcc8 tr 0x3f3 4 0x43)) ?_
  refine Group.cons (At.same (jcc32 tr 0x405 2 0xfffffeb5)) ?_
  refine Group.cons (At.same (jmp8 tr 0x40b 0x2b)) ?_
  refine Group.cons (At.same (jcc32 tr 0x425 5 0xfffffeaf)) ?_
  refine Group.cons (At.same (jcc8 tr 0x436 5 0xbd)) ?_
  exact .nil

private theorem block49 (tr : JumpTransport) :
    Group ((jumpOffsets.drop 49).take 24) := by
  refine Group.cons (At.same (jmp32 tr 0x43b 0xfffffc39)) ?_
  refine Group.cons (At.same (jmp32 tr 0x443 0xfffffc31)) ?_
  refine Group.cons (At.same (jcc8 tr 0x47a 2 0x36)) ?_
  refine Group.cons (At.same (jcc8 tr 0x47f 4 0x24)) ?_
  refine Group.cons (At.same (jcc8 tr 0x483 4 0x20)) ?_
  refine Group.cons (At.same (jcc8 tr 0x4a3 5 0xeb)) ?_
  refine Group.cons (At.same (jcc32 tr 0x4d4 2 0x357)) ?_
  refine Group.cons (At.same (jcc32 tr 0x4f7 4 0x313)) ?_
  refine Group.cons (At.same (jcc8 tr 0x522 5 0xc)) ?_
  refine Group.cons (At.same (jcc8 tr 0x528 5 0x2c)) ?_
  refine Group.cons (At.same (jmp32 tr 0x52a 0x2d0)) ?_
  refine Group.cons (At.same (jcc8 tr 0x548 6 0x26)) ?_
  refine Group.cons (At.same (jcc32 tr 0x550 4 0x2a9)) ?_
  refine Group.cons (At.same (jcc8 tr 0x560 5 0xbe)) ?_
  refine Group.cons (At.same (jmp32 tr 0x562 0x298)) ?_
  refine Group.cons (At.same (jcc32 tr 0x572 5 0x8f)) ?_
  refine Group.cons (At.same (jcc8 tr 0x581 2 0xa1)) ?_
  refine Group.cons (At.same (jcc8 tr 0x5a0 3 0x82)) ?_
  refine Group.cons (At.same (jcc8 tr 0x5a4 4 0xd)) ?_
  refine Group.cons (At.same (jcc32 tr 0x5ad 7 0xffffff71)) ?_
  refine Group.cons (At.same (jcc32 tr 0x5fc 5 0xffffff54)) ?_
  refine Group.cons (At.same (jmp32 tr 0x602 0x1f8)) ?_
  refine Group.cons (At.same (jcc32 tr 0x609 4 0xffffff3b)) ?_
  refine Group.cons (At.same (jcc32 tr 0x628 2 0x1c3)) ?_
  exact .nil

private theorem block73 (tr : JumpTransport) :
    Group ((jumpOffsets.drop 73).take 24) := by
  refine Group.cons (At.same (jcc8 tr 0x63b 2 0xc)) ?_
  refine Group.cons (At.same (jcc8 tr 0x644 6 0xb)) ?_
  refine Group.cons (At.same (jmp32 tr 0x64c 0x1a0)) ?_
  refine Group.cons (At.same (jcc32 tr 0x66d 4 0x8b)) ?_
  refine Group.cons (At.same (jmp8 tr 0x680 0x17)) ?_
  refine Group.cons (At.same (jcc8 tr 0x686 4 0x4f)) ?_
  refine Group.cons (At.same (jcc8 tr 0x697 4 0x65)) ?_
  refine Group.cons (At.same (jcc8 tr 0x6b2 5 0xd4)) ?_
  refine Group.cons (At.same (jcc8 tr 0x6b8 4 0xc8)) ?_
  refine Group.cons (At.same (jcc8 tr 0x6c9 5 0xb9)) ?_
  refine Group.cons (At.same (jcc8 tr 0x6d1 5 0xed)) ?_
  refine Group.cons (At.same (jmp8 tr 0x6d5 0xad)) ?_
  refine Group.cons (At.same (jcc8 tr 0x6db 4 0x21)) ?_
  refine Group.cons (At.same (jmp32 tr 0x6f9 0xf3)) ?_
  refine Group.cons (At.same (jcc32 tr 0x702 4 0xa2)) ?_
  refine Group.cons (At.same (jmp8 tr 0x725 0x2f)) ?_
  refine Group.cons (At.same (jcc8 tr 0x754 4 0x54)) ?_
  refine Group.cons (At.same (jcc8 tr 0x764 7 0xca)) ?_
  refine Group.cons (At.same (jcc8 tr 0x775 7 0xb9)) ?_
  refine Group.cons (At.same (jcc8 tr 0x77a 4 0xb4)) ?_
  refine Group.cons (At.same (jcc8 tr 0x784 4 0xaa)) ?_
  refine Group.cons (At.same (jcc8 tr 0x78a 4 0x1e)) ?_
  refine Group.cons (At.same (jmp32 tr 0x7a5 0xfffffe9f)) ?_
  refine Group.cons (At.same (jcc32 tr 0x7f4 4 0xfffffd2a)) ?_
  exact .nil

private theorem block97 (tr : JumpTransport) :
    Group ((jumpOffsets.drop 97).take 24) := by
  refine Group.cons (At.same (jmp32 tr 0x7fa 0xfffffd7b)) ?_
  refine Group.cons (At.same (jmp8 tr 0x80e 0x7)) ?_
  refine Group.cons (At.same (jcc8 tr 0x861 5 0x4c)) ?_
  refine Group.cons (At.same (jcc32 tr 0x876 4 0x15e)) ?_
  refine Group.cons (At.same (jcc32 tr 0x88a 4 0x14a)) ?_
  refine Group.cons (At.same (jmp32 tr 0x8aa 0xfffffbb1)) ?_
  refine Group.cons (At.same (jcc32 tr 0x8cc 4 0x108)) ?_
  refine Group.cons (At.same (jcc32 tr 0x8fe 4 0xd6)) ?_
  refine Group.cons (At.same (jcc32 tr 0x917 4 0xbd)) ?_
  refine Group.cons (At.same (jcc32 tr 0x93b 4 0x99)) ?_
  refine Group.cons (At.same (jcc32 tr 0x954 4 0x80)) ?_
  refine Group.cons (At.same (jcc8 tr 0x968 4 0x70)) ?_
  refine Group.cons (At.same (jcc8 tr 0x97d 4 0x5b)) ?_
  refine Group.cons (At.same (jcc8 tr 0x98c 4 0x4c)) ?_
  refine Group.cons (At.same (jcc8 tr 0x9a1 4 0x37)) ?_
  refine Group.cons (At.same (jcc8 tr 0x9a6 4 0xe)) ?_
  refine Group.cons (At.same (jmp8 tr 0x9b4 0xf)) ?_
  refine Group.cons (At.same (jcc8 tr 0x9c7 4 0x11)) ?_
  refine Group.cons (At.same (jmp32 tr 0x9d5 0xfffffec2)) ?_
  refine Group.cons (At.same (jmp8 tr 0x9f9 0xf)) ?_
  refine Group.cons (At.same (jcc32 tr 0xa04 5 0xec)) ?_
  refine Group.cons (At.same (jcc32 tr 0xa0c 4 0xe6)) ?_
  refine Group.cons (At.same (jcc8 tr 0xa20 4 0xe0)) ?_
  refine Group.cons (At.same (jcc8 tr 0xa25 9 0xd9)) ?_
  exact .nil

private theorem block121 (tr : JumpTransport) :
    Group ((jumpOffsets.drop 121).take 24) := by
  refine Group.cons (At.same (jcc8 tr 0xa2e 2 0xd2)) ?_
  refine Group.cons (At.same (jcc8 tr 0xa49 2 0xb7)) ?_
  refine Group.cons (At.same (jcc8 tr 0xa52 15 0x2b)) ?_
  refine Group.cons (At.same (jcc8 tr 0xa5b 4 0x78)) ?_
  refine Group.cons (At.same (jcc8 tr 0xa64 5 0x3d)) ?_
  refine Group.cons (At.same (jcc8 tr 0xa69 7 0x97)) ?_
  refine Group.cons (At.same (jcc8 tr 0xa72 4 0x26)) ?_
  refine Group.cons (At.same (jcc8 tr 0xa7b 4 0xb)) ?_
  refine Group.cons (At.same (jmp8 tr 0xa7d 0x24)) ?_
  refine Group.cons (At.same (jcc8 tr 0xa86 5 0x9)) ?_
  refine Group.cons (At.same (jcc32 tr 0xa8b 2 0xffffff71)) ?_
  refine Group.cons (At.same (jcc8 tr 0xa98 5 0x9)) ?_
  refine Group.cons (At.same (jcc32 tr 0xa9d 7 0xffffff5f)) ?_
  refine Group.cons (At.same (jcc8 tr 0xac6 5 0x5)) ?_
  refine Group.cons (At.same (jcc8 tr 0xacb 4 0xe3)) ?_
  refine Group.cons (At.same (jmp32 tr 0xad0 0xffffff2d)) ?_
  refine Group.cons (At.same (jcc32 tr 0xad8 2 0xffffff24)) ?_
  refine Group.cons (At.same (jcc8 tr 0xae5 4 0xb3)) ?_
  refine Group.cons (At.same (jcc32 tr 0xaee 5 0xffffff69)) ?_
  refine Group.cons (At.same (jmp8 tr 0xaf4 0x92)) ?_
  refine Group.cons (At.same (jmp8 tr 0xb13 0x38)) ?_
  refine Group.cons (At.same (jcc8 tr 0xb4b 4 0x24)) ?_
  refine Group.cons (At.same (jcc8 tr 0xb50 4 0x25)) ?_
  refine Group.cons (At.same (jcc8 tr 0xb66 5 0xb8)) ?_
  exact .nil

private theorem block145 (tr : JumpTransport) :
    Group ((jumpOffsets.drop 145).take 9) := by
  refine Group.cons (At.same (jmp8 tr 0xb6f 0xb3)) ?_
  refine Group.cons (At.same (jcc32 tr 0xb94 4 0xa4)) ?_
  refine Group.cons (At.same (jcc8 tr 0xbb6 7 0x38)) ?_
  refine Group.cons (At.same (jmp8 tr 0xbe5 0x30)) ?_
  refine Group.cons (At.same (jcc8 tr 0xbf3 4 0x5)) ?_
  refine Group.cons (At.same (jcc8 tr 0xbf8 5 0x15)) ?_
  refine Group.cons (At.same (jcc8 tr 0xc0d 4 0x2f)) ?_
  refine Group.cons (At.same (jcc8 tr 0xc1e 4 0x1e)) ?_
  refine Group.cons (At.same (jcc32 tr 0xc38 5 0xffffff72)) ?_
  exact .nil

theorem jumpSites (tr : JumpTransport) : JumpSites :=
  (block0 tr).append ((block25 tr).append ((block49 tr).append ((block73 tr).append
    ((block97 tr).append ((block121 tr).append (block145 tr))))))

end JobChannel.HTTPS.Agent.ProcessCore.Sites.Branches
