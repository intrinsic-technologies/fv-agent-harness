import Harness.Proofs.HighPC4991Spec
import Harness.Proofs.ProcessTransportHighStep
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotCondSpec
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotRetSpec
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotWordSpec
import Harness.Proofs.ProcessSlotReadAluSpec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4991
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Rules : Prop where
  move : RegMove.Replay
  alu : RegAluTransport
  logic : RegLogicTransport
  cond : CondTransport
  jump : JumpTransport
  stack : StackTransport
  call : SlotTransportFor callForm
  ret : RetTransport
  load : LoadTransport
  store : StoreTransport
  wordLoad : MovLoadTransport
  wordStore : MovStoreTransport
  readAlu : ReadAlu.Transport

variable {r : KernelRun} {k t i : Nat} {bs : List UInt8}

private theorem row (p : Horizon r k t) (start stop : Nat) (bytes : List UInt8)
    (family : FormFamily) (rule : SlotTransportFor family)
    (cert : High.Supports family start bytes)
    (pin : Slice image start bytes := by exact sectionAt (by decide +kernel))
    (len : siteLength start = bytes.length := by rfl)
    (gap : ∀ d : Fin (stop - (start+1)), siteLength (start+1+d.val) = 0 := by decide +kernel) :
    SiteRange r t start stop :=
  High.covered p rule cert pin len gap

private theorem retained (i : Nat)
    (kept : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    ∀ bit, (liveOut i).getLsbD bit = true → knownAt (pcAt i) bit = true :=
  fun _ live => kept.bit live

private theorem move (enc : RegMove.Bytes bs)
    (kept : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports RegMove.form i bs := by
  intro s phys ip op
  exact ⟨_, ⟨enc, rfl⟩, retained i kept⟩

private theorem guardFlags {known : Nat → Bool} (cf : known 0 = true) (zf : known 6 = true)
    (sf : known 7 = true) (ofl : known 11 = true) : FlagSet 2241 known :=
  FlagSet.union (FlagSet.cfZf cf zf)
    (FlagSet.union (FlagSet.sf sf) (FlagSet.single (i := 11) ofl))

private theorem arithmetic (enc : RegAlu bs false)
    (ok : Enough 2241 (liveOut i) := by decide +kernel) :
    High.Supports regAluForm i bs := by
  intro s phys ip op
  have flags : FlagSet 2241 (regAluFlags false (knownAt (pcAt i))) :=
    guardFlags rfl rfl rfl rfl
  exact ⟨regAluFlags false (knownAt (pcAt i)), ⟨false, enc, fun _ h => h.2⟩, flags.project ok⟩

private theorem increment (enc : RegAlu bs true)
    (ok : Enough 0 (liveOut i) := by decide +kernel) :
    High.Supports regAluForm i bs := by
  intro s phys ip op
  exact ⟨regAluFlags true (knownAt (pcAt i)), ⟨true, enc, fun _ h => h.2⟩,
    (FlagSet.empty _).project ok⟩

private theorem logical
    (enc : ∀ s : Slot.CPU, RegLogicEncoding (knownAt (pcAt i)) s bs (logicKnown (knownAt (pcAt i))))
    (ok : Enough 2241 (liveOut i) := by decide +kernel) :
    High.Supports regLogicForm i bs := by
  intro s phys ip op
  have flags : FlagSet 2241 (logicKnown (knownAt (pcAt i))) := guardFlags rfl rfl rfl rfl
  exact ⟨logicKnown (knownAt (pcAt i)), ⟨_, enc s, fun _ h => h⟩, flags.project ok⟩

private theorem conditional (cc : BitVec 4) (enc : CondCode cc bs)
    (reads : KnownCondition (knownAt (pcAt i)) cc := by
      intro f hf
      cases f <;> revert hf <;> decide +kernel)
    (kept : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports condForm i bs := by
  intro s phys ip op
  exact ⟨_, ⟨cc, enc, reads, rfl⟩, retained i kept⟩

private theorem branch8 (cc : BitVec 4) (disp : BitVec 8)
    (reads : KnownCondition (knownAt (pcAt i)) cc := by
      intro f hf
      cases f <;> revert hf <;> decide +kernel)
    (target : (branchTarget (pcAt i) 2 (disp.signExtend 64)).toNat < Virtual.ceiling :=
      by decide +kernel)
    (kept : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports jumpForm i (jccOpcode8 cc :: immBytes 8 disp) := by
  intro s phys ip op
  exact ⟨knownAt (pcAt i), ⟨.jcc8 cc disp reads (fun _ => by rw [ip]; exact target),
    fun _ h => h⟩, retained i kept⟩

private theorem branch32 (cc : BitVec 4) (disp : BitVec 32)
    (reads : KnownCondition (knownAt (pcAt i)) cc := by
      intro f hf
      cases f <;> revert hf <;> decide +kernel)
    (target : (branchTarget (pcAt i) 6 (disp.signExtend 64)).toNat < Virtual.ceiling :=
      by decide +kernel)
    (kept : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports jumpForm i (0x0f :: jccOpcode32 cc :: immBytes 32 disp) := by
  intro s phys ip op
  exact ⟨knownAt (pcAt i), ⟨.jcc32 cc disp reads (fun _ => by rw [ip]; exact target),
    fun _ h => h⟩, retained i kept⟩

private theorem jump8 (disp : BitVec 8)
    (target : (branchTarget (pcAt i) 2 (disp.signExtend 64)).toNat < Virtual.ceiling :=
      by decide +kernel)
    (kept : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports jumpForm i (0xeb :: immBytes 8 disp) := by
  intro s phys ip op
  exact ⟨knownAt (pcAt i), ⟨.jmp8 disp (by rw [ip]; exact target), fun _ h => h⟩,
    retained i kept⟩

private theorem call32 (disp : BitVec 32)
    (target : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling :=
      by decide +kernel)
    (push : siteAccess i = .push := by rfl)
    (kept : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports callForm i (encodeCallRel32 disp) := by
  intro s _ ip op
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [push] at op
  have stack : OperandBytes s (pushAddr s) 8 := op
  exact ⟨_, ⟨rfl, .inl ⟨disp, rfl, by rw [ip]; exact target, ⟨rfl, stack.perms.2⟩⟩⟩,
    retained i kept⟩

private theorem returnNear (pop : siteAccess i = .ret := by rfl)
    (kept : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports retForm i [0xc3] := by
  intro s _ ip op
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [pop] at op
  have stack : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem := op
  exact ⟨_, ⟨rfl, ⟨⟨rfl, stack.1.perms.1⟩, stack.2⟩, rfl⟩, retained i kept⟩

private theorem stackPush (enc : ∀ s : Slot.CPU, DataWritable s (pushAddr s) 8 → StackForm s bs)
    (push : siteAccess i = .push := by rfl)
    (kept : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports stackForm i bs := by
  intro s _ ip op
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [push] at op
  have stack : OperandBytes s (pushAddr s) 8 := op
  exact ⟨_, ⟨enc s stack.perms.2, rfl⟩, retained i kept⟩

private theorem stackPop (enc : ∀ s : Slot.CPU, DataReadable s (stackPtr s) 8 → StackForm s bs)
    (pop : siteAccess i = .pop := by rfl)
    (kept : Enough (needed (pcAt i)) (liveOut i) := by decide +kernel) :
    High.Supports stackForm i bs := by
  intro s _ ip op
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [pop] at op
  have stack : OperandBytes s (stackPtr s) 8 := op
  exact ⟨_, ⟨enc s stack.perms.1, rfl⟩, retained i kept⟩

private theorem span4991 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x4991 0x49e9 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (row p 0x4991 0x4992 [0x55]
      stackForm rules.stack (stackPush (fun _ h => .push 0x55 (by decide) h)))
    (row p 0x4992 0x4995 [0x48, 0x89, 0xe5]
      RegMove.form rules.move (move (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)))))
    (SiteRange.join (row p 0x4995 0x4997 [0x41, 0x57]
      stackForm rules.stack (stackPush (fun _ h => .pushRex 0x41 0x57 (by decide) (by decide) h)))
    (SiteRange.join (row p 0x4997 0x4999 [0x41, 0x56]
      stackForm rules.stack (stackPush (fun _ h => .pushRex 0x41 0x56 (by decide) (by decide) h)))
    (row p 0x4999 0x499b [0x41, 0x55]
      stackForm rules.stack (stackPush (fun _ h => .pushRex 0x41 0x55 (by decide) (by decide) h))))))
    (SiteRange.join (SiteRange.join (row p 0x499b 0x499d [0x41, 0x54]
      stackForm rules.stack (stackPush (fun _ h => .pushRex 0x41 0x54 (by decide) (by decide) h)))
    (SiteRange.join (row p 0x499d 0x499e [0x53]
      stackForm rules.stack (stackPush (fun _ h => .push 0x53 (by decide) h)))
    (row p 0x499e 0x49a2 [0x48, 0x83, 0xec, 0x28]
      regAluForm rules.alu (arithmetic (.sub_r64_imm8 0x48 0xec 0x28 (by decide) (by decide) (by decide))))))
    (SiteRange.join (row p 0x49a2 0x49a9 [0x48, 0x8d, 0x3d, 0xfb, 0x2f, 0xde, 0x00]
      RegMove.form rules.move (move (.lea_r64 0x48 (by decide) 7 (.rip 0xde2ffb) (by decide) (by decide) (by decide))))
    (SiteRange.join (row p 0x49a9 0x49b3 [0x48, 0xbe, 0x00, 0x00, 0xef, 0x03, 0x01, 0x00, 0x00, 0x00]
      RegMove.form rules.move (move (.mov_r64_imm64 0x48 0xbe (by decide) (by decide) 0x103ef0000)))
    (row p 0x49b3 0x49b8 [0xe8, 0x2d, 0xcf, 0xff, 0xff]
      callForm rules.call (call32 0xffffcf2d))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (row p 0x49b8 0x49bb [0x41, 0x89, 0xc7]
      RegMove.form rules.move (move (.mov_r32_r32_rex 0x41 0xc7 (by decide) (by decide))))
    (SiteRange.join (row p 0x49bb 0x49c0 [0xe8, 0xa4, 0xb7, 0xff, 0xff]
      callForm rules.call (call32 0xffffb7a4))
    (row p 0x49c0 0x49c3 [0x49, 0x89, 0xc1]
      RegMove.form rules.move (move (.mov_r64_r64 0x49 0xc1 (by decide) (by decide))))))
    (SiteRange.join (row p 0x49c3 0x49c6 [0x45, 0x85, 0xff]
      regLogicForm rules.logic (logical (fun _ => .test_r32_r32_rex 0x45 0xff (by decide) (by decide))))
    (SiteRange.join (row p 0x49c6 0x49c9 [0x0f, 0x94, 0xc0]
      condForm rules.cond (conditional 4 (.set8 0xc0 (by decide) (by decide))))
    (row p 0x49c9 0x49cc [0x4d, 0x85, 0xc9]
      regLogicForm rules.logic (logical (fun _ => .test_r64_r64 0x4d 0xc9 (by decide) (by decide)))))))
    (SiteRange.join (SiteRange.join (row p 0x49cc 0x49d0 [0x41, 0x0f, 0x94, 0xc5]
      condForm rules.cond (conditional 4 (.set8Rex 0x41 0xc5 (by decide) (by decide))))
    (SiteRange.join (row p 0x49d0 0x49d3 [0x41, 0x08, 0xc5]
      regLogicForm rules.logic (logical (fun _ => .or_r8_r8_rex 0x41 0xc5 (by decide) (by decide))))
    (row p 0x49d3 0x49d6 [0x45, 0x31, 0xd2]
      regLogicForm rules.logic (logical (fun _ => .xor_r32_r32_rex 0x45 0xd2 (by decide) (by decide))))))
    (SiteRange.join (row p 0x49d6 0x49dc [0x41, 0xbc, 0x00, 0x00, 0x00, 0x02]
      RegMove.form rules.move (move (.mov_r32_imm32_rex 0x41 0xbc (by decide) (by decide) 0x2000000)))
    (SiteRange.join (row p 0x49dc 0x49e2 [0x41, 0xbe, 0x00, 0x10, 0x00, 0x00]
      RegMove.form rules.move (move (.mov_r32_imm32_rex 0x41 0xbe (by decide) (by decide) 0x1000)))
    (row p 0x49e2 0x49e9 [0x4c, 0x8d, 0x3d, 0xc7, 0x33, 0xde, 0x00]
      RegMove.form rules.move (move (.lea_r64 0x4c (by decide) 7 (.rip 0xde33c7) (by decide) (by decide) (by decide)))))))))

private theorem span49e9 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x49e9 0x4a05 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (row p 0x49e9 0x49ec [0x45, 0x31, 0xc0]
      regLogicForm rules.logic (logical (fun _ => .xor_r32_r32_rex 0x45 0xc0 (by decide) (by decide))))
    (row p 0x49ec 0x49f1 [0xba, 0x05, 0x00, 0x00, 0x00]
      RegMove.form rules.move (move (.mov_r32_imm32 0xba (by decide) 0x5))))
    (SiteRange.join (row p 0x49f1 0x49f4 [0x44, 0x29, 0xc2]
      regAluForm rules.alu (arithmetic (.sub_r32_r32_rex 0x44 0xc2 (by decide) (by decide))))
    (row p 0x49f4 0x49f7 [0x44, 0x89, 0xc0]
      RegMove.form rules.move (move (.mov_r32_r32_rex 0x44 0xc0 (by decide) (by decide))))))
    (SiteRange.join (SiteRange.join (row p 0x49f7 0x49fb [0x48, 0x8d, 0x34, 0x28]
      RegMove.form rules.move (move (.lea_r64 0x48 (by decide) 6 (.sib 0 (some 5) 0 .none) (by decide) (by decide) (by decide))))
    (row p 0x49fb 0x49ff [0x48, 0x83, 0xc6, 0xd2]
      regAluForm rules.alu (arithmetic (.add_r64_imm8 0x48 0xc6 0xd2 (by decide) (by decide) (by decide)))))
    (SiteRange.join (row p 0x49ff 0x4a01 [0x31, 0xff]
      regLogicForm rules.logic (logical (fun _ => .xor_r32_r32 0xff (by decide))))
    (row p 0x4a01 0x4a05 [0x31, 0xc0]
      regLogicForm rules.logic (logical (fun _ => .xor_r32_r32 0xc0 (by decide)))))))

private theorem span4a05 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x4a05 0x4a4f :=
  (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (row p 0x4a05 0x4a08 [0x48, 0x85, 0xc0]
      regLogicForm rules.logic (logical (fun _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide))))
    (row p 0x4a08 0x4a0e [0x0f, 0x8e, 0xb3, 0x01, 0x00, 0x00]
      jumpForm rules.jump (branch32 14 0x1b3)))
    (SiteRange.join (row p 0x4a0e 0x4a11 [0x48, 0x39, 0xd0]
      regAluForm rules.alu (arithmetic (.cmp_r64_r64 0x48 0xd0 (by decide) (by decide))))
    (row p 0x4a11 0x4a17 [0x0f, 0x8f, 0xaa, 0x01, 0x00, 0x00]
      jumpForm rules.jump (branch32 15 0x1aa))))
    (SiteRange.join (SiteRange.join (row p 0x4a17 0x4a1a [0x41, 0x01, 0xc0]
      regAluForm rules.alu (arithmetic (.add_r32_r32_rex 0x41 0xc0 (by decide) (by decide))))
    (row p 0x4a1a 0x4a1e [0x41, 0x83, 0xf8, 0x04]
      regAluForm rules.alu (arithmetic (.cmp_r32_imm8_rex 0x41 0xf8 0x4 (by decide) (by decide) (by decide)))))
    (SiteRange.join (row p 0x4a1e 0x4a20 [0x76, 0xcc]
      jumpForm rules.jump (branch8 6 0xcc))
    (row p 0x4a20 0x4a24 [0x44, 0x89, 0x65, 0xcc]
      storeForm rules.store (by
        intro s _ ip op
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 5 (.d8 0xcc)).addr s (offsetBy (pcAt 0x4a20) 4)) 4 := op
        exact ⟨_, ⟨_, _, _, _, .mov_m32_r32 0x44 (by decide) 4 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact mem.perms.2⟩, rfl⟩, retained 0x4a20⟩)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (row p 0x4a24 0x4a28 [0x80, 0x7d, 0xd2, 0x10]
      ReadAlu.Form rules.readAlu (by
        intro s _ ip op
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 5 (.d8 0xd2)).addr s (offsetBy (pcAt 0x4a24) 4)) 1 := op
        let effect := cmpM8Imm8Effect s.RIP 4 (.base 5 (.d8 0xd2)) 0x10 s
        let out := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0x4a24)) effect
        refine ⟨out, ⟨_, _, _, effect, .cmp_m8_imm8 (.base 5 (.d8 0xd2)) (by decide) (by decide) (by decide) 0x10,
          ⟨rfl, by rw [ip]; exact mem.perms.1⟩, fun _ h => h⟩, ?_⟩
        exact (FlagSet.zf (known := out) rfl).project (by decide +kernel)))
    (row p 0x4a28 0x4a2e [0x0f, 0x85, 0xcf, 0x01, 0x00, 0x00]
      jumpForm rules.jump (branch32 5 0x1cf)))
    (SiteRange.join (row p 0x4a2e 0x4a32 [0x44, 0x8b, 0x65, 0xd3]
      loadForm rules.load (by
        intro s _ ip op
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 5 (.d8 0xd3)).addr s (offsetBy (pcAt 0x4a2e) 4)) 4 := op
        exact ⟨_, ⟨_, _, _, _, _, .r32Rex 0x44 (by decide) 4 (.base 5 (.d8 0xd3)) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact mem.perms.1⟩, rfl⟩, retained 0x4a2e⟩))
    (row p 0x4a32 0x4a35 [0x45, 0x85, 0xe4]
      regLogicForm rules.logic (logical (fun _ => .test_r32_r32_rex 0x45 0xe4 (by decide) (by decide))))))
    (SiteRange.join (SiteRange.join (row p 0x4a35 0x4a3b [0x0f, 0x84, 0xc2, 0x01, 0x00, 0x00]
      jumpForm rules.jump (branch32 4 0x1c2))
    (row p 0x4a3b 0x4a42 [0x41, 0x81, 0xfc, 0x00, 0x00, 0x20, 0x00]
      regAluForm rules.alu (arithmetic (.cmp_r32_imm32_rex 0x41 0xfc 0x200000 (by decide) (by decide) (by decide)))))
    (SiteRange.join (row p 0x4a42 0x4a48 [0x0f, 0x87, 0xb5, 0x01, 0x00, 0x00]
      jumpForm rules.jump (branch32 7 0x1b5))
    (SiteRange.join (row p 0x4a48 0x4a4c [0x44, 0x88, 0x6d, 0xd7]
      storeForm rules.store (by
        intro s _ ip op
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 5 (.d8 0xd7)).addr s (offsetBy (pcAt 0x4a48) 4)) 1 := op
        exact ⟨_, ⟨_, _, _, _, .mov_m8_r8_rex 0x44 (by decide) 5 (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact mem.perms.2⟩, rfl⟩, retained 0x4a48⟩))
    (row p 0x4a4c 0x4a4f [0x45, 0x31, 0xc0]
      regLogicForm rules.logic (logical (fun _ => .xor_r32_r32_rex 0x45 0xc0 (by decide) (by decide)))))))))

private theorem span4a4f (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x4a4f 0x4a68 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (row p 0x4a4f 0x4a52 [0x44, 0x89, 0xe2]
      RegMove.form rules.move (move (.mov_r32_r32_rex 0x44 0xe2 (by decide) (by decide))))
    (row p 0x4a52 0x4a55 [0x44, 0x29, 0xc2]
      regAluForm rules.alu (arithmetic (.sub_r32_r32_rex 0x44 0xc2 (by decide) (by decide)))))
    (SiteRange.join (row p 0x4a55 0x4a58 [0x44, 0x39, 0xf2]
      regAluForm rules.alu (arithmetic (.cmp_r32_r32_rex 0x44 0xf2 (by decide) (by decide))))
    (row p 0x4a58 0x4a5c [0x41, 0x0f, 0x43, 0xd6]
      condForm rules.cond (conditional 3 (.cmov32Rex 0x41 0xd6 (by decide) (by decide))))))
    (SiteRange.join (SiteRange.join (row p 0x4a5c 0x4a5f [0x44, 0x89, 0xc6]
      RegMove.form rules.move (move (.mov_r32_r32_rex 0x44 0xc6 (by decide) (by decide))))
    (row p 0x4a5f 0x4a62 [0x4c, 0x01, 0xfe]
      regAluForm rules.alu (arithmetic (.add_r64_r64 0x4c 0xfe (by decide) (by decide)))))
    (SiteRange.join (row p 0x4a62 0x4a64 [0x31, 0xff]
      regLogicForm rules.logic (logical (fun _ => .xor_r32_r32 0xff (by decide))))
    (row p 0x4a64 0x4a68 [0x31, 0xc0]
      regLogicForm rules.logic (logical (fun _ => .xor_r32_r32 0xc0 (by decide)))))))

private theorem span4a68 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x4a68 0x4a95 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (row p 0x4a68 0x4a6e [0x41, 0xbd, 0x01, 0x00, 0x00, 0x00]
      RegMove.form rules.move (move (.mov_r32_imm32_rex 0x41 0xbd (by decide) (by decide) 0x1)))
    (row p 0x4a6e 0x4a71 [0x48, 0x85, 0xc0]
      regLogicForm rules.logic (logical (fun _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide)))))
    (SiteRange.join (row p 0x4a71 0x4a77 [0x0f, 0x8e, 0x5c, 0x01, 0x00, 0x00]
      jumpForm rules.jump (branch32 14 0x15c))
    (SiteRange.join (row p 0x4a77 0x4a7a [0x48, 0x39, 0xd0]
      regAluForm rules.alu (arithmetic (.cmp_r64_r64 0x48 0xd0 (by decide) (by decide))))
    (row p 0x4a7a 0x4a80 [0x0f, 0x8f, 0x53, 0x01, 0x00, 0x00]
      jumpForm rules.jump (branch32 15 0x153)))))
    (SiteRange.join (SiteRange.join (row p 0x4a80 0x4a83 [0x41, 0x01, 0xc0]
      regAluForm rules.alu (arithmetic (.add_r32_r32_rex 0x41 0xc0 (by decide) (by decide))))
    (SiteRange.join (row p 0x4a83 0x4a86 [0x45, 0x39, 0xe0]
      regAluForm rules.alu (arithmetic (.cmp_r32_r32_rex 0x45 0xe0 (by decide) (by decide))))
    (row p 0x4a86 0x4a88 [0x72, 0xc7]
      jumpForm rules.jump (branch8 2 0xc7))))
    (SiteRange.join (row p 0x4a88 0x4a8c [0x4c, 0x89, 0x55, 0xb8]
      movStoreForm rules.wordStore (by
        intro s _ ip op
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 5 (.d8 0xb8)).addr s (offsetBy (pcAt 0x4a88) 4)) 8 := op
        exact ⟨knownAt (pcAt 0x4a88),
          ⟨0x4c, 2, (AddrMode.base 5 (.d8 0xb8)), by decide, by decide, by decide, by decide, rfl,
            ⟨rfl, by rw [ip]; exact mem.perms.2⟩, fun _ h => h⟩,
          retained 0x4a88⟩))
    (SiteRange.join (row p 0x4a8c 0x4a90 [0x4c, 0x89, 0x4d, 0xc0]
      movStoreForm rules.wordStore (by
        intro s _ ip op
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 5 (.d8 0xc0)).addr s (offsetBy (pcAt 0x4a8c) 4)) 8 := op
        exact ⟨knownAt (pcAt 0x4a8c),
          ⟨0x4c, 1, (AddrMode.base 5 (.d8 0xc0)), by decide, by decide, by decide, by decide, rfl,
            ⟨rfl, by rw [ip]; exact mem.perms.2⟩, fun _ h => h⟩,
          retained 0x4a8c⟩))
    (row p 0x4a90 0x4a95 [0xe8, 0xcf, 0xb6, 0xff, 0xff]
      callForm rules.call (call32 0xffffb6cf))))))

private theorem span4a95 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x4a95 0x4ad1 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (row p 0x4a95 0x4a99 [0x48, 0x2b, 0x45, 0xc0]
      ReadAlu.Form rules.readAlu (by
        intro s _ ip op
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 5 (.d8 0xc0)).addr s (offsetBy (pcAt 0x4a95) 4)) 8 := op
        let effect := subR64M64Effect s.RIP (gprNumber 0 0 0) (.base 5 (.d8 0xc0)) s
        let out := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0x4a95)) effect
        refine ⟨out, ⟨_, _, _, effect, .sub_r64_m64 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact mem.perms.1⟩, fun _ h => h⟩, ?_⟩
        exact (FlagSet.single (known := out) (i := 0) rfl).project (by decide +kernel)))
    (SiteRange.join (row p 0x4a99 0x4a9c [0x0f, 0x92, 0xc1]
      condForm rules.cond (conditional 2 (.set8 0xc1 (by decide) (by decide))))
    (row p 0x4a9c 0x4a9f [0x0a, 0x4d, 0xd7]
      ReadAlu.Form rules.readAlu (by
        intro s _ ip op
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 5 (.d8 0xd7)).addr s (offsetBy (pcAt 0x4a9c) 3)) 1 := op
        let effect := orR8M8Effect s.RIP 3 (gprNumber 0 0 1) (.base 5 (.d8 0xd7)) s
        let out := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0x4a9c)) effect
        refine ⟨out, ⟨_, _, _, effect, .or_r8_m8 1 (by decide) (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact mem.perms.1⟩, fun _ h => h⟩, ?_⟩
        exact (FlagSet.zf (known := out) rfl).project (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (row p 0x4a9f 0x4aa2 [0x80, 0xf9, 0x01]
      regAluForm rules.alu (arithmetic (.cmp_r8_imm8 0xf9 1 (by decide) (by decide) (by decide))))
    (row p 0x4aa2 0x4aa8 [0x0f, 0x84, 0x4e, 0x01, 0x00, 0x00]
      jumpForm rules.jump (branch32 4 0x14e)))
    (row p 0x4aa8 0x4ab5 [0xeb, 0x0b]
      jumpForm rules.jump (jump8 0x0b))))
    (SiteRange.join (SiteRange.join (row p 0x4ab5 0x4ab8 [0x4c, 0x89, 0xff]
      RegMove.form rules.move (move (.mov_r64_r64 0x4c 0xff (by decide) (by decide))))
    (SiteRange.join (row p 0x4ab8 0x4abb [0x44, 0x89, 0xe6]
      RegMove.form rules.move (move (.mov_r32_r32_rex 0x44 0xe6 (by decide) (by decide))))
    (row p 0x4abb 0x4ac0 [0xe8, 0xea, 0xd8, 0xff, 0xff]
      callForm rules.call (call32 0xffffd8ea))))
    (SiteRange.join (SiteRange.join (row p 0x4ac0 0x4ac3 [0x41, 0x89, 0xd4]
      RegMove.form rules.move (move (.mov_r32_r32_rex 0x41 0xd4 (by decide) (by decide))))
    (row p 0x4ac3 0x4ac8 [0x41, 0x8d, 0x4c, 0x24, 0xff]
      RegMove.form rules.move (move (.lea_r32_rex 0x41 (by decide) 1 (.sib 12 none 0 (.d8 0xff)) (by decide) (by decide) (by decide)))))
    (SiteRange.join (row p 0x4ac8 0x4acb [0x3b, 0x4d, 0xcc]
      ReadAlu.Form rules.readAlu (by
        intro s _ ip op
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 5 (.d8 0xcc)).addr s (offsetBy (pcAt 0x4ac8) 3)) 4 := op
        let effect := cmpR32M32Effect s.RIP 3 (gprNumber 0 0 1) (.base 5 (.d8 0xcc)) s
        let out := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0x4ac8)) effect
        refine ⟨out, ⟨_, _, _, effect, .cmp_r32_m32 1 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact mem.perms.1⟩, fun _ h => h⟩, ?_⟩
        exact (FlagSet.single (known := out) (i := 0) rfl).project (by decide +kernel)))
    (row p 0x4acb 0x4ad1 [0x0f, 0x83, 0x25, 0x01, 0x00, 0x00]
      jumpForm rules.jump (branch32 3 0x125))))))

private theorem span4ad1 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x4ad1 0x4b0d :=
  (SiteRange.join (SiteRange.join (SiteRange.join (row p 0x4ad1 0x4ad8 [0x48, 0x8d, 0x3d, 0xcc, 0x2e, 0xde, 0x00]
      RegMove.form rules.move (move (.lea_r64 0x48 (by decide) 7 (.rip 0xde2ecc) (by decide) (by decide) (by decide))))
    (SiteRange.join (row p 0x4ad8 0x4adb [0x48, 0x89, 0xc6]
      RegMove.form rules.move (move (.mov_r64_r64 0x48 0xc6 (by decide) (by decide))))
    (row p 0x4adb 0x4ade [0x44, 0x89, 0xe2]
      RegMove.form rules.move (move (.mov_r32_r32_rex 0x44 0xe2 (by decide) (by decide))))))
    (SiteRange.join (SiteRange.join (row p 0x4ade 0x4ae5 [0x48, 0x8d, 0x1d, 0xcb, 0x32, 0xfe, 0x00]
      RegMove.form rules.move (move (.lea_r64 0x48 (by decide) 3 (.rip 0xfe32cb) (by decide) (by decide) (by decide))))
    (row p 0x4ae5 0x4ae8 [0x48, 0x89, 0xd9]
      RegMove.form rules.move (move (.mov_r64_r64 0x48 0xd9 (by decide) (by decide)))))
    (SiteRange.join (row p 0x4ae8 0x4aed [0xe8, 0x95, 0xcf, 0xff, 0xff]
      callForm rules.call (call32 0xffffcf95))
    (row p 0x4aed 0x4aef [0x85, 0xc0]
      regLogicForm rules.logic (logical (fun _ => .test_r32_r32 0xc0 (by decide)))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (row p 0x4aef 0x4af5 [0x0f, 0x84, 0x01, 0x01, 0x00, 0x00]
      jumpForm rules.jump (branch32 4 0x101))
    (row p 0x4af5 0x4af8 [0x48, 0x89, 0xdf]
      RegMove.form rules.move (move (.mov_r64_r64 0x48 0xdf (by decide) (by decide)))))
    (SiteRange.join (row p 0x4af8 0x4afa [0x89, 0xc6]
      RegMove.form rules.move (move (.mov_r32_r32 0xc6 (by decide))))
    (row p 0x4afa 0x4aff [0xe8, 0xc8, 0xe0, 0xff, 0xff]
      callForm rules.call (call32 0xffffe0c8))))
    (SiteRange.join (SiteRange.join (row p 0x4aff 0x4b01 [0x85, 0xd2]
      regLogicForm rules.logic (logical (fun _ => .test_r32_r32 0xd2 (by decide))))
    (row p 0x4b01 0x4b07 [0x0f, 0x84, 0xef, 0x00, 0x00, 0x00]
      jumpForm rules.jump (branch32 4 0xef)))
    (SiteRange.join (row p 0x4b07 0x4b0a [0x49, 0x89, 0xc0]
      RegMove.form rules.move (move (.mov_r64_r64 0x49 0xc0 (by decide) (by decide))))
    (row p 0x4b0a 0x4b0d [0x41, 0x89, 0xd1]
      RegMove.form rules.move (move (.mov_r32_r32_rex 0x41 0xd1 (by decide) (by decide))))))))

private theorem span4b0d (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x4b0d 0x4b34 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (row p 0x4b0d 0x4b10 [0x8b, 0x5d, 0xcc]
      loadForm rules.load (by
        intro s _ ip op
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 5 (.d8 0xcc)).addr s (offsetBy (pcAt 0x4b0d) 3)) 4 := op
        exact ⟨_, ⟨_, _, _, _, _, .r32Low 3 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact mem.perms.1⟩, rfl⟩, retained 0x4b0d⟩))
    (SiteRange.join (row p 0x4b10 0x4b13 [0x44, 0x29, 0xe3]
      regAluForm rules.alu (arithmetic (.sub_r32_r32_rex 0x44 0xe3 (by decide) (by decide))))
    (row p 0x4b13 0x4b16 [0x41, 0x89, 0xdc]
      RegMove.form rules.move (move (.mov_r32_r32_rex 0x41 0xdc (by decide) (by decide))))))
    (SiteRange.join (row p 0x4b16 0x4b1a [0xc6, 0x45, 0xd2, 0x11]
      storeForm rules.store (by
        intro s _ ip op
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 5 (.d8 0xd2)).addr s (offsetBy (pcAt 0x4b16) 4)) 1 := op
        exact ⟨_, ⟨_, _, _, _, .mov_m8_imm8 (.base 5 (.d8 0xd2)) (by decide) (by decide) (by decide) 0x11,
          ⟨rfl, by rw [ip]; exact mem.perms.2⟩, rfl⟩, retained 0x4b16⟩))
    (SiteRange.join (row p 0x4b1a 0x4b1e [0x48, 0x8d, 0x45, 0xd3]
      RegMove.form rules.move (move (.lea_r64 0x48 (by decide) 0 (.base 5 (.d8 0xd3)) (by decide) (by decide) (by decide))))
    (row p 0x4b1e 0x4b20 [0x31, 0xc9]
      regLogicForm rules.logic (logical (fun _ => .xor_r32_r32 0xc9 (by decide)))))))
    (SiteRange.join (SiteRange.join (row p 0x4b20 0x4b23 [0x44, 0x89, 0xca]
      RegMove.form rules.move (move (.mov_r32_r32_rex 0x44 0xca (by decide) (by decide))))
    (SiteRange.join (row p 0x4b23 0x4b25 [0xd3, 0xea]
      regLogicForm rules.logic (by
        intro s _ _ _
        let count := shiftCount 32 ((Operand.reg 1 : Operand 8).read s)
        exact ⟨shiftKnown (knownAt (pcAt 0x4b23)) count, ⟨_, .shr_r32_cl
          0xea (by decide) (by decide), fun _ h => h⟩, (FlagSet.empty _).project (by decide +kernel)⟩))
    (row p 0x4b25 0x4b27 [0x88, 0x10]
      storeForm rules.store (by
        intro s _ ip op
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 0 .none).addr s (offsetBy (pcAt 0x4b25) 2)) 1 := op
        exact ⟨_, ⟨_, _, _, _, .mov_m8_r8 2 (by decide) (.base 0 .none) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact mem.perms.2⟩, rfl⟩, retained 0x4b25⟩))))
    (SiteRange.join (SiteRange.join (row p 0x4b27 0x4b2b [0x48, 0x83, 0xc1, 0x08]
      regAluForm rules.alu (arithmetic (.add_r64_imm8 0x48 0xc1 0x8 (by decide) (by decide) (by decide))))
    (row p 0x4b2b 0x4b2e [0x48, 0xff, 0xc0]
      regAluForm rules.alu (increment (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide)))))
    (SiteRange.join (row p 0x4b2e 0x4b32 [0x48, 0x83, 0xf9, 0x20]
      regAluForm rules.alu (arithmetic (.cmp_r64_imm8 0x48 0xf9 0x20 (by decide) (by decide) (by decide))))
    (row p 0x4b32 0x4b34 [0x75, 0xec]
      jumpForm rules.jump (branch8 5 0xec))))))

private theorem span4b34 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x4b34 0x4b56 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (row p 0x4b34 0x4b37 [0x45, 0x31, 0xd2]
      regLogicForm rules.logic (logical (fun _ => .xor_r32_r32_rex 0x45 0xd2 (by decide) (by decide))))
    (row p 0x4b37 0x4b3c [0xba, 0x05, 0x00, 0x00, 0x00]
      RegMove.form rules.move (move (.mov_r32_imm32 0xba (by decide) 0x5))))
    (SiteRange.join (row p 0x4b3c 0x4b3f [0x44, 0x29, 0xd2]
      regAluForm rules.alu (arithmetic (.sub_r32_r32_rex 0x44 0xd2 (by decide) (by decide))))
    (row p 0x4b3f 0x4b42 [0x44, 0x89, 0xd0]
      RegMove.form rules.move (move (.mov_r32_r32_rex 0x44 0xd0 (by decide) (by decide))))))
    (SiteRange.join (SiteRange.join (row p 0x4b42 0x4b46 [0x48, 0x8d, 0x34, 0x28]
      RegMove.form rules.move (move (.lea_r64 0x48 (by decide) 6 (.sib 0 (some 5) 0 .none) (by decide) (by decide) (by decide))))
    (row p 0x4b46 0x4b4a [0x48, 0x83, 0xc6, 0xd2]
      regAluForm rules.alu (arithmetic (.add_r64_imm8 0x48 0xc6 0xd2 (by decide) (by decide) (by decide)))))
    (SiteRange.join (row p 0x4b4a 0x4b4f [0xbf, 0x01, 0x00, 0x00, 0x00]
      RegMove.form rules.move (move (.mov_r32_imm32 0xbf (by decide) 0x1)))
    (row p 0x4b4f 0x4b56 [0xb8, 0x01, 0x00, 0x00, 0x00]
      RegMove.form rules.move (move (.mov_r32_imm32 0xb8 (by decide) 0x1))))))

private theorem span4b56 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x4b56 0x4b8b :=
  (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (row p 0x4b56 0x4b59 [0x48, 0x85, 0xc0]
      regLogicForm rules.logic (logical (fun _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide))))
    (row p 0x4b59 0x4b5b [0x7e, 0x78]
      jumpForm rules.jump (branch8 14 0x78)))
    (SiteRange.join (row p 0x4b5b 0x4b5e [0x48, 0x39, 0xd0]
      regAluForm rules.alu (arithmetic (.cmp_r64_r64 0x48 0xd0 (by decide) (by decide))))
    (row p 0x4b5e 0x4b60 [0x7f, 0x73]
      jumpForm rules.jump (branch8 15 0x73))))
    (SiteRange.join (SiteRange.join (row p 0x4b60 0x4b63 [0x41, 0x01, 0xc2]
      regAluForm rules.alu (arithmetic (.add_r32_r32_rex 0x41 0xc2 (by decide) (by decide))))
    (row p 0x4b63 0x4b67 [0x41, 0x83, 0xfa, 0x05]
      regAluForm rules.alu (arithmetic (.cmp_r32_imm8_rex 0x41 0xfa 0x5 (by decide) (by decide) (by decide)))))
    (SiteRange.join (row p 0x4b67 0x4b69 [0x72, 0xce]
      jumpForm rules.jump (branch8 2 0xce))
    (row p 0x4b69 0x4b6c [0x45, 0x31, 0xd2]
      regLogicForm rules.logic (logical (fun _ => .xor_r32_r32_rex 0x45 0xd2 (by decide) (by decide)))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (row p 0x4b6c 0x4b6f [0x44, 0x89, 0xca]
      RegMove.form rules.move (move (.mov_r32_r32_rex 0x44 0xca (by decide) (by decide))))
    (row p 0x4b6f 0x4b72 [0x44, 0x29, 0xd2]
      regAluForm rules.alu (arithmetic (.sub_r32_r32_rex 0x44 0xd2 (by decide) (by decide)))))
    (SiteRange.join (row p 0x4b72 0x4b75 [0x44, 0x39, 0xf2]
      regAluForm rules.alu (arithmetic (.cmp_r32_r32_rex 0x44 0xf2 (by decide) (by decide))))
    (row p 0x4b75 0x4b79 [0x41, 0x0f, 0x43, 0xd6]
      condForm rules.cond (conditional 3 (.cmov32Rex 0x41 0xd6 (by decide) (by decide))))))
    (SiteRange.join (SiteRange.join (row p 0x4b79 0x4b7c [0x44, 0x89, 0xd6]
      RegMove.form rules.move (move (.mov_r32_r32_rex 0x44 0xd6 (by decide) (by decide))))
    (row p 0x4b7c 0x4b7f [0x4c, 0x01, 0xc6]
      regAluForm rules.alu (arithmetic (.add_r64_r64 0x4c 0xc6 (by decide) (by decide)))))
    (SiteRange.join (row p 0x4b7f 0x4b84 [0xbf, 0x01, 0x00, 0x00, 0x00]
      RegMove.form rules.move (move (.mov_r32_imm32 0xbf (by decide) 0x1)))
    (row p 0x4b84 0x4b8b [0xb8, 0x01, 0x00, 0x00, 0x00]
      RegMove.form rules.move (move (.mov_r32_imm32 0xb8 (by decide) 0x1)))))))

private theorem span4b8b (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x4b8b 0x4bc1 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (row p 0x4b8b 0x4b8e [0x48, 0x85, 0xc0]
      regLogicForm rules.logic (logical (fun _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide))))
    (row p 0x4b8e 0x4b90 [0x7e, 0x43]
      jumpForm rules.jump (branch8 14 0x43)))
    (SiteRange.join (row p 0x4b90 0x4b93 [0x48, 0x39, 0xd0]
      regAluForm rules.alu (arithmetic (.cmp_r64_r64 0x48 0xd0 (by decide) (by decide))))
    (row p 0x4b93 0x4b95 [0x7f, 0x3e]
      jumpForm rules.jump (branch8 15 0x3e))))
    (SiteRange.join (SiteRange.join (row p 0x4b95 0x4b98 [0x41, 0x01, 0xc2]
      regAluForm rules.alu (arithmetic (.add_r32_r32_rex 0x41 0xc2 (by decide) (by decide))))
    (row p 0x4b98 0x4b9b [0x45, 0x39, 0xca]
      regAluForm rules.alu (arithmetic (.cmp_r32_r32_rex 0x45 0xca (by decide) (by decide)))))
    (SiteRange.join (row p 0x4b9b 0x4b9d [0x72, 0xcf]
      jumpForm rules.jump (branch8 2 0xcf))
    (row p 0x4b9d 0x4ba2 [0xe8, 0xa6, 0xe3, 0xff, 0xff]
      callForm rules.call (call32 0xffffe3a6)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (row p 0x4ba2 0x4ba4 [0x85, 0xc0]
      regLogicForm rules.logic (logical (fun _ => .test_r32_r32 0xc0 (by decide))))
    (row p 0x4ba4 0x4ba8 [0x4c, 0x8b, 0x55, 0xb8]
      movLoadForm rules.wordLoad (by
        intro s _ ip op
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 5 (.d8 0xb8)).addr s (offsetBy (pcAt 0x4ba4) 4)) 8 := op
        exact ⟨knownAt (pcAt 0x4ba4),
          ⟨0x4c, 2, (AddrMode.base 5 (.d8 0xb8)), by decide, by decide, by decide, by decide, rfl,
            ⟨rfl, by rw [ip]; exact mem.perms.1⟩, fun _ h => h⟩,
          retained 0x4ba4⟩)))
    (SiteRange.join (row p 0x4ba8 0x4baa [0x75, 0x60]
      jumpForm rules.jump (branch8 5 0x60))
    (row p 0x4baa 0x4bad [0x41, 0xff, 0xc2]
      regAluForm rules.alu (increment (.inc_r32_rex 0x41 0xc2 (by decide) (by decide) (by decide))))))
    (SiteRange.join (SiteRange.join (row p 0x4bad 0x4bb1 [0x41, 0x83, 0xfa, 0xff]
      regAluForm rules.alu (arithmetic (.cmp_r32_imm8_rex 0x41 0xfa 0xff (by decide) (by decide) (by decide))))
    (row p 0x4bb1 0x4bb5 [0x4c, 0x8b, 0x4d, 0xc0]
      movLoadForm rules.wordLoad (by
        intro s _ ip op
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 5 (.d8 0xc0)).addr s (offsetBy (pcAt 0x4bb1) 4)) 8 := op
        exact ⟨knownAt (pcAt 0x4bb1),
          ⟨0x4c, 1, (AddrMode.base 5 (.d8 0xc0)), by decide, by decide, by decide, by decide, rfl,
            ⟨rfl, by rw [ip]; exact mem.perms.1⟩, fun _ h => h⟩,
          retained 0x4bb1⟩)))
    (SiteRange.join (row p 0x4bb5 0x4bb9 [0x44, 0x8a, 0x6d, 0xd7]
      loadForm rules.load (by
        intro s _ ip op
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 5 (.d8 0xd7)).addr s (offsetBy (pcAt 0x4bb5) 4)) 1 := op
        exact ⟨_, ⟨_, _, _, _, _, .r8Rex 0x44 (by decide) 5 (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact mem.perms.1⟩, rfl⟩, retained 0x4bb5⟩))
    (SiteRange.join (row p 0x4bb9 0x4bbf [0x0f, 0x85, 0x2a, 0xfe, 0xff, 0xff]
      jumpForm rules.jump (branch32 5 0xfffffe2a))
    (row p 0x4bbf 0x4bc1 [0xeb, 0x41]
      jumpForm rules.jump (jump8 0x41)))))))

private theorem span4bc1 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x4bc1 0x4bdf :=
  (SiteRange.join (SiteRange.join (SiteRange.join (row p 0x4bc1 0x4bc4 [0x48, 0x85, 0xc0]
      regLogicForm rules.logic (logical (fun _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide))))
    (row p 0x4bc4 0x4bc7 [0x0f, 0x95, 0xc0]
      condForm rules.cond (conditional 5 (.set8 0xc0 (by decide) (by decide)))))
    (SiteRange.join (row p 0x4bc7 0x4bca [0x45, 0x85, 0xc0]
      regLogicForm rules.logic (logical (fun _ => .test_r32_r32_rex 0x45 0xc0 (by decide) (by decide))))
    (row p 0x4bca 0x4bcd [0x0f, 0x95, 0xc1]
      condForm rules.cond (conditional 5 (.set8 0xc1 (by decide) (by decide))))))
    (SiteRange.join (SiteRange.join (row p 0x4bcd 0x4bcf [0x08, 0xc1]
      regLogicForm rules.logic (logical (fun _ => .or_r8_r8 0xc1 (by decide) (by decide) (by decide))))
    (row p 0x4bcf 0x4bd3 [0x44, 0x0f, 0xb6, 0xe9]
      RegMove.form rules.move (move (.movzx_r32_r8_rex 0x44 (by decide) 0xe9 (by decide)))))
    (SiteRange.join (row p 0x4bd3 0x4bda [0x48, 0x8d, 0x3d, 0xca, 0x2d, 0xde, 0x00]
      RegMove.form rules.move (move (.lea_r64 0x48 (by decide) 7 (.rip 0xde2dca) (by decide) (by decide) (by decide))))
    (row p 0x4bda 0x4bdf [0xbe, 0x0c, 0x04, 0x00, 0x00]
      RegMove.form rules.move (move (.mov_r32_imm32 0xbe (by decide) 0x40c))))))

private theorem span4bdf (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x4bdf 0x4c0f :=
  (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (row p 0x4bdf 0x4be4 [0xe8, 0xe8, 0xcc, 0xff, 0xff]
      callForm rules.call (call32 0xffffcce8))
    (row p 0x4be4 0x4be7 [0x44, 0x89, 0xe8]
      RegMove.form rules.move (move (.mov_r32_r32_rex 0x44 0xe8 (by decide) (by decide)))))
    (SiteRange.join (row p 0x4be7 0x4beb [0x48, 0x83, 0xc4, 0x28]
      regAluForm rules.alu (arithmetic (.add_r64_imm8 0x48 0xc4 0x28 (by decide) (by decide) (by decide))))
    (row p 0x4beb 0x4bec [0x5b]
      stackForm rules.stack (stackPop (fun _ h => .pop 0x5b (by decide) h)))))
    (SiteRange.join (SiteRange.join (row p 0x4bec 0x4bee [0x41, 0x5c]
      stackForm rules.stack (stackPop (fun _ h => .popRex 0x41 0x5c (by decide) (by decide) h)))
    (row p 0x4bee 0x4bf0 [0x41, 0x5d]
      stackForm rules.stack (stackPop (fun _ h => .popRex 0x41 0x5d (by decide) (by decide) h))))
    (SiteRange.join (row p 0x4bf0 0x4bf2 [0x41, 0x5e]
      stackForm rules.stack (stackPop (fun _ h => .popRex 0x41 0x5e (by decide) (by decide) h)))
    (row p 0x4bf2 0x4bf4 [0x41, 0x5f]
      stackForm rules.stack (stackPop (fun _ h => .popRex 0x41 0x5f (by decide) (by decide) h))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (row p 0x4bf4 0x4bf5 [0x5d]
      stackForm rules.stack (stackPop (fun _ h => .pop 0x5d (by decide) h)))
    (row p 0x4bf5 0x4bf6 [0xc3]
      retForm rules.ret (returnNear (i := 0x4bf5))))
    (SiteRange.join (row p 0x4bf6 0x4bfb [0xe8, 0x14, 0x00, 0x00, 0x00]
      callForm rules.call (call32 0x14))
    (row p 0x4bfb 0x4bfd [0xeb, 0xd6]
      jumpForm rules.jump (jump8 0xd6))))
    (SiteRange.join (SiteRange.join (row p 0x4bfd 0x4c02 [0xe8, 0x0d, 0x00, 0x00, 0x00]
      callForm rules.call (call32 0xd))
    (row p 0x4c02 0x4c08 [0x41, 0xbd, 0x01, 0x00, 0x00, 0x00]
      RegMove.form rules.move (move (.mov_r32_imm32_rex 0x41 0xbd (by decide) (by decide) 0x1))))
    (SiteRange.join (row p 0x4c08 0x4c0a [0xeb, 0xc9]
      jumpForm rules.jump (jump8 0xc9))
    (SiteRange.join (row p 0x4c0a 0x4c0d [0x45, 0x31, 0xed]
      regLogicForm rules.logic (logical (fun _ => .xor_r32_r32_rex 0x45 0xed (by decide) (by decide))))
    (row p 0x4c0d 0x4c0f [0xeb, 0xc4]
      jumpForm rules.jump (jump8 0xc4)))))))

private theorem span4c0f (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x4c0f 0x4c33 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (row p 0x4c0f 0x4c10 [0x55]
      stackForm rules.stack (stackPush (fun _ h => .push 0x55 (by decide) h)))
    (row p 0x4c10 0x4c13 [0x48, 0x89, 0xe5]
      RegMove.form rules.move (move (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)))))
    (SiteRange.join (row p 0x4c13 0x4c17 [0x48, 0x83, 0xec, 0x10]
      regAluForm rules.alu (arithmetic (.sub_r64_imm8 0x48 0xec 0x10 (by decide) (by decide) (by decide))))
    (row p 0x4c17 0x4c1b [0xc6, 0x45, 0xfc, 0x00]
      storeForm rules.store (by
        intro s _ ip op
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 5 (.d8 0xfc)).addr s (offsetBy (pcAt 0x4c17) 4)) 1 := op
        exact ⟨_, ⟨_, _, _, _, .mov_m8_imm8 (.base 5 (.d8 0xfc)) (by decide) (by decide) (by decide) 0x0,
          ⟨rfl, by rw [ip]; exact mem.perms.2⟩, rfl⟩, retained 0x4c17⟩))))
    (SiteRange.join (SiteRange.join (row p 0x4c1b 0x4c22 [0xc7, 0x45, 0xf8, 0x12, 0x00, 0x00, 0x00]
      storeForm rules.store (by
        intro s _ ip op
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 5 (.d8 0xf8)).addr s (offsetBy (pcAt 0x4c1b) 7)) 4 := op
        exact ⟨_, ⟨_, _, _, _, .mov_m32_imm32 (.base 5 (.d8 0xf8)) (by decide) (by decide) (by decide) 0x12,
          ⟨rfl, by rw [ip]; exact mem.perms.2⟩, rfl⟩, retained 0x4c1b⟩))
    (row p 0x4c22 0x4c29 [0x48, 0x8d, 0x3d, 0x7b, 0x2d, 0xde, 0x00]
      RegMove.form rules.move (move (.lea_r64 0x48 (by decide) 7 (.rip 0xde2d7b) (by decide) (by decide) (by decide)))))
    (SiteRange.join (row p 0x4c29 0x4c2e [0xbe, 0x0c, 0x04, 0x00, 0x00]
      RegMove.form rules.move (move (.mov_r32_imm32 0xbe (by decide) 0x40c)))
    (row p 0x4c2e 0x4c33 [0xe8, 0x99, 0xcc, 0xff, 0xff]
      callForm rules.call (call32 0xffffcc99)))))

private theorem span4c33 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x4c33 0x4c55 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (row p 0x4c33 0x4c36 [0x45, 0x31, 0xc0]
      regLogicForm rules.logic (logical (fun _ => .xor_r32_r32_rex 0x45 0xc0 (by decide) (by decide))))
    (row p 0x4c36 0x4c3b [0xbf, 0x01, 0x00, 0x00, 0x00]
      RegMove.form rules.move (move (.mov_r32_imm32 0xbf (by decide) 0x1))))
    (SiteRange.join (row p 0x4c3b 0x4c40 [0xba, 0x05, 0x00, 0x00, 0x00]
      RegMove.form rules.move (move (.mov_r32_imm32 0xba (by decide) 0x5)))
    (row p 0x4c40 0x4c43 [0x44, 0x29, 0xc2]
      regAluForm rules.alu (arithmetic (.sub_r32_r32_rex 0x44 0xc2 (by decide) (by decide))))))
    (SiteRange.join (SiteRange.join (row p 0x4c43 0x4c46 [0x44, 0x89, 0xc0]
      RegMove.form rules.move (move (.mov_r32_r32_rex 0x44 0xc0 (by decide) (by decide))))
    (row p 0x4c46 0x4c4a [0x48, 0x8d, 0x34, 0x28]
      RegMove.form rules.move (move (.lea_r64 0x48 (by decide) 6 (.sib 0 (some 5) 0 .none) (by decide) (by decide) (by decide)))))
    (SiteRange.join (row p 0x4c4a 0x4c4e [0x48, 0x83, 0xc6, 0xf8]
      regAluForm rules.alu (arithmetic (.add_r64_imm8 0x48 0xc6 0xf8 (by decide) (by decide) (by decide))))
    (row p 0x4c4e 0x4c55 [0xb8, 0x01, 0x00, 0x00, 0x00]
      RegMove.form rules.move (move (.mov_r32_imm32 0xb8 (by decide) 0x1))))))

private theorem span4c55 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x4c55 0x4c6e :=
  (SiteRange.join (SiteRange.join (SiteRange.join (row p 0x4c55 0x4c58 [0x48, 0x85, 0xc0]
      regLogicForm rules.logic (logical (fun _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide))))
    (row p 0x4c58 0x4c5a [0x7e, 0x0e]
      jumpForm rules.jump (branch8 14 0xe)))
    (SiteRange.join (row p 0x4c5a 0x4c5d [0x48, 0x39, 0xd0]
      regAluForm rules.alu (arithmetic (.cmp_r64_r64 0x48 0xd0 (by decide) (by decide))))
    (SiteRange.join (row p 0x4c5d 0x4c5f [0x7f, 0x09]
      jumpForm rules.jump (branch8 15 0x9))
    (row p 0x4c5f 0x4c62 [0x41, 0x01, 0xc0]
      regAluForm rules.alu (arithmetic (.add_r32_r32_rex 0x41 0xc0 (by decide) (by decide)))))))
    (SiteRange.join (SiteRange.join (row p 0x4c62 0x4c66 [0x41, 0x83, 0xf8, 0x05]
      regAluForm rules.alu (arithmetic (.cmp_r32_imm8_rex 0x41 0xf8 0x5 (by decide) (by decide) (by decide))))
    (row p 0x4c66 0x4c68 [0x72, 0xd3]
      jumpForm rules.jump (branch8 2 0xd3)))
    (SiteRange.join (row p 0x4c68 0x4c6c [0x48, 0x83, 0xc4, 0x10]
      regAluForm rules.alu (arithmetic (.add_r64_imm8 0x48 0xc4 0x10 (by decide) (by decide) (by decide))))
    (SiteRange.join (row p 0x4c6c 0x4c6d [0x5d]
      stackForm rules.stack (stackPop (fun _ h => .pop 0x5d (by decide) h)))
    (row p 0x4c6d 0x4c6e [0xc3]
      retForm rules.ret (returnNear (i := 0x4c6d)))))))

theorem ofRules (rules : Rules) : Sites := by
  intro r k t p _
  exact (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (span4991 p rules)
    (span49e9 p rules))
    (SiteRange.join (span4a05 p rules)
    (span4a4f p rules)))
    (SiteRange.join (SiteRange.join (span4a68 p rules)
    (span4a95 p rules))
    (SiteRange.join (span4ad1 p rules)
    (span4b0d p rules))))
    (SiteRange.join (SiteRange.join (SiteRange.join (span4b34 p rules)
    (span4b56 p rules))
    (SiteRange.join (span4b8b p rules)
    (span4bc1 p rules)))
    (SiteRange.join (SiteRange.join (span4bdf p rules)
    (span4c0f p rules))
    (SiteRange.join (span4c33 p rules)
    (span4c55 p rules)))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4991
