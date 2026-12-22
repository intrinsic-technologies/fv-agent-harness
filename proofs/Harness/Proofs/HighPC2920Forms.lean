import Harness.Proofs.HighPC2920Spec
import Harness.Proofs.ProcessTransportHighStep
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ServiceElfOpsHistory
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotCondSpec
import Harness.Proofs.ProcessSlotExtendForms
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotReadAluSpec
import Harness.Proofs.ProcessSlotRegAluSbb
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotRetSpec
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotWordSpec
import Harness.Proofs.ProcessSlotWriteAlu32Spec

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2920
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Families : Prop where
  move : RegMove.Replay
  alu : RegAluTransport
  sbb : RegSbbTransport
  logic : RegLogicTransport
  cond : CondTransport
  jump : JumpTransport
  stack : StackTransport
  call : SlotTransportFor callForm
  ret : RetTransport
  load : LoadTransport
  store : StoreTransport
  load64 : MovLoadTransport
  store64 : MovStoreTransport
  extend : ExtendTransport
  readAlu : ReadAlu.Transport
  write32 : WriteAlu32Transport
  write64 : WriteAluTransport

variable {r : KernelRun} {k t i : Nat} {bs : List UInt8}

private theorem row (p : Horizon r k t) {f : FormFamily} (rule : SlotTransportFor f)
    (lo hi : Nat) (raw : List UInt8) (pin : Slice image lo raw) (cert : High.Supports f lo raw)
    (size : siteLength lo = raw.length := by rfl)
    (gap : ∀ d : Fin (hi - (lo+1)), siteLength (lo+1+d.val) = 0 := by decide +kernel) :
    SiteRange r t lo hi :=
  High.covered p rule cert pin size gap

private theorem preserved (pc : Nat)
    (ok : Enough (needed (pcAt pc)) (liveOut pc) := by decide) :
    ∀ bit, (liveOut pc).getLsbD bit = true → knownAt (pcAt pc) bit = true :=
  fun _ h => ok.bit h

private theorem moveAt (enc : RegMove.Bytes bs)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) : High.Supports RegMove.form i bs :=
  fun _ _ _ _ => ⟨knownAt (pcAt i), ⟨enc, rfl⟩, preserved i ok⟩

private theorem aluAt (enc : RegAlu bs false)
    (ok : Enough 2241 (liveOut i) := by decide) : High.Supports regAluForm i bs := by
  intro s _ _ _
  have flags : FlagSet 2241 (regAluFlags false (knownAt (pcAt i))) :=
    FlagSet.union (FlagSet.union (FlagSet.cfZf rfl rfl) (FlagSet.sf rfl))
      (FlagSet.single (i := 11) rfl)
  exact ⟨regAluFlags false (knownAt (pcAt i)), ⟨false, enc, fun _ h => h.2⟩, flags.project ok⟩

private theorem incDecAt (enc : RegAlu bs true)
    (ok : Enough 64 (liveOut i) := by decide) : High.Supports regAluForm i bs := by
  intro s _ _ _
  have flags : FlagSet 64 (regAluFlags true (knownAt (pcAt i))) := FlagSet.zf rfl
  exact ⟨regAluFlags true (knownAt (pcAt i)), ⟨true, enc, fun _ h => h.2⟩, flags.project ok⟩

private theorem logicAt
    (enc : ∀ s : Slot.CPU, RegLogicEncoding (knownAt (pcAt i)) s bs (logicKnown (knownAt (pcAt i))))
    (ok : Enough 192 (liveOut i) := by decide) : High.Supports regLogicForm i bs := by
  intro s _ _ _
  have flags : FlagSet 192 (logicKnown (knownAt (pcAt i))) :=
    FlagSet.union (FlagSet.zf rfl) (FlagSet.sf rfl)
  exact ⟨logicKnown (knownAt (pcAt i)), ⟨_, enc s, fun _ h => h⟩, flags.project ok⟩

private theorem condAt (cc : BitVec 4) (enc : CondCode cc bs)
    (reads : KnownCondition (knownAt (pcAt i)) cc := by intro f h; cases f <;> revert h <;> decide)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) : High.Supports condForm i bs :=
  fun _ _ _ _ => ⟨knownAt (pcAt i), ⟨cc, enc, reads, rfl⟩, preserved i ok⟩

private theorem jumpAt (enc : ∀ s : Slot.CPU, s.RIP = pcAt i → JumpEncoding (knownAt (pcAt i)) s bs)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) : High.Supports jumpForm i bs :=
  fun s _ ip _ => ⟨knownAt (pcAt i), ⟨enc s ip, fun _ h => h⟩, preserved i ok⟩

private theorem branch8 (cc : BitVec 4) (disp : BitVec 8)
    (reads : KnownCondition (knownAt (pcAt i)) cc := by intro f h; cases f <;> revert h <;> decide)
    (bound : (branchTarget (pcAt i) 2 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) :
    High.Supports jumpForm i (jccOpcode8 cc :: immBytes 8 disp) :=
  jumpAt (fun _ ip => .jcc8 cc disp reads (fun _ => by rw [ip]; exact bound)) ok

private theorem branch32 (cc : BitVec 4) (disp : BitVec 32)
    (reads : KnownCondition (knownAt (pcAt i)) cc := by intro f h; cases f <;> revert h <;> decide)
    (bound : (branchTarget (pcAt i) 6 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) :
    High.Supports jumpForm i (0x0f :: jccOpcode32 cc :: immBytes 32 disp) :=
  jumpAt (fun _ ip => .jcc32 cc disp reads (fun _ => by rw [ip]; exact bound)) ok

private theorem pushAt
    (enc : ∀ s : Slot.CPU, DataWritable s (pushAddr s) 8 → StackForm s bs)
    (kind : siteAccess i = .push := by rfl)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) : High.Supports stackForm i bs := by
  intro s _ _ op
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [kind] at op
  have mem : OperandBytes s (pushAddr s) 8 := op
  exact ⟨knownAt (pcAt i), ⟨enc s mem.perms.2, rfl⟩, preserved i ok⟩

private theorem popAt
    (enc : ∀ s : Slot.CPU, DataReadable s (stackPtr s) 8 → StackForm s bs)
    (kind : siteAccess i = .pop := by rfl)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) : High.Supports stackForm i bs := by
  intro s _ _ op
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [kind] at op
  have mem : OperandBytes s (stackPtr s) 8 := op
  exact ⟨knownAt (pcAt i), ⟨enc s mem.perms.1, rfl⟩, preserved i ok⟩

private theorem callAt (disp : BitVec 32)
    (kind : siteAccess i = .push := by rfl)
    (bound : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) :
    High.Supports callForm i (encodeCallRel32 disp) := by
  intro s _ ip op
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [kind] at op
  exact ⟨knownAt (pcAt i), ⟨rfl, .inl ⟨disp, rfl, by rw [ip]; exact bound,
    ⟨rfl, (OperandBytes.perms op).2⟩⟩⟩,
    preserved i ok⟩

private theorem retAt (pc : Nat) (kind : siteAccess pc = .ret := by rfl)
    (ok : Enough (needed (pcAt pc)) (liveOut pc) := by decide) :
    High.Supports retForm pc [0xc3] := by
  intro s _ _ op
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [kind] at op
  have stack : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem := op
  exact ⟨knownAt (pcAt pc), ⟨rfl, ⟨⟨rfl, stack.1.perms.1⟩, stack.2⟩, rfl⟩, preserved pc ok⟩

private theorem block2922 (f : Families) (p : Horizon r k t) :
    SiteRange r t 0x2922 0x2960 := by
  have h2922 := row p (f := loadForm) f.load 0x2922 0x2928 [0x8B, 0x3D, 0x08, 0x3E, 0x46, 0x00]
    (Ops.pinned2922 (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.rip 0x463e08).addr s (offsetBy s.RIP 6)) 4 := by
        rw [ip]
        exact operand
      exact ⟨knownAt (pcAt 0x2922), ⟨_, _, _, _, _,
        .r32Low 7 (.rip 0x463e08) (by decide) (by decide) (by decide),
        ⟨rfl, mem.perms.1⟩, rfl⟩, preserved 0x2922⟩)
  have h2928 := row p (f := RegMove.form) f.move 0x2928 0x292f [0x4C, 0x8D, 0x2D, 0x11, 0x3E, 0x46, 0x00]
    (Ops.pinned2928 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2928) (.lea_r64 0x4c (by decide) 5 (.rip 0x463e11) (by decide) (by decide) (by decide)))
  have h292f := row p (f := regAluForm) f.alu 0x292f 0x2932 [0x4C, 0x01, 0xEF]
    (Ops.pinned292f (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x292f) (.add_r64_r64 0x4c 0xef (by decide) (by decide)))
  have h2932 := row p (f := RegMove.form) f.move 0x2932 0x2939 [0x48, 0x8D, 0x35, 0xE7, 0x60, 0x02, 0x00]
    (Ops.pinned2932 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2932) (.lea_r64 0x48 (by decide) 6 (.rip 0x260e7) (by decide) (by decide) (by decide)))
  have h2939 := row p (f := RegMove.form) f.move 0x2939 0x293e [0xBA, 0xA8, 0x07, 0x00, 0x00]
    (Ops.pinned2939 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2939) (.mov_r32_imm32 0xba (by decide) 0x7a8))
  have h293e := row p (f := callForm) f.call 0x293e 0x2943 [0xE8, 0xDC, 0xD6, 0xFF, 0xFF]
    (Ops.pinned293e (σ := Slot.Mem) (by decide))
    (callAt (i := 0x293e) 0xffffd6dc)
  have h2943 := row p (f := storeForm) f.store 0x2943 0x294d [0xC7, 0x05, 0x47, 0x3D, 0x16, 0x00, 0x01, 0x00, 0x00, 0x00]
    (Ops.pinned2943 (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.rip 0x163d47).addr s (offsetBy s.RIP 10)) 4 := by
        rw [ip]
        exact operand
      exact ⟨knownAt (pcAt 0x2943), ⟨_, _, _, _,
        .mov_m32_imm32 (.rip 0x163d47) (by decide) (by decide) (by decide) 0x1,
        ⟨rfl, mem.perms.2⟩, rfl⟩, preserved 0x2943⟩)
  have h294d := row p (f := RegMove.form) f.move 0x294d 0x2952 [0xBA, 0xA8, 0x07, 0x00, 0x00]
    (Ops.pinned294d (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x294d) (.mov_r32_imm32 0xba (by decide) 0x7a8))
  have h2952 := row p (f := ReadAlu.Form) f.readAlu 0x2952 0x2958 [0x03, 0x15, 0xD8, 0x3D, 0x46, 0x00]
    (Ops.pinned2952 (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.rip 0x463dd8).addr s (offsetBy s.RIP 6)) 4 := by
        rw [ip]
        exact operand
      let eff := addR32M32Effect s.RIP 6 (gprNumber 0 0 2) (.rip 0x463dd8) s
      let flags := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0x2952)) eff
      exact ⟨flags, ⟨_, _, _, eff,
        .add_r32_m32 2 (.rip 0x463dd8) (by decide) (by decide) (by decide),
        ⟨rfl, mem.perms.1⟩, fun _ h => h⟩,
        (FlagSet.cfZf (known := flags) rfl rfl).project (by decide)⟩)
  have h2958 := row p (f := jumpForm) f.jump 0x2958 0x2960 [0xE9, 0x1F, 0xFF, 0xFF, 0xFF]
    (Ops.pinned2958 (σ := Slot.Mem) (by decide))
    (jumpAt (i := 0x2958) (fun _ ip => .jmp32 0xffffff1f (by rw [ip]; decide)))
  exact ((h2922.join h2928).join (h292f.join (h2932.join h2939))).join ((h293e.join h2943).join (h294d.join (h2952.join h2958)))

private theorem block2960 (f : Families) (p : Horizon r k t) :
    SiteRange r t 0x2960 0x298a := by
  have h2960 := row p (f := regLogicForm) f.logic 0x2960 0x2962 [0x85, 0xF6]
    (Ops.pinned2960 (σ := Slot.Mem) (by decide))
    (logicAt (i := 0x2960) (fun _ => .test_r32_r32 0xf6 (by decide)))
  have h2962 := row p (f := jumpForm) f.jump 0x2962 0x2968 [0x0F, 0x84, 0xAC, 0x00, 0x00, 0x00]
    (Ops.pinned2962 (σ := Slot.Mem) (by decide))
    (branch32 (i := 0x2962) 4 0xac)
  have h2968 := row p (f := stackForm) f.stack 0x2968 0x2969 [0x55]
    (Ops.pinned2968 (σ := Slot.Mem) (by decide))
    (pushAt (i := 0x2968) (fun _ mem => .push 0x55 (by decide) mem))
  have h2969 := row p (f := RegMove.form) f.move 0x2969 0x296c [0x48, 0x89, 0xE5]
    (Ops.pinned2969 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2969) (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)))
  have h296c := row p (f := RegMove.form) f.move 0x296c 0x2971 [0xB9, 0x01, 0x00, 0x00, 0x00]
    (Ops.pinned296c (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x296c) (.mov_r32_imm32 0xb9 (by decide) 0x1))
  have h2971 := row p (f := regLogicForm) f.logic 0x2971 0x2973 [0x31, 0xC0]
    (Ops.pinned2971 (σ := Slot.Mem) (by decide))
    (logicAt (i := 0x2971) (fun _ => .xor_r32_r32 0xc0 (by decide)))
  have h2973 := row p (f := extendForm) f.extend 0x2973 0x2977 [0x44, 0x0F, 0xB6, 0x07]
    (Ops.pinned2973 (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.base 7 .none).addr s (offsetBy s.RIP 4)) 1 := by
        rw [ip]
        exact operand
      exact ⟨knownAt (pcAt 0x2973), ⟨fun _ h => h, 0, (.base 7 .none), 1, (by decide),
        .rex 0xb6 1 (by decide) 0x44 (by decide) (by decide) (by decide),
        mem.span⟩, preserved 0x2973⟩)
  have h2977 := row p (f := regLogicForm) f.logic 0x2977 0x297a [0x45, 0x85, 0xC0]
    (Ops.pinned2977 (σ := Slot.Mem) (by decide))
    (logicAt (i := 0x2977) (fun _ => .test_r32_r32_rex 0x45 0xc0 (by decide) (by decide)))
  have h297a := row p (f := jumpForm) f.jump 0x297a 0x2980 [0x0F, 0x84, 0x92, 0x00, 0x00, 0x00]
    (Ops.pinned297a (σ := Slot.Mem) (by decide))
    (branch32 (i := 0x297a) 4 0x92)
  have h2980 := row p (f := regAluForm) f.alu 0x2980 0x2983 [0x48, 0xFF, 0xC7]
    (Ops.pinned2980 (σ := Slot.Mem) (by decide))
    (incDecAt (i := 0x2980) (.inc_r64 0x48 0xc7 (by decide) (by decide) (by decide)))
  have h2983 := row p (f := regAluForm) f.alu 0x2983 0x2985 [0xFF, 0xCE]
    (Ops.pinned2983 (σ := Slot.Mem) (by decide))
    (incDecAt (i := 0x2983) (.dec_r32 0xce (by decide) (by decide)))
  have h2985 := row p (f := regLogicForm) f.logic 0x2985 0x2988 [0x45, 0x84, 0xC0]
    (Ops.pinned2985 (σ := Slot.Mem) (by decide))
    (logicAt (i := 0x2985) (fun _ => .test_r8_r8_rex 0x45 0xc0 (by decide) (by decide)))
  have h2988 := row p (f := jumpForm) f.jump 0x2988 0x298a [0x79, 0x7B]
    (Ops.pinned2988 (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x2988) 9 0x7b)
  exact ((h2960.join (h2962.join h2968)).join (h2969.join (h296c.join h2971))).join ((h2973.join (h2977.join h297a)).join ((h2980.join h2983).join (h2985.join h2988)))

private theorem block298a (f : Families) (p : Horizon r k t) :
    SiteRange r t 0x298a 0x29aa := by
  have h298a := row p (f := RegMove.form) f.move 0x298a 0x298e [0x41, 0x8D, 0x50, 0x0B]
    (Ops.pinned298a (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x298a) (.lea_r32_rex 0x41 (by decide) 2 (.base 8 (.d8 0xb)) (by decide) (by decide) (by decide)))
  have h298e := row p (f := regAluForm) f.alu 0x298e 0x2991 [0x80, 0xFA, 0xCD]
    (Ops.pinned298e (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x298e) (.cmp_r8_imm8 0xfa 0xcd (by decide) (by decide) (by decide)))
  have h2991 := row p (f := jumpForm) f.jump 0x2991 0x2993 [0x72, 0x7F]
    (Ops.pinned2991 (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x2991) 2 0x7f)
  have h2993 := row p (f := regAluForm) f.alu 0x2993 0x2997 [0x41, 0x80, 0xF8, 0xF0]
    (Ops.pinned2993 (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x2993) (.cmp_r8_imm8_rex 0x41 0xf8 0xf0 (by decide) (by decide) (by decide)))
  have h2997 := row p (f := RegMove.form) f.move 0x2997 0x299c [0xBA, 0x03, 0x00, 0x00, 0x00]
    (Ops.pinned2997 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2997) (.mov_r32_imm32 0xba (by decide) 0x3))
  have h299c := row p (f := regSbbForm) f.sbb 0x299c 0x299f [0x83, 0xDA, 0x00]
    (Ops.pinned299c (σ := Slot.Mem) (by decide))
    (by
      intro s _ _ _
      exact ⟨regAluFlags false (knownAt (pcAt 0x299c)),
        ⟨by decide, .sbb_r32_imm8 0xda 0 (by decide) (by decide), fun _ h => h.2⟩,
        (FlagSet.empty _).project (by decide)⟩)
  have h299f := row p (f := regAluForm) f.alu 0x299f 0x29a3 [0x41, 0x80, 0xF8, 0xE0]
    (Ops.pinned299f (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x299f) (.cmp_r8_imm8_rex 0x41 0xf8 0xe0 (by decide) (by decide) (by decide)))
  have h29a3 := row p (f := condForm) f.cond 0x29a3 0x29a6 [0x0F, 0x42, 0xD1]
    (Ops.pinned29a3 (σ := Slot.Mem) (by decide))
    (condAt (i := 0x29a3) 2 (.cmov32 0xd1 (by decide)))
  have h29a6 := row p (f := regAluForm) f.alu 0x29a6 0x29a8 [0x29, 0xD6]
    (Ops.pinned29a6 (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x29a6) (.sub_r32_r32 0xd6 (by decide)))
  have h29a8 := row p (f := jumpForm) f.jump 0x29a8 0x29aa [0x72, 0x68]
    (Ops.pinned29a8 (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x29a8) 2 0x68)
  exact ((h298a.join h298e).join (h2991.join (h2993.join h2997))).join ((h299c.join h299f).join (h29a3.join (h29a6.join h29a8)))

private theorem block29aa (f : Families) (p : Horizon r k t) :
    SiteRange r t 0x29aa 0x29de := by
  have h29aa := row p (f := regAluForm) f.alu 0x29aa 0x29b1 [0x41, 0x81, 0xF8, 0xEF, 0x00, 0x00, 0x00]
    (Ops.pinned29aa (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x29aa) (.cmp_r32_imm32_rex 0x41 0xf8 0xef (by decide) (by decide) (by decide)))
  have h29b1 := row p (f := jumpForm) f.jump 0x29b1 0x29b3 [0x7F, 0x19]
    (Ops.pinned29b1 (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x29b1) 15 0x19)
  have h29b3 := row p (f := regAluForm) f.alu 0x29b3 0x29ba [0x41, 0x81, 0xF8, 0xE0, 0x00, 0x00, 0x00]
    (Ops.pinned29b3 (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x29b3) (.cmp_r32_imm32_rex 0x41 0xf8 0xe0 (by decide) (by decide) (by decide)))
  have h29ba := row p (f := jumpForm) f.jump 0x29ba 0x29bc [0x74, 0x29]
    (Ops.pinned29ba (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x29ba) 4 0x29)
  have h29bc := row p (f := regAluForm) f.alu 0x29bc 0x29c3 [0x41, 0x81, 0xF8, 0xED, 0x00, 0x00, 0x00]
    (Ops.pinned29bc (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x29bc) (.cmp_r32_imm32_rex 0x41 0xf8 0xed (by decide) (by decide) (by decide)))
  have h29c3 := row p (f := jumpForm) f.jump 0x29c3 0x29c5 [0x75, 0x2C]
    (Ops.pinned29c3 (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x29c3) 5 0x2c)
  have h29c5 := row p (f := ReadAlu.Form) f.readAlu 0x29c5 0x29c8 [0x80, 0x3F, 0x9F]
    (Ops.pinned29c5 (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.base 7 .none).addr s (offsetBy s.RIP 3)) 1 := by
        rw [ip]
        exact operand
      let eff := cmpM8Imm8Effect s.RIP 3 (.base 7 .none) 0x9f s
      let flags := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0x29c5)) eff
      exact ⟨flags, ⟨_, _, _, eff,
        .cmp_m8_imm8 (.base 7 .none) (by decide) (by decide) (by decide) 0x9f,
        ⟨rfl, mem.perms.1⟩, fun _ h => h⟩,
        (FlagSet.cfZf (known := flags) rfl rfl).project (by decide)⟩)
  have h29c8 := row p (f := jumpForm) f.jump 0x29c8 0x29ca [0x76, 0x27]
    (Ops.pinned29c8 (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x29c8) 6 0x27)
  have h29ca := row p (f := jumpForm) f.jump 0x29ca 0x29cc [0xEB, 0x46]
    (Ops.pinned29ca (σ := Slot.Mem) (by decide))
    (jumpAt (i := 0x29ca) (fun _ ip => .jmp8 0x46 (by rw [ip]; decide)))
  have h29cc := row p (f := regAluForm) f.alu 0x29cc 0x29d3 [0x41, 0x81, 0xF8, 0xF0, 0x00, 0x00, 0x00]
    (Ops.pinned29cc (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x29cc) (.cmp_r32_imm32_rex 0x41 0xf8 0xf0 (by decide) (by decide) (by decide)))
  have h29d3 := row p (f := jumpForm) f.jump 0x29d3 0x29d5 [0x74, 0x17]
    (Ops.pinned29d3 (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x29d3) 4 0x17)
  have h29d5 := row p (f := regAluForm) f.alu 0x29d5 0x29dc [0x41, 0x81, 0xF8, 0xF4, 0x00, 0x00, 0x00]
    (Ops.pinned29d5 (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x29d5) (.cmp_r32_imm32_rex 0x41 0xf8 0xf4 (by decide) (by decide) (by decide)))
  have h29dc := row p (f := jumpForm) f.jump 0x29dc 0x29de [0x75, 0x13]
    (Ops.pinned29dc (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x29dc) 5 0x13)
  exact ((h29aa.join (h29b1.join h29b3)).join (h29ba.join (h29bc.join h29c3))).join ((h29c5.join (h29c8.join h29ca)).join ((h29cc.join h29d3).join (h29d5.join h29dc)))

private theorem block29de (f : Families) (p : Horizon r k t) :
    SiteRange r t 0x29de 0x2a05 := by
  have h29de := row p (f := ReadAlu.Form) f.readAlu 0x29de 0x29e1 [0x80, 0x3F, 0x8F]
    (Ops.pinned29de (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.base 7 .none).addr s (offsetBy s.RIP 3)) 1 := by
        rw [ip]
        exact operand
      let eff := cmpM8Imm8Effect s.RIP 3 (.base 7 .none) 0x8f s
      let flags := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0x29de)) eff
      exact ⟨flags, ⟨_, _, _, eff,
        .cmp_m8_imm8 (.base 7 .none) (by decide) (by decide) (by decide) 0x8f,
        ⟨rfl, mem.perms.1⟩, fun _ h => h⟩,
        (FlagSet.cfZf (known := flags) rfl rfl).project (by decide)⟩)
  have h29e1 := row p (f := jumpForm) f.jump 0x29e1 0x29e3 [0x76, 0x0E]
    (Ops.pinned29e1 (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x29e1) 6 0xe)
  have h29e3 := row p (f := jumpForm) f.jump 0x29e3 0x29e5 [0xEB, 0x2D]
    (Ops.pinned29e3 (σ := Slot.Mem) (by decide))
    (jumpAt (i := 0x29e3) (fun _ ip => .jmp8 0x2d (by rw [ip]; decide)))
  have h29e5 := row p (f := ReadAlu.Form) f.readAlu 0x29e5 0x29e8 [0x80, 0x3F, 0xA0]
    (Ops.pinned29e5 (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.base 7 .none).addr s (offsetBy s.RIP 3)) 1 := by
        rw [ip]
        exact operand
      let eff := cmpM8Imm8Effect s.RIP 3 (.base 7 .none) 0xa0 s
      let flags := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0x29e5)) eff
      exact ⟨flags, ⟨_, _, _, eff,
        .cmp_m8_imm8 (.base 7 .none) (by decide) (by decide) (by decide) 0xa0,
        ⟨rfl, mem.perms.1⟩, fun _ h => h⟩,
        (FlagSet.cfZf (known := flags) rfl rfl).project (by decide)⟩)
  have h29e8 := row p (f := jumpForm) f.jump 0x29e8 0x29ea [0x73, 0x07]
    (Ops.pinned29e8 (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x29e8) 3 0x7)
  have h29ea := row p (f := jumpForm) f.jump 0x29ea 0x29ec [0xEB, 0x26]
    (Ops.pinned29ea (σ := Slot.Mem) (by decide))
    (jumpAt (i := 0x29ea) (fun _ ip => .jmp8 0x26 (by rw [ip]; decide)))
  have h29ec := row p (f := ReadAlu.Form) f.readAlu 0x29ec 0x29ef [0x80, 0x3F, 0x90]
    (Ops.pinned29ec (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.base 7 .none).addr s (offsetBy s.RIP 3)) 1 := by
        rw [ip]
        exact operand
      let eff := cmpM8Imm8Effect s.RIP 3 (.base 7 .none) 0x90 s
      let flags := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0x29ec)) eff
      exact ⟨flags, ⟨_, _, _, eff,
        .cmp_m8_imm8 (.base 7 .none) (by decide) (by decide) (by decide) 0x90,
        ⟨rfl, mem.perms.1⟩, fun _ h => h⟩,
        (FlagSet.cfZf (known := flags) rfl rfl).project (by decide)⟩)
  have h29ef := row p (f := jumpForm) f.jump 0x29ef 0x29f1 [0x72, 0x21]
    (Ops.pinned29ef (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x29ef) 2 0x21)
  have h29f1 := row p (f := loadForm) f.load 0x29f1 0x29f4 [0x44, 0x8A, 0x07]
    (Ops.pinned29f1 (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.base 7 .none).addr s (offsetBy s.RIP 3)) 1 := by
        rw [ip]
        exact operand
      exact ⟨knownAt (pcAt 0x29f1), ⟨_, _, _, _, _,
        .r8Rex 0x44 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide),
        ⟨rfl, mem.perms.1⟩, rfl⟩, preserved 0x29f1⟩)
  have h29f4 := row p (f := regLogicForm) f.logic 0x29f4 0x29f8 [0x41, 0x80, 0xE0, 0xC0]
    (Ops.pinned29f4 (σ := Slot.Mem) (by decide))
    (logicAt (i := 0x29f4) (fun _ => .and_r8_imm8_rex 0x41 0xe0 0xc0 (by decide) (by decide) (by decide)))
  have h29f8 := row p (f := regAluForm) f.alu 0x29f8 0x29fc [0x41, 0x80, 0xF8, 0x80]
    (Ops.pinned29f8 (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x29f8) (.cmp_r8_imm8_rex 0x41 0xf8 0x80 (by decide) (by decide) (by decide)))
  have h29fc := row p (f := jumpForm) f.jump 0x29fc 0x29fe [0x75, 0x14]
    (Ops.pinned29fc (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x29fc) 5 0x14)
  have h29fe := row p (f := regAluForm) f.alu 0x29fe 0x2a01 [0x48, 0xFF, 0xC7]
    (Ops.pinned29fe (σ := Slot.Mem) (by decide))
    (incDecAt (i := 0x29fe) (.inc_r64 0x48 0xc7 (by decide) (by decide) (by decide)))
  have h2a01 := row p (f := regAluForm) f.alu 0x2a01 0x2a03 [0xFF, 0xCA]
    (Ops.pinned2a01 (σ := Slot.Mem) (by decide))
    (incDecAt (i := 0x2a01) (.dec_r32 0xca (by decide) (by decide)))
  have h2a03 := row p (f := jumpForm) f.jump 0x2a03 0x2a05 [0x75, 0xEC]
    (Ops.pinned2a03 (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x2a03) 5 0xec)
  exact ((h29de.join (h29e1.join h29e3)).join ((h29e5.join h29e8).join (h29ea.join h29ec))).join (((h29ef.join h29f1).join (h29f4.join h29f8)).join ((h29fc.join h29fe).join (h2a01.join h2a03)))

private theorem block2a05 (f : Families) (p : Horizon r k t) :
    SiteRange r t 0x2a05 0x2a1a := by
  have h2a05 := row p (f := regLogicForm) f.logic 0x2a05 0x2a07 [0x85, 0xF6]
    (Ops.pinned2a05 (σ := Slot.Mem) (by decide))
    (logicAt (i := 0x2a05) (fun _ => .test_r32_r32 0xf6 (by decide)))
  have h2a07 := row p (f := jumpForm) f.jump 0x2a07 0x2a0d [0x0F, 0x85, 0x66, 0xFF, 0xFF, 0xFF]
    (Ops.pinned2a07 (σ := Slot.Mem) (by decide))
    (branch32 (i := 0x2a07) 5 0xffffff66)
  have h2a0d := row p (f := RegMove.form) f.move 0x2a0d 0x2a12 [0xB8, 0x01, 0x00, 0x00, 0x00]
    (Ops.pinned2a0d (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2a0d) (.mov_r32_imm32 0xb8 (by decide) 0x1))
  have h2a12 := row p (f := stackForm) f.stack 0x2a12 0x2a13 [0x5D]
    (Ops.pinned2a12 (σ := Slot.Mem) (by decide))
    (popAt (i := 0x2a12) (fun _ mem => .pop 0x5d (by decide) mem))
  have h2a13 := row p (f := retForm) f.ret 0x2a13 0x2a14 [0xC3]
    (Ops.pinned2a13 (σ := Slot.Mem) (by decide))
    (retAt 0x2a13)
  have h2a14 := row p (f := RegMove.form) f.move 0x2a14 0x2a19 [0xB8, 0x01, 0x00, 0x00, 0x00]
    (Ops.pinned2a14 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2a14) (.mov_r32_imm32 0xb8 (by decide) 0x1))
  have h2a19 := row p (f := retForm) f.ret 0x2a19 0x2a1a [0xC3]
    (Ops.pinned2a19 (σ := Slot.Mem) (by decide))
    (retAt 0x2a19)
  exact (h2a05.join (h2a07.join h2a0d)).join ((h2a12.join h2a13).join (h2a14.join h2a19))

private theorem block2a1a (f : Families) (p : Horizon r k t) :
    SiteRange r t 0x2a1a 0x2a40 := by
  have h2a1a := row p (f := stackForm) f.stack 0x2a1a 0x2a1b [0x55]
    (Ops.pinned2a1a (σ := Slot.Mem) (by decide))
    (pushAt (i := 0x2a1a) (fun _ mem => .push 0x55 (by decide) mem))
  have h2a1b := row p (f := RegMove.form) f.move 0x2a1b 0x2a1e [0x48, 0x89, 0xE5]
    (Ops.pinned2a1b (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2a1b) (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)))
  have h2a1e := row p (f := stackForm) f.stack 0x2a1e 0x2a20 [0x41, 0x57]
    (Ops.pinned2a1e (σ := Slot.Mem) (by decide))
    (pushAt (i := 0x2a1e) (fun _ mem => .pushRex 0x41 0x57 (by decide) (by decide) mem))
  have h2a20 := row p (f := stackForm) f.stack 0x2a20 0x2a22 [0x41, 0x56]
    (Ops.pinned2a20 (σ := Slot.Mem) (by decide))
    (pushAt (i := 0x2a20) (fun _ mem => .pushRex 0x41 0x56 (by decide) (by decide) mem))
  have h2a22 := row p (f := stackForm) f.stack 0x2a22 0x2a24 [0x41, 0x54]
    (Ops.pinned2a22 (σ := Slot.Mem) (by decide))
    (pushAt (i := 0x2a22) (fun _ mem => .pushRex 0x41 0x54 (by decide) (by decide) mem))
  have h2a24 := row p (f := stackForm) f.stack 0x2a24 0x2a25 [0x53]
    (Ops.pinned2a24 (σ := Slot.Mem) (by decide))
    (pushAt (i := 0x2a24) (fun _ mem => .push 0x53 (by decide) mem))
  have h2a25 := row p (f := regLogicForm) f.logic 0x2a25 0x2a27 [0x31, 0xDB]
    (Ops.pinned2a25 (σ := Slot.Mem) (by decide))
    (logicAt (i := 0x2a25) (fun _ => .xor_r32_r32 0xdb (by decide)))
  have h2a27 := row p (f := ReadAlu.Form) f.readAlu 0x2a27 0x2a2a [0x39, 0x57, 0x08]
    (Ops.pinned2a27 (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.base 7 (.d8 0x8)).addr s (offsetBy s.RIP 3)) 4 := by
        rw [ip]
        exact operand
      let eff := cmpMREffect s.RIP 3 32 (gprNumber 0 0 2) (.base 7 (.d8 0x8)) s
      let flags := _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0x2a27)) eff
      exact ⟨flags, ⟨_, _, _, eff,
        .cmp_m32_r32 2 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide),
        ⟨rfl, mem.perms.1⟩, fun _ h => h⟩,
        (FlagSet.cfZf (known := flags) rfl rfl).project (by decide)⟩)
  have h2a2a := row p (f := jumpForm) f.jump 0x2a2a 0x2a2c [0x72, 0x24]
    (Ops.pinned2a2a (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x2a2a) 2 0x24)
  have h2a2c := row p (f := RegMove.form) f.move 0x2a2c 0x2a2f [0x41, 0x89, 0xD6]
    (Ops.pinned2a2c (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2a2c) (.mov_r32_r32_rex 0x41 0xd6 (by decide) (by decide)))
  have h2a2f := row p (f := RegMove.form) f.move 0x2a2f 0x2a32 [0x49, 0x89, 0xFF]
    (Ops.pinned2a2f (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2a2f) (.mov_r64_r64 0x49 0xff (by decide) (by decide)))
  have h2a32 := row p (f := movLoadForm) f.load64 0x2a32 0x2a35 [0x48, 0x8B, 0x3F]
    (Ops.pinned2a32 (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.base 7 .none).addr s (offsetBy s.RIP 3)) 8 := by
        rw [ip]
        exact operand
      exact ⟨knownAt (pcAt 0x2a32), ⟨0x48, 7, (.base 7 .none),
        (by decide), (by decide), (by decide), (by decide), rfl,
        ⟨rfl, mem.perms.1⟩, fun _ h => h⟩, preserved 0x2a32⟩)
  have h2a35 := row p (f := RegMove.form) f.move 0x2a35 0x2a38 [0x41, 0x89, 0xD4]
    (Ops.pinned2a35 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2a35) (.mov_r32_r32_rex 0x41 0xd4 (by decide) (by decide)))
  have h2a38 := row p (f := RegMove.form) f.move 0x2a38 0x2a3b [0x4C, 0x89, 0xE2]
    (Ops.pinned2a38 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2a38) (.mov_r64_r64 0x4c 0xe2 (by decide) (by decide)))
  have h2a3b := row p (f := callForm) f.call 0x2a3b 0x2a40 [0xE8, 0x5E, 0xD6, 0xFF, 0xFF]
    (Ops.pinned2a3b (σ := Slot.Mem) (by decide))
    (callAt (i := 0x2a3b) 0xffffd65e)
  exact ((h2a1a.join (h2a1b.join h2a1e)).join ((h2a20.join h2a22).join (h2a24.join h2a25))).join (((h2a27.join h2a2a).join (h2a2c.join h2a2f)).join ((h2a32.join h2a35).join (h2a38.join h2a3b)))

private theorem block2a40 (f : Families) (p : Horizon r k t) :
    SiteRange r t 0x2a40 0x2a5b := by
  have h2a40 := row p (f := regLogicForm) f.logic 0x2a40 0x2a42 [0x85, 0xC0]
    (Ops.pinned2a40 (σ := Slot.Mem) (by decide))
    (logicAt (i := 0x2a40) (fun _ => .test_r32_r32 0xc0 (by decide)))
  have h2a42 := row p (f := jumpForm) f.jump 0x2a42 0x2a44 [0x75, 0x0C]
    (Ops.pinned2a42 (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x2a42) 5 0xc)
  have h2a44 := row p (f := writeAluForm) f.write64 0x2a44 0x2a47 [0x4D, 0x01, 0x27]
    (Ops.pinned2a44 (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.base 15 .none).addr s (offsetBy s.RIP 3)) 8 := by
        rw [ip]
        exact operand
      exact ⟨fun _ => false, ⟨.add 4, 0x4d, (.base 15 .none),
        (by decide), (by decide), (by decide), (by decide), rfl,
        ⟨rfl, mem.perms.2, mem.perms.2.mem⟩, fun _ h => False.elim (Bool.false_ne_true h)⟩,
        (FlagSet.empty _).project (by decide)⟩)
  have h2a47 := row p (f := writeAlu32Form) f.write32 0x2a47 0x2a4b [0x45, 0x29, 0x77, 0x08]
    (Ops.pinned2a47 (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.base 15 (.d8 0x8)).addr s (offsetBy s.RIP 4)) 4 := by
        rw [ip]
        exact operand
      exact ⟨fun _ => false, ⟨.sub 6, some 0x45, (.base 15 (.d8 0x8)),
        (by decide), (by decide), (by decide), (by decide), rfl,
        ⟨rfl, mem.perms.2, mem.perms.2.mem⟩, fun _ h => False.elim (Bool.false_ne_true h)⟩,
        (FlagSet.empty _).project (by decide)⟩)
  have h2a4b := row p (f := RegMove.form) f.move 0x2a4b 0x2a50 [0xBB, 0x01, 0x00, 0x00, 0x00]
    (Ops.pinned2a4b (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2a4b) (.mov_r32_imm32 0xbb (by decide) 0x1))
  have h2a50 := row p (f := RegMove.form) f.move 0x2a50 0x2a52 [0x89, 0xD8]
    (Ops.pinned2a50 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2a50) (.mov_r32_r32 0xd8 (by decide)))
  have h2a52 := row p (f := stackForm) f.stack 0x2a52 0x2a53 [0x5B]
    (Ops.pinned2a52 (σ := Slot.Mem) (by decide))
    (popAt (i := 0x2a52) (fun _ mem => .pop 0x5b (by decide) mem))
  have h2a53 := row p (f := stackForm) f.stack 0x2a53 0x2a55 [0x41, 0x5C]
    (Ops.pinned2a53 (σ := Slot.Mem) (by decide))
    (popAt (i := 0x2a53) (fun _ mem => .popRex 0x41 0x5c (by decide) (by decide) mem))
  have h2a55 := row p (f := stackForm) f.stack 0x2a55 0x2a57 [0x41, 0x5E]
    (Ops.pinned2a55 (σ := Slot.Mem) (by decide))
    (popAt (i := 0x2a55) (fun _ mem => .popRex 0x41 0x5e (by decide) (by decide) mem))
  have h2a57 := row p (f := stackForm) f.stack 0x2a57 0x2a59 [0x41, 0x5F]
    (Ops.pinned2a57 (σ := Slot.Mem) (by decide))
    (popAt (i := 0x2a57) (fun _ mem => .popRex 0x41 0x5f (by decide) (by decide) mem))
  have h2a59 := row p (f := stackForm) f.stack 0x2a59 0x2a5a [0x5D]
    (Ops.pinned2a59 (σ := Slot.Mem) (by decide))
    (popAt (i := 0x2a59) (fun _ mem => .pop 0x5d (by decide) mem))
  have h2a5a := row p (f := retForm) f.ret 0x2a5a 0x2a5b [0xC3]
    (Ops.pinned2a5a (σ := Slot.Mem) (by decide))
    (retAt 0x2a5a)
  exact ((h2a40.join (h2a42.join h2a44)).join (h2a47.join (h2a4b.join h2a50))).join ((h2a52.join (h2a53.join h2a55)).join (h2a57.join (h2a59.join h2a5a)))

private theorem block2a5b (f : Families) (p : Horizon r k t) :
    SiteRange r t 0x2a5b 0x2a82 := by
  have h2a5b := row p (f := stackForm) f.stack 0x2a5b 0x2a5c [0x55]
    (Ops.pinned2a5b (σ := Slot.Mem) (by decide))
    (pushAt (i := 0x2a5b) (fun _ mem => .push 0x55 (by decide) mem))
  have h2a5c := row p (f := RegMove.form) f.move 0x2a5c 0x2a5f [0x48, 0x89, 0xE5]
    (Ops.pinned2a5c (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2a5c) (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)))
  have h2a5f := row p (f := stackForm) f.stack 0x2a5f 0x2a61 [0x41, 0x57]
    (Ops.pinned2a5f (σ := Slot.Mem) (by decide))
    (pushAt (i := 0x2a5f) (fun _ mem => .pushRex 0x41 0x57 (by decide) (by decide) mem))
  have h2a61 := row p (f := stackForm) f.stack 0x2a61 0x2a63 [0x41, 0x56]
    (Ops.pinned2a61 (σ := Slot.Mem) (by decide))
    (pushAt (i := 0x2a61) (fun _ mem => .pushRex 0x41 0x56 (by decide) (by decide) mem))
  have h2a63 := row p (f := stackForm) f.stack 0x2a63 0x2a65 [0x41, 0x55]
    (Ops.pinned2a63 (σ := Slot.Mem) (by decide))
    (pushAt (i := 0x2a63) (fun _ mem => .pushRex 0x41 0x55 (by decide) (by decide) mem))
  have h2a65 := row p (f := stackForm) f.stack 0x2a65 0x2a67 [0x41, 0x54]
    (Ops.pinned2a65 (σ := Slot.Mem) (by decide))
    (pushAt (i := 0x2a65) (fun _ mem => .pushRex 0x41 0x54 (by decide) (by decide) mem))
  have h2a67 := row p (f := stackForm) f.stack 0x2a67 0x2a68 [0x53]
    (Ops.pinned2a67 (σ := Slot.Mem) (by decide))
    (pushAt (i := 0x2a67) (fun _ mem => .push 0x53 (by decide) mem))
  have h2a68 := row p (f := stackForm) f.stack 0x2a68 0x2a69 [0x50]
    (Ops.pinned2a68 (σ := Slot.Mem) (by decide))
    (pushAt (i := 0x2a68) (fun _ mem => .push 0x50 (by decide) mem))
  have h2a69 := row p (f := RegMove.form) f.move 0x2a69 0x2a6b [0x89, 0xD3]
    (Ops.pinned2a69 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2a69) (.mov_r32_r32 0xd3 (by decide)))
  have h2a6b := row p (f := RegMove.form) f.move 0x2a6b 0x2a6e [0x41, 0x89, 0xF7]
    (Ops.pinned2a6b (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2a6b) (.mov_r32_r32_rex 0x41 0xf7 (by decide) (by decide)))
  have h2a6e := row p (f := RegMove.form) f.move 0x2a6e 0x2a71 [0x49, 0x89, 0xFC]
    (Ops.pinned2a6e (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2a6e) (.mov_r64_r64 0x49 0xfc (by decide) (by decide)))
  have h2a71 := row p (f := RegMove.form) f.move 0x2a71 0x2a78 [0x48, 0x8D, 0x35, 0x46, 0x4B, 0x02, 0x00]
    (Ops.pinned2a71 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2a71) (.lea_r64 0x48 (by decide) 6 (.rip 0x24b46) (by decide) (by decide) (by decide)))
  have h2a78 := row p (f := RegMove.form) f.move 0x2a78 0x2a7d [0xBA, 0x01, 0x00, 0x00, 0x00]
    (Ops.pinned2a78 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2a78) (.mov_r32_imm32 0xba (by decide) 0x1))
  have h2a7d := row p (f := callForm) f.call 0x2a7d 0x2a82 [0xE8, 0x98, 0xFF, 0xFF, 0xFF]
    (Ops.pinned2a7d (σ := Slot.Mem) (by decide))
    (callAt (i := 0x2a7d) 0xffffff98)
  exact ((h2a5b.join (h2a5c.join h2a5f)).join ((h2a61.join h2a63).join (h2a65.join h2a67))).join ((h2a68.join (h2a69.join h2a6b)).join ((h2a6e.join h2a71).join (h2a78.join h2a7d)))

private theorem block2a82 (f : Families) (p : Horizon r k t) :
    SiteRange r t 0x2a82 0x2aae := by
  have h2a82 := row p (f := regLogicForm) f.logic 0x2a82 0x2a85 [0x45, 0x31, 0xF6]
    (Ops.pinned2a82 (σ := Slot.Mem) (by decide))
    (logicAt (i := 0x2a82) (fun _ => .xor_r32_r32_rex 0x45 0xf6 (by decide) (by decide)))
  have h2a85 := row p (f := regLogicForm) f.logic 0x2a85 0x2a87 [0x85, 0xC0]
    (Ops.pinned2a85 (σ := Slot.Mem) (by decide))
    (logicAt (i := 0x2a85) (fun _ => .test_r32_r32 0xc0 (by decide)))
  have h2a87 := row p (f := jumpForm) f.jump 0x2a87 0x2a8d [0x0F, 0x84, 0x28, 0x01, 0x00, 0x00]
    (Ops.pinned2a87 (σ := Slot.Mem) (by decide))
    (branch32 (i := 0x2a87) 4 0x128)
  have h2a8d := row p (f := loadForm) f.load 0x2a8d 0x2a92 [0x41, 0x8B, 0x44, 0x24, 0x08]
    (Ops.pinned2a8d (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.sib 12 none 0 (.d8 0x8)).addr s (offsetBy s.RIP 5)) 4 := by
        rw [ip]
        exact operand
      exact ⟨knownAt (pcAt 0x2a8d), ⟨_, _, _, _, _,
        .r32Rex 0x41 (by decide) 0 (.sib 12 none 0 (.d8 0x8)) (by decide) (by decide) (by decide),
        ⟨rfl, mem.perms.1⟩, rfl⟩, preserved 0x2a8d⟩)
  have h2a92 := row p (f := regLogicForm) f.logic 0x2a92 0x2a94 [0x85, 0xC0]
    (Ops.pinned2a92 (σ := Slot.Mem) (by decide))
    (logicAt (i := 0x2a92) (fun _ => .test_r32_r32 0xc0 (by decide)))
  have h2a94 := row p (f := jumpForm) f.jump 0x2a94 0x2a9a [0x0F, 0x84, 0x1B, 0x01, 0x00, 0x00]
    (Ops.pinned2a94 (σ := Slot.Mem) (by decide))
    (branch32 (i := 0x2a94) 4 0x11b)
  have h2a9a := row p (f := regLogicForm) f.logic 0x2a9a 0x2a9d [0x45, 0x31, 0xED]
    (Ops.pinned2a9a (σ := Slot.Mem) (by decide))
    (logicAt (i := 0x2a9a) (fun _ => .xor_r32_r32_rex 0x45 0xed (by decide) (by decide)))
  have h2a9d := row p (f := regLogicForm) f.logic 0x2a9d 0x2aa0 [0x45, 0x31, 0xF6]
    (Ops.pinned2a9d (σ := Slot.Mem) (by decide))
    (logicAt (i := 0x2a9d) (fun _ => .xor_r32_r32_rex 0x45 0xf6 (by decide) (by decide)))
  have h2aa0 := row p (f := movLoadForm) f.load64 0x2aa0 0x2aa4 [0x49, 0x8B, 0x0C, 0x24]
    (Ops.pinned2aa0 (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.sib 12 none 0 .none).addr s (offsetBy s.RIP 4)) 8 := by
        rw [ip]
        exact operand
      exact ⟨knownAt (pcAt 0x2aa0), ⟨0x49, 1, (.sib 12 none 0 .none),
        (by decide), (by decide), (by decide), (by decide), rfl,
        ⟨rfl, mem.perms.1⟩, fun _ h => h⟩, preserved 0x2aa0⟩)
  have h2aa4 := row p (f := RegMove.form) f.move 0x2aa4 0x2aa8 [0x48, 0x8D, 0x51, 0x01]
    (Ops.pinned2aa4 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2aa4) (.lea_r64 0x48 (by decide) 2 (.base 1 (.d8 0x1)) (by decide) (by decide) (by decide)))
  have h2aa8 := row p (f := movStoreForm) f.store64 0x2aa8 0x2aac [0x49, 0x89, 0x14, 0x24]
    (Ops.pinned2aa8 (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.sib 12 none 0 .none).addr s (offsetBy s.RIP 4)) 8 := by
        rw [ip]
        exact operand
      exact ⟨knownAt (pcAt 0x2aa8), ⟨0x49, 2, (.sib 12 none 0 .none),
        (by decide), (by decide), (by decide), (by decide), rfl,
        ⟨rfl, mem.perms.2⟩, fun _ h => h⟩, preserved 0x2aa8⟩)
  have h2aac := row p (f := loadForm) f.load 0x2aac 0x2aae [0x8A, 0x09]
    (Ops.pinned2aac (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.base 1 .none).addr s (offsetBy s.RIP 2)) 1 := by
        rw [ip]
        exact operand
      exact ⟨knownAt (pcAt 0x2aac), ⟨_, _, _, _, _,
        .r8 1 (.base 1 .none) (by decide) (by decide) (by decide),
        ⟨rfl, mem.perms.1⟩, rfl⟩, preserved 0x2aac⟩)
  exact ((h2a82.join (h2a85.join h2a87)).join (h2a8d.join (h2a92.join h2a94))).join ((h2a9a.join (h2a9d.join h2aa0)).join (h2aa4.join (h2aa8.join h2aac)))

private theorem block2aae (f : Families) (p : Horizon r k t) :
    SiteRange r t 0x2aae 0x2ad8 := by
  have h2aae := row p (f := regAluForm) f.alu 0x2aae 0x2ab0 [0xFF, 0xC8]
    (Ops.pinned2aae (σ := Slot.Mem) (by decide))
    (incDecAt (i := 0x2aae) (.dec_r32 0xc8 (by decide) (by decide)))
  have h2ab0 := row p (f := storeForm) f.store 0x2ab0 0x2ab5 [0x41, 0x89, 0x44, 0x24, 0x08]
    (Ops.pinned2ab0 (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.sib 12 none 0 (.d8 0x8)).addr s (offsetBy s.RIP 5)) 4 := by
        rw [ip]
        exact operand
      exact ⟨knownAt (pcAt 0x2ab0), ⟨_, _, _, _,
        .mov_m32_r32 0x41 (by decide) 0 (.sib 12 none 0 (.d8 0x8)) (by decide) (by decide) (by decide),
        ⟨rfl, mem.perms.2⟩, rfl⟩, preserved 0x2ab0⟩)
  have h2ab5 := row p (f := regAluForm) f.alu 0x2ab5 0x2ab8 [0x80, 0xF9, 0x22]
    (Ops.pinned2ab5 (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x2ab5) (.cmp_r8_imm8 0xf9 0x22 (by decide) (by decide) (by decide)))
  have h2ab8 := row p (f := jumpForm) f.jump 0x2ab8 0x2abe [0x0F, 0x84, 0xED, 0x00, 0x00, 0x00]
    (Ops.pinned2ab8 (σ := Slot.Mem) (by decide))
    (branch32 (i := 0x2ab8) 4 0xed)
  have h2abe := row p (f := regAluForm) f.alu 0x2abe 0x2ac1 [0x80, 0xF9, 0x20]
    (Ops.pinned2abe (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x2abe) (.cmp_r8_imm8 0xf9 0x20 (by decide) (by decide) (by decide)))
  have h2ac1 := row p (f := jumpForm) f.jump 0x2ac1 0x2ac7 [0x0F, 0x82, 0xEE, 0x00, 0x00, 0x00]
    (Ops.pinned2ac1 (σ := Slot.Mem) (by decide))
    (branch32 (i := 0x2ac1) 2 0xee)
  have h2ac7 := row p (f := regAluForm) f.alu 0x2ac7 0x2aca [0x41, 0xFF, 0xC5]
    (Ops.pinned2ac7 (σ := Slot.Mem) (by decide))
    (incDecAt (i := 0x2ac7) (.inc_r32_rex 0x41 0xc5 (by decide) (by decide) (by decide)))
  have h2aca := row p (f := regAluForm) f.alu 0x2aca 0x2acd [0x45, 0x39, 0xFD]
    (Ops.pinned2aca (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x2aca) (.cmp_r32_r32_rex 0x45 0xfd (by decide) (by decide)))
  have h2acd := row p (f := jumpForm) f.jump 0x2acd 0x2ad3 [0x0F, 0x87, 0xE2, 0x00, 0x00, 0x00]
    (Ops.pinned2acd (σ := Slot.Mem) (by decide))
    (branch32 (i := 0x2acd) 7 0xe2)
  have h2ad3 := row p (f := regAluForm) f.alu 0x2ad3 0x2ad6 [0x80, 0xF9, 0x5C]
    (Ops.pinned2ad3 (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x2ad3) (.cmp_r8_imm8 0xf9 0x5c (by decide) (by decide) (by decide)))
  have h2ad6 := row p (f := jumpForm) f.jump 0x2ad6 0x2ad8 [0x75, 0x30]
    (Ops.pinned2ad6 (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x2ad6) 5 0x30)
  exact ((h2aae.join h2ab0).join (h2ab5.join (h2ab8.join h2abe))).join ((h2ac1.join (h2ac7.join h2aca)).join (h2acd.join (h2ad3.join h2ad6)))

private theorem block2ad8 (f : Families) (p : Horizon r k t) :
    SiteRange r t 0x2ad8 0x2b08 := by
  have h2ad8 := row p (f := RegMove.form) f.move 0x2ad8 0x2adb [0x4C, 0x89, 0xE7]
    (Ops.pinned2ad8 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2ad8) (.mov_r64_r64 0x4c 0xe7 (by decide) (by decide)))
  have h2adb := row p (f := RegMove.form) f.move 0x2adb 0x2ae2 [0x48, 0x8D, 0x35, 0x2E, 0x47, 0x02, 0x00]
    (Ops.pinned2adb (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2adb) (.lea_r64 0x48 (by decide) 6 (.rip 0x2472e) (by decide) (by decide) (by decide)))
  have h2ae2 := row p (f := RegMove.form) f.move 0x2ae2 0x2ae7 [0xBA, 0x01, 0x00, 0x00, 0x00]
    (Ops.pinned2ae2 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2ae2) (.mov_r32_imm32 0xba (by decide) 0x1))
  have h2ae7 := row p (f := callForm) f.call 0x2ae7 0x2aec [0xE8, 0x2E, 0xFF, 0xFF, 0xFF]
    (Ops.pinned2ae7 (σ := Slot.Mem) (by decide))
    (callAt (i := 0x2ae7) 0xffffff2e)
  have h2aec := row p (f := regLogicForm) f.logic 0x2aec 0x2aee [0x85, 0xC0]
    (Ops.pinned2aec (σ := Slot.Mem) (by decide))
    (logicAt (i := 0x2aec) (fun _ => .test_r32_r32 0xc0 (by decide)))
  have h2aee := row p (f := jumpForm) f.jump 0x2aee 0x2af0 [0x75, 0x18]
    (Ops.pinned2aee (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x2aee) 5 0x18)
  have h2af0 := row p (f := RegMove.form) f.move 0x2af0 0x2af3 [0x4C, 0x89, 0xE7]
    (Ops.pinned2af0 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2af0) (.mov_r64_r64 0x4c 0xe7 (by decide) (by decide)))
  have h2af3 := row p (f := RegMove.form) f.move 0x2af3 0x2afa [0x48, 0x8D, 0x35, 0xC4, 0x4A, 0x02, 0x00]
    (Ops.pinned2af3 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2af3) (.lea_r64 0x48 (by decide) 6 (.rip 0x24ac4) (by decide) (by decide) (by decide)))
  have h2afa := row p (f := RegMove.form) f.move 0x2afa 0x2aff [0xBA, 0x01, 0x00, 0x00, 0x00]
    (Ops.pinned2afa (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2afa) (.mov_r32_imm32 0xba (by decide) 0x1))
  have h2aff := row p (f := callForm) f.call 0x2aff 0x2b04 [0xE8, 0x16, 0xFF, 0xFF, 0xFF]
    (Ops.pinned2aff (σ := Slot.Mem) (by decide))
    (callAt (i := 0x2aff) 0xffffff16)
  have h2b04 := row p (f := regLogicForm) f.logic 0x2b04 0x2b06 [0x85, 0xC0]
    (Ops.pinned2b04 (σ := Slot.Mem) (by decide))
    (logicAt (i := 0x2b04) (fun _ => .test_r32_r32 0xc0 (by decide)))
  have h2b06 := row p (f := jumpForm) f.jump 0x2b06 0x2b08 [0x74, 0x0E]
    (Ops.pinned2b06 (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x2b06) 4 0xe)
  exact ((h2ad8.join (h2adb.join h2ae2)).join (h2ae7.join (h2aec.join h2aee))).join ((h2af0.join (h2af3.join h2afa)).join (h2aff.join (h2b04.join h2b06)))

private theorem block2b08 (f : Families) (p : Horizon r k t) :
    SiteRange r t 0x2b08 0x2b3c := by
  have h2b08 := row p (f := loadForm) f.load 0x2b08 0x2b0d [0x41, 0x8B, 0x44, 0x24, 0x08]
    (Ops.pinned2b08 (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.sib 12 none 0 (.d8 0x8)).addr s (offsetBy s.RIP 5)) 4 := by
        rw [ip]
        exact operand
      exact ⟨knownAt (pcAt 0x2b08), ⟨_, _, _, _, _,
        .r32Rex 0x41 (by decide) 0 (.sib 12 none 0 (.d8 0x8)) (by decide) (by decide) (by decide),
        ⟨rfl, mem.perms.1⟩, rfl⟩, preserved 0x2b08⟩)
  have h2b0d := row p (f := regLogicForm) f.logic 0x2b0d 0x2b0f [0x85, 0xC0]
    (Ops.pinned2b0d (σ := Slot.Mem) (by decide))
    (logicAt (i := 0x2b0d) (fun _ => .test_r32_r32 0xc0 (by decide)))
  have h2b0f := row p (f := jumpForm) f.jump 0x2b0f 0x2b11 [0x75, 0x8F]
    (Ops.pinned2b0f (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x2b0f) 5 0x8f)
  have h2b11 := row p (f := jumpForm) f.jump 0x2b11 0x2b16 [0xE9, 0x9F, 0x00, 0x00, 0x00]
    (Ops.pinned2b11 (σ := Slot.Mem) (by decide))
    (jumpAt (i := 0x2b11) (fun _ ip => .jmp32 0x9f (by rw [ip]; decide)))
  have h2b16 := row p (f := RegMove.form) f.move 0x2b16 0x2b19 [0x4C, 0x89, 0xE7]
    (Ops.pinned2b16 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2b16) (.mov_r64_r64 0x4c 0xe7 (by decide) (by decide)))
  have h2b19 := row p (f := RegMove.form) f.move 0x2b19 0x2b20 [0x48, 0x8D, 0x35, 0x0D, 0x47, 0x02, 0x00]
    (Ops.pinned2b19 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2b19) (.lea_r64 0x48 (by decide) 6 (.rip 0x2470d) (by decide) (by decide) (by decide)))
  have h2b20 := row p (f := RegMove.form) f.move 0x2b20 0x2b25 [0xBA, 0x03, 0x00, 0x00, 0x00]
    (Ops.pinned2b20 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2b20) (.mov_r32_imm32 0xba (by decide) 0x3))
  have h2b25 := row p (f := callForm) f.call 0x2b25 0x2b2a [0xE8, 0xF0, 0xFE, 0xFF, 0xFF]
    (Ops.pinned2b25 (σ := Slot.Mem) (by decide))
    (callAt (i := 0x2b25) 0xfffffef0)
  have h2b2a := row p (f := regLogicForm) f.logic 0x2b2a 0x2b2c [0x85, 0xC0]
    (Ops.pinned2b2a (σ := Slot.Mem) (by decide))
    (logicAt (i := 0x2b2a) (fun _ => .test_r32_r32 0xc0 (by decide)))
  have h2b2c := row p (f := jumpForm) f.jump 0x2b2c 0x2b32 [0x0F, 0x84, 0x83, 0x00, 0x00, 0x00]
    (Ops.pinned2b2c (σ := Slot.Mem) (by decide))
    (branch32 (i := 0x2b2c) 4 0x83)
  have h2b32 := row p (f := loadForm) f.load 0x2b32 0x2b37 [0x41, 0x8B, 0x44, 0x24, 0x08]
    (Ops.pinned2b32 (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.sib 12 none 0 (.d8 0x8)).addr s (offsetBy s.RIP 5)) 4 := by
        rw [ip]
        exact operand
      exact ⟨knownAt (pcAt 0x2b32), ⟨_, _, _, _, _,
        .r32Rex 0x41 (by decide) 0 (.sib 12 none 0 (.d8 0x8)) (by decide) (by decide) (by decide),
        ⟨rfl, mem.perms.1⟩, rfl⟩, preserved 0x2b32⟩)
  have h2b37 := row p (f := regAluForm) f.alu 0x2b37 0x2b3a [0x83, 0xF8, 0x02]
    (Ops.pinned2b37 (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x2b37) (.cmp_r32_imm8 0xf8 0x2 (by decide) (by decide)))
  have h2b3a := row p (f := jumpForm) f.jump 0x2b3a 0x2b3c [0x72, 0x79]
    (Ops.pinned2b3a (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x2b3a) 2 0x79)
  exact ((h2b08.join (h2b0d.join h2b0f)).join (h2b11.join (h2b16.join h2b19))).join ((h2b20.join (h2b25.join h2b2a)).join ((h2b2c.join h2b32).join (h2b37.join h2b3a)))

private theorem block2b3c (f : Families) (p : Horizon r k t) :
    SiteRange r t 0x2b3c 0x2b64 := by
  have h2b3c := row p (f := movLoadForm) f.load64 0x2b3c 0x2b40 [0x49, 0x8B, 0x0C, 0x24]
    (Ops.pinned2b3c (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.sib 12 none 0 .none).addr s (offsetBy s.RIP 4)) 8 := by
        rw [ip]
        exact operand
      exact ⟨knownAt (pcAt 0x2b3c), ⟨0x49, 1, (.sib 12 none 0 .none),
        (by decide), (by decide), (by decide), (by decide), rfl,
        ⟨rfl, mem.perms.1⟩, fun _ h => h⟩, preserved 0x2b3c⟩)
  have h2b40 := row p (f := extendForm) f.extend 0x2b40 0x2b43 [0x0F, 0xB6, 0x11]
    (Ops.pinned2b40 (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.base 1 .none).addr s (offsetBy s.RIP 3)) 1 := by
        rw [ip]
        exact operand
      exact ⟨knownAt (pcAt 0x2b40), ⟨fun _ h => h, 2, (.base 1 .none), 1, (by decide),
        .plain 0xb6 1 (by decide) (by decide) (by decide),
        mem.span⟩, preserved 0x2b40⟩)
  have h2b43 := row p (f := RegMove.form) f.move 0x2b43 0x2b46 [0x8D, 0x72, 0xD0]
    (Ops.pinned2b43 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2b43) (.lea_r32 6 (.base 2 (.d8 0xd0)) (by decide) (by decide) (by decide)))
  have h2b46 := row p (f := regAluForm) f.alu 0x2b46 0x2b4a [0x40, 0x80, 0xFE, 0x09]
    (Ops.pinned2b46 (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x2b46) (.cmp_r8_imm8_rex 0x40 0xfe 0x9 (by decide) (by decide) (by decide)))
  have h2b4a := row p (f := jumpForm) f.jump 0x2b4a 0x2b4c [0x77, 0x05]
    (Ops.pinned2b4a (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x2b4a) 7 0x5)
  have h2b4c := row p (f := regAluForm) f.alu 0x2b4c 0x2b4f [0x83, 0xC2, 0xD0]
    (Ops.pinned2b4c (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x2b4c) (.add_r32_imm8 0xc2 0xd0 (by decide) (by decide)))
  have h2b4f := row p (f := jumpForm) f.jump 0x2b4f 0x2b51 [0xEB, 0x13]
    (Ops.pinned2b4f (σ := Slot.Mem) (by decide))
    (jumpAt (i := 0x2b4f) (fun _ ip => .jmp8 0x13 (by rw [ip]; decide)))
  have h2b51 := row p (f := RegMove.form) f.move 0x2b51 0x2b54 [0x8D, 0x72, 0x9F]
    (Ops.pinned2b51 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2b51) (.lea_r32 6 (.base 2 (.d8 0x9f)) (by decide) (by decide) (by decide)))
  have h2b54 := row p (f := regAluForm) f.alu 0x2b54 0x2b58 [0x40, 0x80, 0xFE, 0x06]
    (Ops.pinned2b54 (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x2b54) (.cmp_r8_imm8_rex 0x40 0xfe 0x6 (by decide) (by decide) (by decide)))
  have h2b58 := row p (f := jumpForm) f.jump 0x2b58 0x2b5a [0x72, 0x07]
    (Ops.pinned2b58 (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x2b58) 2 0x7)
  have h2b5a := row p (f := RegMove.form) f.move 0x2b5a 0x2b5f [0xBA, 0xFF, 0xFF, 0xFF, 0xFF]
    (Ops.pinned2b5a (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2b5a) (.mov_r32_imm32 0xba (by decide) 0xffffffff))
  have h2b5f := row p (f := jumpForm) f.jump 0x2b5f 0x2b61 [0xEB, 0x03]
    (Ops.pinned2b5f (σ := Slot.Mem) (by decide))
    (jumpAt (i := 0x2b5f) (fun _ ip => .jmp8 0x3 (by rw [ip]; decide)))
  have h2b61 := row p (f := regAluForm) f.alu 0x2b61 0x2b64 [0x83, 0xC2, 0xA9]
    (Ops.pinned2b61 (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x2b61) (.add_r32_imm8 0xc2 0xa9 (by decide) (by decide)))
  exact ((h2b3c.join (h2b40.join h2b43)).join (h2b46.join (h2b4a.join h2b4c))).join ((h2b4f.join (h2b51.join h2b54)).join ((h2b58.join h2b5a).join (h2b5f.join h2b61)))

private theorem block2b64 (f : Families) (p : Horizon r k t) :
    SiteRange r t 0x2b64 0x2b89 := by
  have h2b64 := row p (f := extendForm) f.extend 0x2b64 0x2b68 [0x0F, 0xB6, 0x71, 0x01]
    (Ops.pinned2b64 (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.base 1 (.d8 0x1)).addr s (offsetBy s.RIP 4)) 1 := by
        rw [ip]
        exact operand
      exact ⟨knownAt (pcAt 0x2b64), ⟨fun _ h => h, 6, (.base 1 (.d8 0x1)), 1, (by decide),
        .plain 0xb6 1 (by decide) (by decide) (by decide),
        mem.span⟩, preserved 0x2b64⟩)
  have h2b68 := row p (f := RegMove.form) f.move 0x2b68 0x2b6b [0x8D, 0x7E, 0xD0]
    (Ops.pinned2b68 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2b68) (.lea_r32 7 (.base 6 (.d8 0xd0)) (by decide) (by decide) (by decide)))
  have h2b6b := row p (f := regAluForm) f.alu 0x2b6b 0x2b6f [0x40, 0x80, 0xFF, 0x09]
    (Ops.pinned2b6b (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x2b6b) (.cmp_r8_imm8_rex 0x40 0xff 0x9 (by decide) (by decide) (by decide)))
  have h2b6f := row p (f := jumpForm) f.jump 0x2b6f 0x2b71 [0x77, 0x05]
    (Ops.pinned2b6f (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x2b6f) 7 0x5)
  have h2b71 := row p (f := regAluForm) f.alu 0x2b71 0x2b74 [0x83, 0xC6, 0xD0]
    (Ops.pinned2b71 (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x2b71) (.add_r32_imm8 0xc6 0xd0 (by decide) (by decide)))
  have h2b74 := row p (f := jumpForm) f.jump 0x2b74 0x2b76 [0xEB, 0x13]
    (Ops.pinned2b74 (σ := Slot.Mem) (by decide))
    (jumpAt (i := 0x2b74) (fun _ ip => .jmp8 0x13 (by rw [ip]; decide)))
  have h2b76 := row p (f := RegMove.form) f.move 0x2b76 0x2b79 [0x8D, 0x7E, 0x9F]
    (Ops.pinned2b76 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2b76) (.lea_r32 7 (.base 6 (.d8 0x9f)) (by decide) (by decide) (by decide)))
  have h2b79 := row p (f := regAluForm) f.alu 0x2b79 0x2b7d [0x40, 0x80, 0xFF, 0x06]
    (Ops.pinned2b79 (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x2b79) (.cmp_r8_imm8_rex 0x40 0xff 0x6 (by decide) (by decide) (by decide)))
  have h2b7d := row p (f := jumpForm) f.jump 0x2b7d 0x2b7f [0x72, 0x07]
    (Ops.pinned2b7d (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x2b7d) 2 0x7)
  have h2b7f := row p (f := RegMove.form) f.move 0x2b7f 0x2b84 [0xBE, 0xFF, 0xFF, 0xFF, 0xFF]
    (Ops.pinned2b7f (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2b7f) (.mov_r32_imm32 0xbe (by decide) 0xffffffff))
  have h2b84 := row p (f := jumpForm) f.jump 0x2b84 0x2b86 [0xEB, 0x03]
    (Ops.pinned2b84 (σ := Slot.Mem) (by decide))
    (jumpAt (i := 0x2b84) (fun _ ip => .jmp8 0x3 (by rw [ip]; decide)))
  have h2b86 := row p (f := regAluForm) f.alu 0x2b86 0x2b89 [0x83, 0xC6, 0xA9]
    (Ops.pinned2b86 (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x2b86) (.add_r32_imm8 0xc6 0xa9 (by decide) (by decide)))
  exact ((h2b64.join (h2b68.join h2b6b)).join (h2b6f.join (h2b71.join h2b74))).join ((h2b76.join (h2b79.join h2b7d)).join (h2b7f.join (h2b84.join h2b86)))

private theorem block2b89 (f : Families) (p : Horizon r k t) :
    SiteRange r t 0x2b89 0x2bab := by
  have h2b89 := row p (f := regAluForm) f.alu 0x2b89 0x2b8c [0x83, 0xFA, 0x01]
    (Ops.pinned2b89 (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x2b89) (.cmp_r32_imm8 0xfa 0x1 (by decide) (by decide)))
  have h2b8c := row p (f := jumpForm) f.jump 0x2b8c 0x2b8e [0x77, 0x27]
    (Ops.pinned2b8c (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x2b8c) 7 0x27)
  have h2b8e := row p (f := regLogicForm) f.logic 0x2b8e 0x2b90 [0x85, 0xF6]
    (Ops.pinned2b8e (σ := Slot.Mem) (by decide))
    (logicAt (i := 0x2b8e) (fun _ => .test_r32_r32 0xf6 (by decide)))
  have h2b90 := row p (f := jumpForm) f.jump 0x2b90 0x2b92 [0x78, 0x23]
    (Ops.pinned2b90 (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x2b90) 8 0x23)
  have h2b92 := row p (f := regLogicForm) f.logic 0x2b92 0x2b94 [0x09, 0xD6]
    (Ops.pinned2b92 (σ := Slot.Mem) (by decide))
    (logicAt (i := 0x2b92) (fun _ => .or_r32_r32 0xd6 (by decide)))
  have h2b94 := row p (f := jumpForm) f.jump 0x2b94 0x2b96 [0x74, 0x1F]
    (Ops.pinned2b94 (σ := Slot.Mem) (by decide))
    (branch8 (i := 0x2b94) 4 0x1f)
  have h2b96 := row p (f := regAluForm) f.alu 0x2b96 0x2b9a [0x48, 0x83, 0xC1, 0x02]
    (Ops.pinned2b96 (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x2b96) (.add_r64_imm8 0x48 0xc1 0x2 (by decide) (by decide) (by decide)))
  have h2b9a := row p (f := movStoreForm) f.store64 0x2b9a 0x2b9e [0x49, 0x89, 0x0C, 0x24]
    (Ops.pinned2b9a (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.sib 12 none 0 .none).addr s (offsetBy s.RIP 4)) 8 := by
        rw [ip]
        exact operand
      exact ⟨knownAt (pcAt 0x2b9a), ⟨0x49, 1, (.sib 12 none 0 .none),
        (by decide), (by decide), (by decide), (by decide), rfl,
        ⟨rfl, mem.perms.2⟩, fun _ h => h⟩, preserved 0x2b9a⟩)
  have h2b9e := row p (f := regAluForm) f.alu 0x2b9e 0x2ba1 [0x83, 0xC0, 0xFE]
    (Ops.pinned2b9e (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x2b9e) (.add_r32_imm8 0xc0 0xfe (by decide) (by decide)))
  have h2ba1 := row p (f := storeForm) f.store 0x2ba1 0x2ba6 [0x41, 0x89, 0x44, 0x24, 0x08]
    (Ops.pinned2ba1 (σ := Slot.Mem) (by decide))
    (by
      intro s _ ip operand
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have mem : OperandBytes s ((AddrMode.sib 12 none 0 (.d8 0x8)).addr s (offsetBy s.RIP 5)) 4 := by
        rw [ip]
        exact operand
      exact ⟨knownAt (pcAt 0x2ba1), ⟨_, _, _, _,
        .mov_m32_r32 0x41 (by decide) 0 (.sib 12 none 0 (.d8 0x8)) (by decide) (by decide) (by decide),
        ⟨rfl, mem.perms.2⟩, rfl⟩, preserved 0x2ba1⟩)
  have h2ba6 := row p (f := jumpForm) f.jump 0x2ba6 0x2bab [0xE9, 0x62, 0xFF, 0xFF, 0xFF]
    (Ops.pinned2ba6 (σ := Slot.Mem) (by decide))
    (jumpAt (i := 0x2ba6) (fun _ ip => .jmp32 0xffffff62 (by rw [ip]; decide)))
  exact ((h2b89.join h2b8c).join (h2b8e.join (h2b90.join h2b92))).join ((h2b94.join (h2b96.join h2b9a)).join (h2b9e.join (h2ba1.join h2ba6)))

private theorem block2bab (f : Families) (p : Horizon r k t) :
    SiteRange r t 0x2bab 0x2bc7 := by
  have h2bab := row p (f := regLogicForm) f.logic 0x2bab 0x2bae [0x45, 0x31, 0xF6]
    (Ops.pinned2bab (σ := Slot.Mem) (by decide))
    (logicAt (i := 0x2bab) (fun _ => .xor_r32_r32_rex 0x45 0xf6 (by decide) (by decide)))
  have h2bae := row p (f := regLogicForm) f.logic 0x2bae 0x2bb1 [0x41, 0x09, 0xDD]
    (Ops.pinned2bae (σ := Slot.Mem) (by decide))
    (logicAt (i := 0x2bae) (fun _ => .or_r32_r32_rex 0x41 0xdd (by decide) (by decide)))
  have h2bb1 := row p (f := condForm) f.cond 0x2bb1 0x2bb5 [0x41, 0x0F, 0x95, 0xC6]
    (Ops.pinned2bb1 (σ := Slot.Mem) (by decide))
    (condAt (i := 0x2bb1) 5 (.set8Rex 0x41 0xc6 (by decide) (by decide)))
  have h2bb5 := row p (f := RegMove.form) f.move 0x2bb5 0x2bb8 [0x44, 0x89, 0xF0]
    (Ops.pinned2bb5 (σ := Slot.Mem) (by decide))
    (moveAt (i := 0x2bb5) (.mov_r32_r32_rex 0x44 0xf0 (by decide) (by decide)))
  have h2bb8 := row p (f := regAluForm) f.alu 0x2bb8 0x2bbc [0x48, 0x83, 0xC4, 0x08]
    (Ops.pinned2bb8 (σ := Slot.Mem) (by decide))
    (aluAt (i := 0x2bb8) (.add_r64_imm8 0x48 0xc4 0x8 (by decide) (by decide) (by decide)))
  have h2bbc := row p (f := stackForm) f.stack 0x2bbc 0x2bbd [0x5B]
    (Ops.pinned2bbc (σ := Slot.Mem) (by decide))
    (popAt (i := 0x2bbc) (fun _ mem => .pop 0x5b (by decide) mem))
  have h2bbd := row p (f := stackForm) f.stack 0x2bbd 0x2bbf [0x41, 0x5C]
    (Ops.pinned2bbd (σ := Slot.Mem) (by decide))
    (popAt (i := 0x2bbd) (fun _ mem => .popRex 0x41 0x5c (by decide) (by decide) mem))
  have h2bbf := row p (f := stackForm) f.stack 0x2bbf 0x2bc1 [0x41, 0x5D]
    (Ops.pinned2bbf (σ := Slot.Mem) (by decide))
    (popAt (i := 0x2bbf) (fun _ mem => .popRex 0x41 0x5d (by decide) (by decide) mem))
  have h2bc1 := row p (f := stackForm) f.stack 0x2bc1 0x2bc3 [0x41, 0x5E]
    (Ops.pinned2bc1 (σ := Slot.Mem) (by decide))
    (popAt (i := 0x2bc1) (fun _ mem => .popRex 0x41 0x5e (by decide) (by decide) mem))
  have h2bc3 := row p (f := stackForm) f.stack 0x2bc3 0x2bc5 [0x41, 0x5F]
    (Ops.pinned2bc3 (σ := Slot.Mem) (by decide))
    (popAt (i := 0x2bc3) (fun _ mem => .popRex 0x41 0x5f (by decide) (by decide) mem))
  have h2bc5 := row p (f := stackForm) f.stack 0x2bc5 0x2bc6 [0x5D]
    (Ops.pinned2bc5 (σ := Slot.Mem) (by decide))
    (popAt (i := 0x2bc5) (fun _ mem => .pop 0x5d (by decide) mem))
  have h2bc6 := row p (f := retForm) f.ret 0x2bc6 0x2bc7 [0xC3]
    (Ops.pinned2bc6 (σ := Slot.Mem) (by decide))
    (retAt 0x2bc6)
  exact ((h2bab.join (h2bae.join h2bb1)).join (h2bb5.join (h2bb8.join h2bbc))).join ((h2bbd.join (h2bbf.join h2bc1)).join (h2bc3.join (h2bc5.join h2bc6)))

theorem sitesOfFamilies (f : Families) : Sites := by
  intro r k t p _
  have before : SiteRange r t 0x2920 0x2922 := SiteRange.empty (by decide +kernel)
  have b2922 := block2922 f p
  have b2960 := block2960 f p
  have b298a := block298a f p
  have b29aa := block29aa f p
  have b29de := block29de f p
  have b2a05 := block2a05 f p
  have b2a1a := block2a1a f p
  have b2a40 := block2a40 f p
  have b2a5b := block2a5b f p
  have b2a82 := block2a82 f p
  have b2aae := block2aae f p
  have b2ad8 := block2ad8 f p
  have b2b08 := block2b08 f p
  have b2b3c := block2b3c f p
  have b2b64 := block2b64 f p
  have b2b89 := block2b89 f p
  have b2bab := block2bab f p
  exact (((before.join b2922).join (b2960.join b298a)).join ((b29aa.join b29de).join (b2a05.join (b2a1a.join b2a40)))).join (((b2a5b.join b2a82).join (b2aae.join b2ad8)).join ((b2b08.join b2b3c).join (b2b64.join (b2b89.join b2bab))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2920
