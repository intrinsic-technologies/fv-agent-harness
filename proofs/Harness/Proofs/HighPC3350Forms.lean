import Harness.Proofs.ProcessTransportHighStep
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotCondSpec
import Harness.Proofs.ProcessSlotExtendForms
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotReadAluSpec
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotWordSpec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3350
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Rules : Prop where
  move : RegMove.Replay
  alu : RegAluTransport
  logic : RegLogicTransport
  branch : JumpTransport
  choose : CondTransport
  call : SlotTransportFor callForm
  readWord : MovLoadTransport
  writeWord : MovStoreTransport
  readByte : LoadTransport
  extendByte : ExtendTransport
  writeDword : StoreTransport
  compareByte : ReadAlu.Transport

variable {r : KernelRun} {k t i : Nat} {bs : List UInt8}

theorem interval (p : Horizon r k t) (a b : Nat) (raw : List UInt8) {f : FormFamily}
    (cert : High.Supports f a raw) (rule : SlotTransportFor f)
    (pin : Slice image a raw := by exact sectionAt (by decide +kernel))
    (len : siteLength a = raw.length := by rfl)
    (gap : ∀ d : Fin (b - (a+1)), siteLength (a+1+d.val) = 0 := by decide +kernel) :
    SiteRange r t a b :=
  High.covered p rule cert pin len gap

private theorem unchanged (ok : Enough (needed (pcAt i)) (liveOut i)) :
    FlagSet (liveOut i) (knownAt (pcAt i)) :=
  fun _ hit => Enough.bit ok hit

theorem move (enc : RegMove.Bytes bs)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) :
    High.Supports RegMove.form i bs :=
  fun _ _ _ _ => ⟨_,⟨enc,rfl⟩,unchanged ok⟩

theorem choose (cc : BitVec 4) (enc : CondCode cc bs)
    (flags : KnownCondition (knownAt (pcAt i)) cc := by
      intro f hf
      cases f <;> revert hf <;> decide)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) :
    High.Supports condForm i bs :=
  fun _ _ _ _ => ⟨_,⟨cc,enc,flags,rfl⟩,unchanged ok⟩

theorem alu (enc : RegAlu bs false)
    (ok : Enough 2241 (liveOut i) := by decide) : High.Supports regAluForm i bs := by
  intro _ _ _ _
  refine ⟨regAluFlags false (knownAt (pcAt i)),⟨false,enc,fun _ h => h.2⟩,?_⟩
  let out := regAluFlags false (knownAt (pcAt i))
  have mask : FlagSet 2241 out :=
    (FlagSet.cfZf (known := out) rfl rfl).union
      ((FlagSet.sf (known := out) rfl).union (FlagSet.single (i := 11) (known := out) rfl))
  exact mask.project ok

theorem increment (enc : RegAlu bs true) (ok : Enough 0 (liveOut i) := by decide) :
    High.Supports regAluForm i bs :=
  fun _ _ _ _ => ⟨regAluFlags true (knownAt (pcAt i)),⟨true,enc,fun _ h => h.2⟩,
    (FlagSet.empty _).project ok⟩

theorem logic (enc : ∀ s : Slot.CPU, RegLogicEncoding (knownAt (pcAt i)) s bs
      (logicKnown (knownAt (pcAt i))))
    (ok : Enough 64 (liveOut i) := by decide) : High.Supports regLogicForm i bs := by
  intro s _ _ _
  refine ⟨logicKnown (knownAt (pcAt i)),⟨_,enc s,fun _ h => h⟩,?_⟩
  exact (FlagSet.zf (known := logicKnown (knownAt (pcAt i))) rfl).project ok

theorem shift : High.Supports regLogicForm 0x3644 [0xc1,0xe2,0x05] := by
  intro s _ _ _
  refine ⟨shiftKnown (knownAt (pcAt 0x3644)) 5,⟨_,.shl_r32_imm8 0xe2 5 (by decide) (by decide),fun _ h => h⟩,?_⟩
  exact (FlagSet.empty _).project (by decide)

private theorem branch (enc : ∀ s : Slot.CPU, s.RIP = pcAt i →
    JumpEncoding (knownAt (pcAt i)) s bs)
    (ok : Enough (needed (pcAt i)) (liveOut i)) : High.Supports jumpForm i bs :=
  fun s _ ip _ => ⟨knownAt (pcAt i),⟨enc s ip,fun _ h => h⟩,unchanged ok⟩

theorem jcc8 (cc : BitVec 4) (disp : BitVec 8)
    (flags : KnownCondition (knownAt (pcAt i)) cc := by
      intro f hf
      cases f <;> revert hf <;> decide)
    (target : (branchTarget (pcAt i) 2 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) :
    High.Supports jumpForm i (jccOpcode8 cc :: immBytes 8 disp) :=
  branch (fun _ ip => .jcc8 cc disp flags (fun _ => by rw [ip]; exact target)) ok

theorem jcc32 (cc : BitVec 4) (disp : BitVec 32)
    (flags : KnownCondition (knownAt (pcAt i)) cc := by
      intro f hf
      cases f <;> revert hf <;> decide)
    (target : (branchTarget (pcAt i) 6 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) :
    High.Supports jumpForm i (0x0f :: jccOpcode32 cc :: immBytes 32 disp) :=
  branch (fun _ ip => .jcc32 cc disp flags (fun _ => by rw [ip]; exact target)) ok

theorem jmp8 (disp : BitVec 8)
    (target : (branchTarget (pcAt i) 2 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) :
    High.Supports jumpForm i (0xeb :: immBytes 8 disp) :=
  branch (fun _ ip => .jmp8 disp (by rw [ip]; exact target)) ok

theorem jmp32 (disp : BitVec 32)
    (target : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) :
    High.Supports jumpForm i (0xe9 :: immBytes 32 disp) :=
  branch (fun _ ip => .jmp32 disp (by rw [ip]; exact target)) ok

theorem callQuoted : High.Supports callForm 0x345e [0xe8,0x3f,0x0c,0,0] := by
  intro s _ ip mapped
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have mem : OperandBytes s (pushAddr s) 8 := mapped
  refine ⟨knownAt (pcAt 0x345e),⟨rfl,.inl ⟨0xc3f,rfl,?_,⟨rfl,mem.perms.2⟩⟩⟩,
    unchanged (by decide)⟩
  rw [ip]
  decide

private theorem dataAt {s : Slot.CPU} {n : Nat} {am : AddrMode} {len : Nat}
    (acc : siteAccess i = .data n am)
    (ip : s.RIP = pcAt i) (mapped : (siteAccess i).Mapped s i len) :
    OperandBytes s (am.addr s (offsetBy s.RIP len)) n := by
  rw [acc] at mapped
  rw [ip]
  exact mapped

theorem readWord (rex : UInt8) (reg : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec := by decide)
    (hv : am.Valid := by decide) (hx : rexX rex.toBitVec = am.rexX := by decide)
    (hb : rexB rex.toBitVec = am.rexB := by decide)
    (acc : siteAccess i = .data 8 am := by rfl)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) :
    High.Supports movLoadForm i (rex :: 0x8b :: am.modrm reg :: am.tail) := by
  intro s _ ip mapped
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have mem := dataAt acc ip mapped
  refine ⟨knownAt (pcAt i),⟨rex,reg,am,hr,hv,hx,hb,rfl,⟨rfl,?_⟩,fun _ h => h⟩,unchanged ok⟩
  simp only [List.length_cons] at mem
  rw [movLoadLen, Nat.add_comm 3]
  exact mem.perms.1

theorem writeWord (rex : UInt8) (reg : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec := by decide)
    (hv : am.Valid := by decide) (hx : rexX rex.toBitVec = am.rexX := by decide)
    (hb : rexB rex.toBitVec = am.rexB := by decide)
    (acc : siteAccess i = .data 8 am := by rfl)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) :
    High.Supports movStoreForm i (rex :: 0x89 :: am.modrm reg :: am.tail) := by
  intro s _ ip mapped
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have mem := dataAt acc ip mapped
  refine ⟨knownAt (pcAt i),⟨rex,reg,am,hr,hv,hx,hb,rfl,⟨rfl,?_⟩,fun _ h => h⟩,unchanged ok⟩
  simp only [List.length_cons] at mem
  rw [Nat.add_comm 3]
  exact mem.perms.2

theorem readByte (rex : UInt8) (reg : BitVec 3) (am : AddrMode)
    (hr : RexPrefix rex.toBitVec := by decide)
    (hv : am.Valid := by decide) (hx : rexX rex.toBitVec = am.rexX := by decide)
    (hb : rexB rex.toBitVec = am.rexB := by decide)
    (acc : siteAccess i = .data 1 am := by rfl)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) :
    High.Supports loadForm i (rex :: 0x8a :: am.modrm reg :: am.tail) := by
  intro s _ ip mapped
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have mem := dataAt acc ip mapped
  refine ⟨_,⟨am,_,8,_,_,.r8Rex rex hr reg am hv hx hb,⟨rfl,?_⟩,rfl⟩,unchanged ok⟩
  simp only [List.length_cons] at mem
  rw [Nat.add_comm 3]
  exact mem.perms.1

theorem extendByte (reg : BitVec 3) (am : AddrMode) (enc : ExtendEncoding reg am 1 bs)
    (hv : am.Valid := by decide) (acc : siteAccess i = .data 1 am := by rfl)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) :
    High.Supports extendForm i bs := by
  intro s _ ip mapped
  exact ⟨knownAt (pcAt i),⟨fun _ h => h,reg,am,1,hv,enc,(dataAt acc ip mapped).span⟩,
    unchanged ok⟩

theorem writeDword {len : Nat} {src : Operand 32 ⊕ BitVec 32} (am : AddrMode)
    (enc : Kernel.Proofs.Direct.UserStepBus.StoreEncoding am len bs 32 src)
    (size : bs.length = len := by rfl) (acc : siteAccess i = .data 4 am := by rfl)
    (ok : Enough (needed (pcAt i)) (liveOut i) := by decide) :
    High.Supports storeForm i bs := by
  intro s _ ip mapped
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [size] at mapped
  exact ⟨_,⟨am,len,32,src,enc,⟨rfl,(dataAt acc ip mapped).perms.2⟩,rfl⟩,unchanged ok⟩

theorem compareByte (am : AddrMode) (imm : UInt8)
    (hv : am.Valid := by decide) (hx : am.rexX = 0 := by decide) (hb : am.rexB = 0 := by decide)
    (acc : siteAccess i = .data 1 am := by rfl)
    (ok : Enough 64 (liveOut i) := by decide) :
    High.Supports ReadAlu.Form i (0x80 :: am.modrm 7 :: (am.tail ++ [imm])) := by
  intro s _ ip mapped
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have mem := dataAt acc ip mapped
  refine ⟨(liveOut i).getLsbD,⟨am,_,1,_,.cmp_m8_imm8 am hv hx hb imm,⟨rfl,?_⟩,?_⟩,
    fun _ h => h⟩
  · simp only [List.length_cons,List.length_append,List.length_nil] at mem
    rw [Nat.add_comm 3]
    exact mem.perms.1
  · apply FlagSet.project _ ok
    exact FlagSet.zf rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3350
