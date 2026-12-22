import Harness.Proofs.HighPC3970Spec
import Harness.Proofs.ProcessTransportHighStep
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotReadAluSpec
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotWordSpec
import Harness.Proofs.Service.ElfBytes

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3970
open _root_.Harness.Proofs.ProcessSlotTransport
open Kernel.Proofs.Direct.UserStepBus (LoadForm StoreEncoding)
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Rules : Prop where
  move : RegMove.Replay
  alu : RegAluTransport
  logic : RegLogicTransport
  jump : JumpTransport
  call : SlotTransportFor callForm
  load : LoadTransport
  store : StoreTransport
  load64 : MovLoadTransport
  store64 : MovStoreTransport
  cmp : ReadAlu.Transport

variable {i : Nat} {bs : List UInt8}

private theorem noFlags (none : liveOut i = 0) (known : Nat → Bool) :
    FlagSet (liveOut i) known :=
  none.symm ▸ FlagSet.empty known

private theorem move (enc : RegMove.Bytes bs) (none : liveOut i = 0) :
    High.Supports RegMove.form i bs :=
  fun _ _ _ _ => ⟨knownAt (pcAt i), ⟨enc, rfl⟩, noFlags none _⟩

private theorem arithmetic (enc : RegAlu bs false) (mask : Enough 65 (liveOut i)) :
    High.Supports regAluForm i bs := by
  intro s phys ip mem
  exact ⟨regAluFlags false (knownAt (pcAt i)), ⟨false, enc, fun _ h => h.2⟩,
    FlagSet.project (FlagSet.cfZf rfl rfl) mask⟩

private theorem increment (enc : RegAlu bs true) (none : liveOut i = 0) :
    High.Supports regAluForm i bs :=
  fun _ _ _ _ => ⟨regAluFlags true (knownAt (pcAt i)),
    ⟨true, enc, fun _ h => h.2⟩, noFlags none _⟩

private theorem logical (enc : ∀ s : Slot.CPU,
    RegLogicEncoding (knownAt (pcAt i)) s bs (logicKnown (knownAt (pcAt i))))
    (mask : Enough 65 (liveOut i)) : High.Supports regLogicForm i bs := by
  intro s phys ip mem
  exact ⟨logicKnown (knownAt (pcAt i)), ⟨_, enc s, fun _ h => h⟩,
    FlagSet.project (FlagSet.cfZf rfl rfl) mask⟩

private theorem branch (enc : ∀ s : Slot.CPU, s.RIP = pcAt i →
    JumpEncoding (knownAt (pcAt i)) s bs) (none : liveOut i = 0) :
    High.Supports jumpForm i bs :=
  fun s _ ip _ => ⟨knownAt (pcAt i), ⟨enc s ip, fun _ h => h⟩, noFlags none _⟩

private theorem directCall (disp : BitVec 32) (bytes : bs = encodeCallRel32 disp)
    (target : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling)
    (access : siteAccess i = .push) (none : liveOut i = 0) :
    High.Supports callForm i bs := by
  intro s _ ip mem
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access] at mem
  have op : OperandBytes s (pushAddr s) 8 := mem
  exact ⟨knownAt (pcAt i), ⟨rfl, Or.inl ⟨disp, bytes, by rw [ip]; exact target, ⟨rfl, op.perms.2⟩⟩⟩,
    noFlags none _⟩

private theorem load {am : AddrMode} {len n : Nat} {reg : BitVec 5}
    {update : BitVec n → BitVec 64 → BitVec 64}
    (enc : LoadForm bs am len n reg update) (access : siteAccess i = .data (n / 8) am)
    (size : bs.length = len) (none : liveOut i = 0) : High.Supports loadForm i bs := by
  intro s _ ip mem
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access, size] at mem
  have op : OperandBytes s (am.addr s (offsetBy (pcAt i) len)) (n / 8) := mem
  exact ⟨knownAt (pcAt i), ⟨am, len, n, reg, update, enc,
    ⟨rfl, by rw [ip]; exact op.perms.1⟩, rfl⟩, noFlags none _⟩

private theorem store {am : AddrMode} {len n : Nat} {src : Operand n ⊕ BitVec n}
    (enc : StoreEncoding am len bs n src) (access : siteAccess i = .data (n / 8) am)
    (size : bs.length = len) (none : liveOut i = 0) : High.Supports storeForm i bs := by
  intro s _ ip mem
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access, size] at mem
  have op : OperandBytes s (am.addr s (offsetBy (pcAt i) len)) (n / 8) := mem
  exact ⟨knownAt (pcAt i), ⟨am, len, n, src, enc,
    ⟨rfl, by rw [ip]; exact op.perms.2⟩, rfl⟩, noFlags none _⟩

private theorem load64 (rex : UInt8) (reg : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB) (bytes : bs = rex :: 0x8B :: am.modrm reg :: am.tail)
    (access : siteAccess i = .data 8 am) (size : bs.length = movLoadLen am)
    (none : liveOut i = 0) : High.Supports movLoadForm i bs := by
  intro s _ ip mem
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access, size] at mem
  have op : OperandBytes s (am.addr s (offsetBy (pcAt i) (movLoadLen am))) 8 := mem
  exact ⟨knownAt (pcAt i), ⟨rex, reg, am, hr, hv, hx, hb, bytes,
    ⟨rfl, by rw [ip]; exact op.perms.1⟩, fun _ h => h⟩, noFlags none _⟩

private theorem store64 (rex : UInt8) (reg : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB) (bytes : bs = rex :: 0x89 :: am.modrm reg :: am.tail)
    (access : siteAccess i = .data 8 am) (size : bs.length = 3 + am.tail.length)
    (none : liveOut i = 0) : High.Supports movStoreForm i bs := by
  intro s _ ip mem
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access, size] at mem
  have op : OperandBytes s (am.addr s (offsetBy (pcAt i) (3 + am.tail.length))) 8 := mem
  exact ⟨knownAt (pcAt i), ⟨rex, reg, am, hr, hv, hx, hb, bytes,
    ⟨rfl, by rw [ip]; exact op.perms.2⟩, fun _ h => h⟩, noFlags none _⟩

private theorem compareMem {am : AddrMode} {len n : Nat} {eff : Slot.CPU → X86Proofs.Effect}
    (enc : ∀ s : Slot.CPU, ReadAlu.Encoding s am len n bs (eff s))
    (access : siteAccess i = .data n am) (size : bs.length = len)
    (flags : ∀ s, FlagSet 65 (_root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt i)) (eff s)))
    (mask : Enough 65 (liveOut i)) : High.Supports ReadAlu.Form i bs := by
  intro s _ ip mem
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access, size] at mem
  have op : OperandBytes s (am.addr s (offsetBy (pcAt i) len)) n := mem
  exact ⟨_root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt i)) (eff s),
    ⟨am, len, n, eff s, enc s, ⟨rfl, by rw [ip]; exact op.perms.1⟩, fun _ h => h⟩,
    FlagSet.project (flags s) mask⟩

variable {r : KernelRun} {k t : Nat}

private theorem pc3972 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3972 0x3975 :=
  High.covered (bytes := [0x8d, 0x48, 0x01]) p q.move
    (move (.lea_r32 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3975 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3975 0x3979 :=
  High.covered (bytes := [0x48, 0x8d, 0x04, 0x80]) p q.move
    (move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3979 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3979 0x397c :=
  High.covered (bytes := [0x89, 0x4d, 0xd0]) p q.store
    (store (.mov_m32_r32_low 1 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc397c (p : Horizon r k t) (q : Rules) : SiteRange r t 0x397c 0x3981 :=
  High.covered (bytes := [0x41, 0x3b, 0x4c, 0x84, 0x04]) p q.cmp
    (compareMem (fun _ => .cmp_r32_m32_rex 0x41 (by decide) 1 (.sib 12 (some 0) 2 (.d8 0x4)) (by decide) (by decide) (by decide))
      rfl rfl (fun _ => FlagSet.cfZf rfl rfl) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3981 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3981 0x3987 :=
  High.covered (bytes := [0x0f, 0x83, 0x22, 0x06, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 3 0x622
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3987 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3987 0x398b :=
  High.covered (bytes := [0x49, 0x8d, 0x04, 0x84]) p q.move
    (move (.lea_r64 0x49 (by decide) 0 (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc398b (p : Horizon r k t) (q : Rules) : SiteRange r t 0x398b 0x398f :=
  High.covered (bytes := [0x48, 0x83, 0xc0, 0x04]) p q.alu
    (arithmetic (.add_r64_imm8 0x48 0xc0 0x4 (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc398f (p : Horizon r k t) (q : Rules) : SiteRange r t 0x398f 0x3996 :=
  High.covered (bytes := [0x48, 0x89, 0x85, 0x70, 0xff, 0xff, 0xff]) p q.store64
    (store64 0x48 0 (.base 5 (.d32 0xffffff70)) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3996 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3996 0x3999 :=
  High.covered (bytes := [0x45, 0x31, 0xff]) p q.logic
    (logical (fun _ => .xor_r32_r32_rex 0x45 0xff (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3999 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3999 0x39a0 :=
  High.covered (bytes := [0xc7, 0x45, 0xc8, 0x00, 0x00, 0x00, 0x00]) p q.store
    (store (.mov_m32_imm32 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide) 0x0) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc39a0 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x39a0 0x39a2 :=
  High.covered (bytes := [0x31, 0xc0]) p q.logic
    (logical (fun _ => .xor_r32_r32 0xc0 (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc39a2 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x39a2 0x39a6 :=
  High.covered (bytes := [0x48, 0x89, 0x45, 0xb8]) p q.store64
    (store64 0x48 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc39a6 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x39a6 0x39ad :=
  High.covered (bytes := [0x81, 0x7d, 0xb8, 0x80, 0x00, 0x00, 0x00]) p q.cmp
    (compareMem (fun _ => .cmp_m32_imm32 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide) 0x80)
      rfl rfl (fun _ => FlagSet.cfZf rfl rfl) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc39ad (p : Horizon r k t) (q : Rules) : SiteRange r t 0x39ad 0x39b3 :=
  High.covered (bytes := [0x0f, 0x84, 0xf6, 0x05, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 4 0x5f6
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc39b3 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x39b3 0x39b6 :=
  High.covered (bytes := [0x8b, 0x7d, 0xd0]) p q.load
    (load (.r32Low 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc39b6 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x39b6 0x39bd :=
  High.covered (bytes := [0x48, 0x8d, 0xb5, 0x20, 0xff, 0xff, 0xff]) p q.move
    (move (.lea_r64 0x48 (by decide) 6 (.base 5 (.d32 0xffffff20)) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc39bd (p : Horizon r k t) (q : Rules) : SiteRange r t 0x39bd 0x39c2 :=
  High.covered (bytes := [0xe8, 0x39, 0x0a, 0x00, 0x00]) p q.call
    (directCall 0xa39 rfl (by decide +kernel) rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc39c2 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x39c2 0x39c4 :=
  High.covered (bytes := [0x85, 0xc0]) p q.logic
    (logical (fun _ => .test_r32_r32 0xc0 (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc39c4 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x39c4 0x39ca :=
  High.covered (bytes := [0x0f, 0x84, 0xdf, 0x05, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 4 0x5df
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc39ca (p : Horizon r k t) (q : Rules) : SiteRange r t 0x39ca 0x39cd :=
  High.covered (bytes := [0x41, 0x89, 0xc5]) p q.move
    (move (.mov_r32_r32_rex 0x41 0xc5 (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc39cd (p : Horizon r k t) (q : Rules) : SiteRange r t 0x39cd 0x39d3 :=
  High.covered (bytes := [0x8b, 0x85, 0x20, 0xff, 0xff, 0xff]) p q.load
    (load (.r32Low 0 (.base 5 (.d32 0xffffff20)) (by decide) (by decide) (by decide)) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc39d3 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x39d3 0x39d6 :=
  High.covered (bytes := [0x48, 0x85, 0xc0]) p q.logic
    (logical (fun _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc39d6 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x39d6 0x39d8 :=
  High.covered (bytes := [0x74, 0x32]) p q.jump
    (branch (fun _ ip => .jcc8 4 0x32
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc39d8 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x39d8 0x39dc :=
  High.covered (bytes := [0x48, 0x8d, 0x04, 0x80]) p q.move
    (move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc39dc (p : Horizon r k t) (q : Rules) : SiteRange r t 0x39dc 0x39e1 :=
  High.covered (bytes := [0x41, 0x83, 0x3c, 0x84, 0x03]) p q.cmp
    (compareMem (fun _ => .cmp_m32_imm8_rex 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
      rfl rfl (fun _ => FlagSet.cfZf rfl rfl) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc39e1 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x39e1 0x39e7 :=
  High.covered (bytes := [0x0f, 0x85, 0xc2, 0x05, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 5 0x5c2
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc39e7 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x39e7 0x39ec :=
  High.covered (bytes := [0x41, 0x8b, 0x7c, 0x84, 0x0c]) p q.load
    (load (.r32Rex 0x41 (by decide) 7 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide)) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc39ec (p : Horizon r k t) (q : Rules) : SiteRange r t 0x39ec 0x39f3 :=
  High.covered (bytes := [0x48, 0x8d, 0x05, 0x7d, 0x3d, 0x9e, 0x00]) p q.move
    (move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3d7d) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc39f3 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x39f3 0x39f6 :=
  High.covered (bytes := [0x48, 0x01, 0xc7]) p q.alu
    (arithmetic (.add_r64_r64 0x48 0xc7 (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc39f6 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x39f6 0x39fd :=
  High.covered (bytes := [0x48, 0x8d, 0x35, 0x0f, 0x36, 0x02, 0x00]) p q.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x2360f) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc39fd (p : Horizon r k t) (q : Rules) : SiteRange r t 0x39fd 0x3a02 :=
  High.covered (bytes := [0xe8, 0xde, 0xc6, 0xff, 0xff]) p q.call
    (directCall 0xffffc6de rfl (by decide +kernel) rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a02 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a02 0x3a04 :=
  High.covered (bytes := [0x85, 0xc0]) p q.logic
    (logical (fun _ => .test_r32_r32 0xc0 (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a04 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a04 0x3a0a :=
  High.covered (bytes := [0x0f, 0x85, 0x9f, 0x05, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 5 0x59f
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a0a (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a0a 0x3a10 :=
  High.covered (bytes := [0x8b, 0xbd, 0x34, 0xff, 0xff, 0xff]) p q.load
    (load (.r32Low 7 (.base 5 (.d32 0xffffff34)) (by decide) (by decide) (by decide)) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a10 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a10 0x3a15 :=
  High.covered (bytes := [0xe8, 0xd1, 0x0b, 0x00, 0x00]) p q.call
    (directCall 0xbd1 rfl (by decide +kernel) rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a15 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a15 0x3a17 :=
  High.covered (bytes := [0x85, 0xc0]) p q.logic
    (logical (fun _ => .test_r32_r32 0xc0 (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a17 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a17 0x3a1d :=
  High.covered (bytes := [0x0f, 0x84, 0x8c, 0x05, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 4 0x58c
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a1d (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a1d 0x3a23 :=
  High.covered (bytes := [0x8b, 0x85, 0x44, 0xff, 0xff, 0xff]) p q.load
    (load (.r32Low 0 (.base 5 (.d32 0xffffff44)) (by decide) (by decide) (by decide)) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a23 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a23 0x3a27 :=
  High.covered (bytes := [0x48, 0x8d, 0x04, 0x80]) p q.move
    (move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a27 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a27 0x3a2c :=
  High.covered (bytes := [0x41, 0x83, 0x3c, 0x84, 0x03]) p q.cmp
    (compareMem (fun _ => .cmp_m32_imm8_rex 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
      rfl rfl (fun _ => FlagSet.cfZf rfl rfl) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a2c (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a2c 0x3a32 :=
  High.covered (bytes := [0x0f, 0x85, 0x77, 0x05, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 5 0x577
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a32 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a32 0x3a35 :=
  High.covered (bytes := [0x45, 0x89, 0xee]) p q.move
    (move (.mov_r32_r32_rex 0x45 0xee (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a35 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a35 0x3a3c :=
  High.covered (bytes := [0x41, 0x81, 0xe6, 0xde, 0xfd, 0xff, 0xff]) p q.logic
    (logical (fun _ => .and_r32_imm32_rex 0x41 0xe6 0xfffffdde (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a3c (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a3c 0x3a41 :=
  High.covered (bytes := [0x41, 0x8b, 0x7c, 0x84, 0x0c]) p q.load
    (load (.r32Rex 0x41 (by decide) 7 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide)) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a41 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a41 0x3a48 :=
  High.covered (bytes := [0x48, 0x8d, 0x05, 0x28, 0x3d, 0x9e, 0x00]) p q.move
    (move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3d28) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a48 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a48 0x3a4b :=
  High.covered (bytes := [0x48, 0x01, 0xc7]) p q.alu
    (arithmetic (.add_r64_r64 0x48 0xc7 (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a4b (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a4b 0x3a52 :=
  High.covered (bytes := [0x48, 0x8d, 0x35, 0x26, 0x3d, 0x02, 0x00]) p q.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x23d26) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a52 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a52 0x3a57 :=
  High.covered (bytes := [0xe8, 0x89, 0xc6, 0xff, 0xff]) p q.call
    (directCall 0xffffc689 rfl (by decide +kernel) rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a57 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a57 0x3a59 :=
  High.covered (bytes := [0x85, 0xc0]) p q.logic
    (logical (fun _ => .test_r32_r32 0xc0 (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a59 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a59 0x3a5f :=
  High.covered (bytes := [0x0f, 0x84, 0xc7, 0x00, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 4 0xc7
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a5f (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a5f 0x3a65 :=
  High.covered (bytes := [0x8b, 0x85, 0x44, 0xff, 0xff, 0xff]) p q.load
    (load (.r32Low 0 (.base 5 (.d32 0xffffff44)) (by decide) (by decide) (by decide)) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a65 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a65 0x3a69 :=
  High.covered (bytes := [0x48, 0x8d, 0x04, 0x80]) p q.move
    (move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a69 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a69 0x3a6e :=
  High.covered (bytes := [0x41, 0x83, 0x3c, 0x84, 0x03]) p q.cmp
    (compareMem (fun _ => .cmp_m32_imm8_rex 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
      rfl rfl (fun _ => FlagSet.cfZf rfl rfl) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a6e (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a6e 0x3a74 :=
  High.covered (bytes := [0x0f, 0x85, 0x35, 0x05, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 5 0x535
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a74 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a74 0x3a79 :=
  High.covered (bytes := [0x41, 0x8b, 0x7c, 0x84, 0x0c]) p q.load
    (load (.r32Rex 0x41 (by decide) 7 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide)) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a79 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a79 0x3a80 :=
  High.covered (bytes := [0x48, 0x8d, 0x05, 0xf0, 0x3c, 0x9e, 0x00]) p q.move
    (move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3cf0) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a80 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a80 0x3a83 :=
  High.covered (bytes := [0x48, 0x01, 0xc7]) p q.alu
    (arithmetic (.add_r64_r64 0x48 0xc7 (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a83 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a83 0x3a8a :=
  High.covered (bytes := [0x48, 0x8d, 0x35, 0xa5, 0x3a, 0x02, 0x00]) p q.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x23aa5) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a8a (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a8a 0x3a8f :=
  High.covered (bytes := [0xe8, 0x51, 0xc6, 0xff, 0xff]) p q.call
    (directCall 0xffffc651 rfl (by decide +kernel) rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a8f (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a8f 0x3a91 :=
  High.covered (bytes := [0x85, 0xc0]) p q.logic
    (logical (fun _ => .test_r32_r32 0xc0 (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a91 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a91 0x3a97 :=
  High.covered (bytes := [0x0f, 0x84, 0xfa, 0x02, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 4 0x2fa
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a97 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a97 0x3a9d :=
  High.covered (bytes := [0x8b, 0x85, 0x44, 0xff, 0xff, 0xff]) p q.load
    (load (.r32Low 0 (.base 5 (.d32 0xffffff44)) (by decide) (by decide) (by decide)) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3a9d (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3a9d 0x3aa1 :=
  High.covered (bytes := [0x48, 0x8d, 0x04, 0x80]) p q.move
    (move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3aa1 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3aa1 0x3aa6 :=
  High.covered (bytes := [0x41, 0x83, 0x3c, 0x84, 0x03]) p q.cmp
    (compareMem (fun _ => .cmp_m32_imm8_rex 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
      rfl rfl (fun _ => FlagSet.cfZf rfl rfl) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3aa6 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3aa6 0x3aac :=
  High.covered (bytes := [0x0f, 0x85, 0xfd, 0x04, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 5 0x4fd
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3aac (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3aac 0x3ab1 :=
  High.covered (bytes := [0x41, 0x8b, 0x7c, 0x84, 0x0c]) p q.load
    (load (.r32Rex 0x41 (by decide) 7 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide)) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3ab1 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3ab1 0x3ab8 :=
  High.covered (bytes := [0x48, 0x8d, 0x05, 0xb8, 0x3c, 0x9e, 0x00]) p q.move
    (move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3cb8) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3ab8 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3ab8 0x3abb :=
  High.covered (bytes := [0x48, 0x01, 0xc7]) p q.alu
    (arithmetic (.add_r64_r64 0x48 0xc7 (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3abb (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3abb 0x3ac2 :=
  High.covered (bytes := [0x48, 0x8d, 0x35, 0xd0, 0x38, 0x02, 0x00]) p q.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x238d0) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3ac2 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3ac2 0x3ac7 :=
  High.covered (bytes := [0xe8, 0x19, 0xc6, 0xff, 0xff]) p q.call
    (directCall 0xffffc619 rfl (by decide +kernel) rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3ac7 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3ac7 0x3ace :=
  High.covered (bytes := [0x41, 0x81, 0xe5, 0xde, 0xc5, 0xff, 0xff]) p q.logic
    (logical (fun _ => .and_r32_imm32_rex 0x41 0xe5 0xffffc5de (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3ace (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3ace 0x3ad1 :=
  High.covered (bytes := [0x41, 0x09, 0xc5]) p q.logic
    (logical (fun _ => .or_r32_r32_rex 0x41 0xc5 (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3ad1 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3ad1 0x3ad7 :=
  High.covered (bytes := [0x0f, 0x85, 0xd2, 0x04, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 5 0x4d2
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3ad7 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3ad7 0x3add :=
  High.covered (bytes := [0x8b, 0xbd, 0x50, 0xff, 0xff, 0xff]) p q.load
    (load (.r32Low 7 (.base 5 (.d32 0xffffff50)) (by decide) (by decide) (by decide)) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3add (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3add 0x3ae4 :=
  High.covered (bytes := [0x48, 0x8d, 0x35, 0xa2, 0x3c, 0x02, 0x00]) p q.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x23ca2) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3ae4 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3ae4 0x3ae6 :=
  High.covered (bytes := [0x31, 0xd2]) p q.logic
    (logical (fun _ => .xor_r32_r32 0xd2 (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3ae6 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3ae6 0x3aeb :=
  High.covered (bytes := [0xe8, 0x41, 0x0c, 0x00, 0x00]) p q.call
    (directCall 0xc41 rfl (by decide +kernel) rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3aeb (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3aeb 0x3aed :=
  High.covered (bytes := [0x85, 0xc0]) p q.logic
    (logical (fun _ => .test_r32_r32 0xc0 (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3aed (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3aed 0x3af3 :=
  High.covered (bytes := [0x0f, 0x84, 0xb6, 0x04, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 4 0x4b6
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3af3 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3af3 0x3af9 :=
  High.covered (bytes := [0x8b, 0xbd, 0x4c, 0xff, 0xff, 0xff]) p q.load
    (load (.r32Low 7 (.base 5 (.d32 0xffffff4c)) (by decide) (by decide) (by decide)) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3af9 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3af9 0x3b00 :=
  High.covered (bytes := [0x48, 0x8d, 0x35, 0x8f, 0x3d, 0x02, 0x00]) p q.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x23d8f) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b00 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b00 0x3b02 :=
  High.covered (bytes := [0x31, 0xd2]) p q.logic
    (logical (fun _ => .xor_r32_r32 0xd2 (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b02 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b02 0x3b07 :=
  High.covered (bytes := [0xe8, 0x25, 0x0c, 0x00, 0x00]) p q.call
    (directCall 0xc25 rfl (by decide +kernel) rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b07 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b07 0x3b09 :=
  High.covered (bytes := [0x85, 0xc0]) p q.logic
    (logical (fun _ => .test_r32_r32 0xc0 (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b09 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b09 0x3b0f :=
  High.covered (bytes := [0x0f, 0x84, 0x9a, 0x04, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 4 0x49a
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b0f (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b0f 0x3b15 :=
  High.covered (bytes := [0x8b, 0xbd, 0x54, 0xff, 0xff, 0xff]) p q.load
    (load (.r32Low 7 (.base 5 (.d32 0xffffff54)) (by decide) (by decide) (by decide)) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b15 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b15 0x3b1a :=
  High.covered (bytes := [0xbe, 0x00, 0x00, 0x10, 0x00]) p q.move
    (move (.mov_r32_imm32 0xbe (by decide) 0x100000) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b1a (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b1a 0x3b1c :=
  High.covered (bytes := [0x31, 0xd2]) p q.logic
    (logical (fun _ => .xor_r32_r32 0xd2 (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b1c (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b1c 0x3b21 :=
  High.covered (bytes := [0xe8, 0xbd, 0x0b, 0x00, 0x00]) p q.call
    (directCall 0xbbd rfl (by decide +kernel) rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b21 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b21 0x3b26 :=
  High.covered (bytes := [0xe9, 0x10, 0x03, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jmp32 0x310 (by rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b26 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b26 0x3b2d :=
  High.covered (bytes := [0x41, 0x81, 0xfe, 0x00, 0xc0, 0x01, 0x00]) p q.alu
    (arithmetic (.cmp_r32_imm32_rex 0x41 0xfe 0x1c000 (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b2d (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b2d 0x3b33 :=
  High.covered (bytes := [0x0f, 0x85, 0x76, 0x04, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 5 0x476
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b33 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b33 0x3b39 :=
  High.covered (bytes := [0x8b, 0x85, 0x58, 0xff, 0xff, 0xff]) p q.load
    (load (.r32Low 0 (.base 5 (.d32 0xffffff58)) (by decide) (by decide) (by decide)) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b39 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b39 0x3b3d :=
  High.covered (bytes := [0x48, 0x89, 0x45, 0x80]) p q.store64
    (store64 0x48 0 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b3d (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b3d 0x3b41 :=
  High.covered (bytes := [0x4c, 0x8d, 0x34, 0x80]) p q.move
    (move (.lea_r64 0x4c (by decide) 6 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b41 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b41 0x3b46 :=
  High.covered (bytes := [0x43, 0x83, 0x3c, 0xb4, 0x03]) p q.cmp
    (compareMem (fun _ => .cmp_m32_imm8_rex 0x43 (by decide) (.sib 12 (some 14) 2 .none) (by decide) (by decide) (by decide) 0x3)
      rfl rfl (fun _ => FlagSet.cfZf rfl rfl) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b46 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b46 0x3b4c :=
  High.covered (bytes := [0x0f, 0x85, 0x5d, 0x04, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 5 0x45d
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b4c (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b4c 0x3b51 :=
  High.covered (bytes := [0x43, 0x8b, 0x7c, 0xb4, 0x0c]) p q.load
    (load (.r32Rex 0x43 (by decide) 7 (.sib 12 (some 14) 2 (.d8 0xc)) (by decide) (by decide) (by decide)) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b51 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b51 0x3b58 :=
  High.covered (bytes := [0x48, 0x8d, 0x05, 0x18, 0x3c, 0x9e, 0x00]) p q.move
    (move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3c18) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b58 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b58 0x3b5c :=
  High.covered (bytes := [0x80, 0x3c, 0x07, 0x00]) p q.cmp
    (compareMem (fun _ => .cmp_m8_imm8 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
      rfl rfl (fun _ => FlagSet.cfZf rfl rfl) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b5c (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b5c 0x3b62 :=
  High.covered (bytes := [0x0f, 0x84, 0x47, 0x04, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 4 0x447
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b62 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b62 0x3b69 :=
  High.covered (bytes := [0x44, 0x8b, 0xad, 0x5c, 0xff, 0xff, 0xff]) p q.load
    (load (.r32Rex 0x44 (by decide) 5 (.base 5 (.d32 0xffffff5c)) (by decide) (by decide) (by decide)) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b69 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b69 0x3b6f :=
  High.covered (bytes := [0x8b, 0x85, 0x60, 0xff, 0xff, 0xff]) p q.load
    (load (.r32Low 0 (.base 5 (.d32 0xffffff60)) (by decide) (by decide) (by decide)) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b6f (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b6f 0x3b76 :=
  High.covered (bytes := [0x48, 0x89, 0x85, 0x78, 0xff, 0xff, 0xff]) p q.store64
    (store64 0x48 0 (.base 5 (.d32 0xffffff78)) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b76 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b76 0x3b7d :=
  High.covered (bytes := [0x48, 0x8d, 0x05, 0xf3, 0x3b, 0x9e, 0x00]) p q.move
    (move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3bf3) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b7d (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b7d 0x3b80 :=
  High.covered (bytes := [0x48, 0x01, 0xc7]) p q.alu
    (arithmetic (.add_r64_r64 0x48 0xc7 (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b80 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b80 0x3b85 :=
  High.covered (bytes := [0xe8, 0x43, 0xc5, 0xff, 0xff]) p q.call
    (directCall 0xffffc543 rfl (by decide +kernel) rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b85 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b85 0x3b89 :=
  High.covered (bytes := [0x48, 0x83, 0xf8, 0x40]) p q.alu
    (arithmetic (.cmp_r64_imm8 0x48 0xf8 0x40 (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b89 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b89 0x3b8f :=
  High.covered (bytes := [0x0f, 0x87, 0x1a, 0x04, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 7 0x41a
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b8f (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b8f 0x3b96 :=
  High.covered (bytes := [0x48, 0x8b, 0x85, 0x78, 0xff, 0xff, 0xff]) p q.load64
    (load64 0x48 0 (.base 5 (.d32 0xffffff78)) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b96 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b96 0x3b9a :=
  High.covered (bytes := [0x48, 0x8d, 0x04, 0x80]) p q.move
    (move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b9a (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b9a 0x3b9f :=
  High.covered (bytes := [0x41, 0x83, 0x3c, 0x84, 0x03]) p q.cmp
    (compareMem (fun _ => .cmp_m32_imm8_rex 0x41 (by decide) (.sib 12 (some 0) 2 .none) (by decide) (by decide) (by decide) 0x3)
      rfl rfl (fun _ => FlagSet.cfZf rfl rfl) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3b9f (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3b9f 0x3ba5 :=
  High.covered (bytes := [0x0f, 0x85, 0x04, 0x04, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 5 0x404
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3ba5 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3ba5 0x3baa :=
  High.covered (bytes := [0x41, 0x8b, 0x7c, 0x84, 0x0c]) p q.load
    (load (.r32Rex 0x41 (by decide) 7 (.sib 12 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide)) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3baa (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3baa 0x3bb1 :=
  High.covered (bytes := [0x48, 0x8d, 0x05, 0xbf, 0x3b, 0x9e, 0x00]) p q.move
    (move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3bbf) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3bb1 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3bb1 0x3bb5 :=
  High.covered (bytes := [0x80, 0x3c, 0x07, 0x00]) p q.cmp
    (compareMem (fun _ => .cmp_m8_imm8 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
      rfl rfl (fun _ => FlagSet.cfZf rfl rfl) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3bb5 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3bb5 0x3bbb :=
  High.covered (bytes := [0x0f, 0x84, 0xee, 0x03, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 4 0x3ee
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3bbb (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3bbb 0x3bc2 :=
  High.covered (bytes := [0x48, 0x8d, 0x05, 0xae, 0x3b, 0x9e, 0x00]) p q.move
    (move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3bae) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3bc2 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3bc2 0x3bc5 :=
  High.covered (bytes := [0x48, 0x01, 0xc7]) p q.alu
    (arithmetic (.add_r64_r64 0x48 0xc7 (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3bc5 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3bc5 0x3bca :=
  High.covered (bytes := [0xe8, 0xfe, 0xc4, 0xff, 0xff]) p q.call
    (directCall 0xffffc4fe rfl (by decide +kernel) rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3bca (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3bca 0x3bd0 :=
  High.covered (bytes := [0x48, 0x3d, 0x00, 0x00, 0x01, 0x00]) p q.alu
    (arithmetic (.cmp_rax_imm32 0x48 0x10000 (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3bd0 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3bd0 0x3bd6 :=
  High.covered (bytes := [0x0f, 0x87, 0xd3, 0x03, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 7 0x3d3
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3bd6 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3bd6 0x3bda :=
  High.covered (bytes := [0x4b, 0x8d, 0x04, 0xb4]) p q.move
    (move (.lea_r64 0x4b (by decide) 0 (.sib 12 (some 14) 2 .none) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3bda (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3bda 0x3bde :=
  High.covered (bytes := [0x48, 0x83, 0xc0, 0x0c]) p q.alu
    (arithmetic (.add_r64_imm8 0x48 0xc0 0xc (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3bde (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3bde 0x3be0 :=
  High.covered (bytes := [0x8b, 0x08]) p q.load
    (load (.r32Low 1 (.base 0 .none) (by decide) (by decide) (by decide)) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3be0 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3be0 0x3be7 :=
  High.covered (bytes := [0x48, 0x8d, 0x05, 0x89, 0x3b, 0x9e, 0x00]) p q.move
    (move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3b89) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3be7 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3be7 0x3bea :=
  High.covered (bytes := [0x8a, 0x04, 0x01]) p q.load
    (load (.r8 0 (.sib 1 (some 0) 0 .none) (by decide) (by decide) (by decide)) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3bea (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3bea 0x3bec :=
  High.covered (bytes := [0x84, 0xc0]) p q.logic
    (logical (fun _ => .test_r8_r8 0xc0 (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3bec (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3bec 0x3bee :=
  High.covered (bytes := [0x74, 0x3b]) p q.jump
    (branch (fun _ ip => .jcc8 4 0x3b
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3bee (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3bee 0x3bf5 :=
  High.covered (bytes := [0x48, 0x8d, 0x15, 0x7b, 0x3b, 0x9e, 0x00]) p q.move
    (move (.lea_r64 0x48 (by decide) 2 (.rip 0x9e3b7b) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3bf5 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3bf5 0x3bf8 :=
  High.covered (bytes := [0x48, 0x01, 0xd1]) p q.alu
    (arithmetic (.add_r64_r64 0x48 0xd1 (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3bf8 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3bf8 0x3bfb :=
  High.covered (bytes := [0x48, 0xff, 0xc1]) p q.alu
    (increment (.inc_r64 0x48 0xc1 (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3bfb (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3bfb 0x3bfe :=
  High.covered (bytes := [0x8d, 0x50, 0xc6]) p q.move
    (move (.lea_r32 2 (.base 0 (.d8 0xc6)) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3bfe (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3bfe 0x3c01 :=
  High.covered (bytes := [0x80, 0xfa, 0xf5]) p q.alu
    (arithmetic (.cmp_r8_imm8 0xfa 0xf5 (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c01 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c01 0x3c03 :=
  High.covered (bytes := [0x77, 0x1d]) p q.jump
    (branch (fun _ ip => .jcc8 7 0x1d
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c03 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c03 0x3c05 :=
  High.covered (bytes := [0x89, 0xc2]) p q.move
    (move (.mov_r32_r32 0xc2 (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c05 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c05 0x3c08 :=
  High.covered (bytes := [0x80, 0xe2, 0xdf]) p q.logic
    (logical (fun _ => .and_r8_imm8 0xe2 0xdf (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c08 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c08 0x3c0b :=
  High.covered (bytes := [0x80, 0xc2, 0xa5]) p q.alu
    (arithmetic (.add_r8_imm8 0xc2 0xa5 (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c0b (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c0b 0x3c0e :=
  High.covered (bytes := [0x80, 0xfa, 0xe5]) p q.alu
    (arithmetic (.cmp_r8_imm8 0xfa 0xe5 (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c0e (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c0e 0x3c10 :=
  High.covered (bytes := [0x77, 0x10]) p q.jump
    (branch (fun _ ip => .jcc8 7 0x10
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c10 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c10 0x3c12 :=
  High.covered (bytes := [0x3c, 0x5f]) p q.alu
    (arithmetic (.cmp_al_imm8 0x5f) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c12 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c12 0x3c14 :=
  High.covered (bytes := [0x74, 0x0c]) p q.jump
    (branch (fun _ ip => .jcc8 4 0xc
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c14 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c14 0x3c17 :=
  High.covered (bytes := [0x0f, 0xb6, 0xc0]) p q.move
    (move (.movzx_r32_r8 0xc0 (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c17 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c17 0x3c1a :=
  High.covered (bytes := [0x83, 0xf8, 0x2d]) p q.alu
    (arithmetic (.cmp_r32_imm8 0xf8 0x2d (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c1a (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c1a 0x3c20 :=
  High.covered (bytes := [0x0f, 0x85, 0x89, 0x03, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 5 0x389
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c20 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c20 0x3c22 :=
  High.covered (bytes := [0x8a, 0x01]) p q.load
    (load (.r8 0 (.base 1 .none) (by decide) (by decide) (by decide)) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c22 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c22 0x3c25 :=
  High.covered (bytes := [0x48, 0xff, 0xc1]) p q.alu
    (increment (.inc_r64 0x48 0xc1 (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c25 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c25 0x3c27 :=
  High.covered (bytes := [0x84, 0xc0]) p q.logic
    (logical (fun _ => .test_r8_r8 0xc0 (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c27 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c27 0x3c29 :=
  High.covered (bytes := [0x75, 0xd2]) p q.jump
    (branch (fun _ ip => .jcc8 5 0xd2
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c29 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c29 0x3c2d :=
  High.covered (bytes := [0x48, 0x8b, 0x7d, 0x80]) p q.load64
    (load64 0x48 7 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c2d (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c2d 0x3c32 :=
  High.covered (bytes := [0xe8, 0xb4, 0x09, 0x00, 0x00]) p q.call
    (directCall 0x9b4 rfl (by decide +kernel) rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c32 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c32 0x3c34 :=
  High.covered (bytes := [0x85, 0xc0]) p q.logic
    (logical (fun _ => .test_r32_r32 0xc0 (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c34 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c34 0x3c3a :=
  High.covered (bytes := [0x0f, 0x84, 0x6f, 0x03, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 4 0x36f
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c3a (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c3a 0x3c42 :=
  High.covered (bytes := [0x4e, 0x8d, 0x34, 0xad, 0x00, 0x00, 0x00, 0x00]) p q.move
    (move (.lea_r64 0x4e (by decide) 6 (.abs (some 13) 2 0x0) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c42 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c42 0x3c45 :=
  High.covered (bytes := [0x4d, 0x01, 0xee]) p q.alu
    (arithmetic (.add_r64_r64 0x4d 0xee (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c45 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c45 0x3c4a :=
  High.covered (bytes := [0x43, 0x83, 0x3c, 0xb4, 0x03]) p q.cmp
    (compareMem (fun _ => .cmp_m32_imm8_rex 0x43 (by decide) (.sib 12 (some 14) 2 .none) (by decide) (by decide) (by decide) 0x3)
      rfl rfl (fun _ => FlagSet.cfZf rfl rfl) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c4a (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c4a 0x3c50 :=
  High.covered (bytes := [0x0f, 0x85, 0x59, 0x03, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 5 0x359
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c50 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c50 0x3c55 :=
  High.covered (bytes := [0x43, 0x8b, 0x7c, 0xb4, 0x0c]) p q.load
    (load (.r32Rex 0x43 (by decide) 7 (.sib 12 (some 14) 2 (.d8 0xc)) (by decide) (by decide) (by decide)) rfl rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c55 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c55 0x3c5c :=
  High.covered (bytes := [0x48, 0x8d, 0x05, 0x14, 0x3b, 0x9e, 0x00]) p q.move
    (move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e3b14) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c5c (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c5c 0x3c5f :=
  High.covered (bytes := [0x48, 0x01, 0xc7]) p q.alu
    (arithmetic (.add_r64_r64 0x48 0xc7 (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c5f (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c5f 0x3c66 :=
  High.covered (bytes := [0x48, 0x8d, 0x35, 0x5c, 0x38, 0x02, 0x00]) p q.move
    (move (.lea_r64 0x48 (by decide) 6 (.rip 0x2385c) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c66 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c66 0x3c6b :=
  High.covered (bytes := [0xe8, 0x75, 0xc4, 0xff, 0xff]) p q.call
    (directCall 0xffffc475 rfl (by decide +kernel) rfl rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c6b (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c6b 0x3c6d :=
  High.covered (bytes := [0x85, 0xc0]) p q.logic
    (logical (fun _ => .test_r32_r32 0xc0 (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c6d (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c6d 0x3c73 :=
  High.covered (bytes := [0x0f, 0x84, 0x87, 0x01, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 4 0x187
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c73 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c73 0x3c77 :=
  High.covered (bytes := [0x4f, 0x8d, 0x2c, 0xb4]) p q.move
    (move (.lea_r64 0x4f (by decide) 5 (.sib 12 (some 14) 2 .none) (by decide) (by decide) (by decide)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c77 (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c77 0x3c7c :=
  High.covered (bytes := [0x41, 0x83, 0x7d, 0x00, 0x03]) p q.cmp
    (compareMem (fun _ => .cmp_m32_imm8_rex 0x41 (by decide) (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide) 0x3)
      rfl rfl (fun _ => FlagSet.cfZf rfl rfl) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

private theorem pc3c7c (p : Horizon r k t) (q : Rules) : SiteRange r t 0x3c7c 0x3c80 :=
  High.covered (bytes := [0x0f, 0x85, 0x27, 0x03, 0x00, 0x00]) p q.jump
    (branch (fun _ ip => .jcc32 5 0x327
      (by unfold KnownCondition; decide +kernel) (by intro _; rw [ip]; decide +kernel)) rfl)
    (sectionAt (by decide +kernel)) rfl (by decide +kernel)

theorem sitesOfRules (q : Rules) : Sites := by
  intro r k t p _
  exact (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.empty (a := 0x3970) (b := 0x3972) (by decide +kernel))
                (pc3972 p q))
              (SiteRange.join (pc3975 p q)
                (SiteRange.join (pc3979 p q)
                  (pc397c p q))))
            (SiteRange.join (SiteRange.join (pc3981 p q)
                (pc3987 p q))
              (SiteRange.join (pc398b p q)
                (SiteRange.join (pc398f p q)
                  (pc3996 p q)))))
          (SiteRange.join (SiteRange.join (SiteRange.join (pc3999 p q)
                (pc39a0 p q))
              (SiteRange.join (pc39a2 p q)
                (SiteRange.join (pc39a6 p q)
                  (pc39ad p q))))
            (SiteRange.join (SiteRange.join (pc39b3 p q)
                (SiteRange.join (pc39b6 p q)
                  (pc39bd p q)))
              (SiteRange.join (pc39c2 p q)
                (SiteRange.join (pc39c4 p q)
                  (pc39ca p q))))))
        (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (pc39cd p q)
                (pc39d3 p q))
              (SiteRange.join (pc39d6 p q)
                (SiteRange.join (pc39d8 p q)
                  (pc39dc p q))))
            (SiteRange.join (SiteRange.join (pc39e1 p q)
                (pc39e7 p q))
              (SiteRange.join (pc39ec p q)
                (SiteRange.join (pc39f3 p q)
                  (pc39f6 p q)))))
          (SiteRange.join (SiteRange.join (SiteRange.join (pc39fd p q)
                (pc3a02 p q))
              (SiteRange.join (pc3a04 p q)
                (SiteRange.join (pc3a0a p q)
                  (pc3a10 p q))))
            (SiteRange.join (SiteRange.join (pc3a15 p q)
                (SiteRange.join (pc3a17 p q)
                  (pc3a1d p q)))
              (SiteRange.join (pc3a23 p q)
                (SiteRange.join (pc3a27 p q)
                  (pc3a2c p q)))))))
      (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (pc3a32 p q)
                (pc3a35 p q))
              (SiteRange.join (pc3a3c p q)
                (SiteRange.join (pc3a41 p q)
                  (pc3a48 p q))))
            (SiteRange.join (SiteRange.join (pc3a4b p q)
                (pc3a52 p q))
              (SiteRange.join (pc3a57 p q)
                (SiteRange.join (pc3a59 p q)
                  (pc3a5f p q)))))
          (SiteRange.join (SiteRange.join (SiteRange.join (pc3a65 p q)
                (pc3a69 p q))
              (SiteRange.join (pc3a6e p q)
                (SiteRange.join (pc3a74 p q)
                  (pc3a79 p q))))
            (SiteRange.join (SiteRange.join (pc3a80 p q)
                (SiteRange.join (pc3a83 p q)
                  (pc3a8a p q)))
              (SiteRange.join (pc3a8f p q)
                (SiteRange.join (pc3a91 p q)
                  (pc3a97 p q))))))
        (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (pc3a9d p q)
                (pc3aa1 p q))
              (SiteRange.join (pc3aa6 p q)
                (SiteRange.join (pc3aac p q)
                  (pc3ab1 p q))))
            (SiteRange.join (SiteRange.join (pc3ab8 p q)
                (pc3abb p q))
              (SiteRange.join (pc3ac2 p q)
                (SiteRange.join (pc3ac7 p q)
                  (pc3ace p q)))))
          (SiteRange.join (SiteRange.join (SiteRange.join (pc3ad1 p q)
                (pc3ad7 p q))
              (SiteRange.join (pc3add p q)
                (SiteRange.join (pc3ae4 p q)
                  (pc3ae6 p q))))
            (SiteRange.join (SiteRange.join (pc3aeb p q)
                (SiteRange.join (pc3aed p q)
                  (pc3af3 p q)))
              (SiteRange.join (pc3af9 p q)
                (SiteRange.join (pc3b00 p q)
                  (pc3b02 p q))))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (pc3b07 p q)
                (pc3b09 p q))
              (SiteRange.join (pc3b0f p q)
                (SiteRange.join (pc3b15 p q)
                  (pc3b1a p q))))
            (SiteRange.join (SiteRange.join (pc3b1c p q)
                (pc3b21 p q))
              (SiteRange.join (pc3b26 p q)
                (SiteRange.join (pc3b2d p q)
                  (pc3b33 p q)))))
          (SiteRange.join (SiteRange.join (SiteRange.join (pc3b39 p q)
                (pc3b3d p q))
              (SiteRange.join (pc3b41 p q)
                (SiteRange.join (pc3b46 p q)
                  (pc3b4c p q))))
            (SiteRange.join (SiteRange.join (pc3b51 p q)
                (SiteRange.join (pc3b58 p q)
                  (pc3b5c p q)))
              (SiteRange.join (pc3b62 p q)
                (SiteRange.join (pc3b69 p q)
                  (pc3b6f p q))))))
        (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (pc3b76 p q)
                (pc3b7d p q))
              (SiteRange.join (pc3b80 p q)
                (SiteRange.join (pc3b85 p q)
                  (pc3b89 p q))))
            (SiteRange.join (SiteRange.join (pc3b8f p q)
                (pc3b96 p q))
              (SiteRange.join (pc3b9a p q)
                (SiteRange.join (pc3b9f p q)
                  (pc3ba5 p q)))))
          (SiteRange.join (SiteRange.join (SiteRange.join (pc3baa p q)
                (pc3bb1 p q))
              (SiteRange.join (pc3bb5 p q)
                (SiteRange.join (pc3bbb p q)
                  (pc3bc2 p q))))
            (SiteRange.join (SiteRange.join (pc3bc5 p q)
                (SiteRange.join (pc3bca p q)
                  (pc3bd0 p q)))
              (SiteRange.join (pc3bd6 p q)
                (SiteRange.join (pc3bda p q)
                  (pc3bde p q)))))))
      (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (pc3be0 p q)
                (pc3be7 p q))
              (SiteRange.join (pc3bea p q)
                (SiteRange.join (pc3bec p q)
                  (pc3bee p q))))
            (SiteRange.join (SiteRange.join (pc3bf5 p q)
                (pc3bf8 p q))
              (SiteRange.join (pc3bfb p q)
                (SiteRange.join (pc3bfe p q)
                  (pc3c01 p q)))))
          (SiteRange.join (SiteRange.join (SiteRange.join (pc3c03 p q)
                (pc3c05 p q))
              (SiteRange.join (pc3c08 p q)
                (SiteRange.join (pc3c0b p q)
                  (pc3c0e p q))))
            (SiteRange.join (SiteRange.join (pc3c10 p q)
                (SiteRange.join (pc3c12 p q)
                  (pc3c14 p q)))
              (SiteRange.join (pc3c17 p q)
                (SiteRange.join (pc3c1a p q)
                  (pc3c20 p q))))))
        (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (pc3c22 p q)
                (pc3c25 p q))
              (SiteRange.join (pc3c27 p q)
                (SiteRange.join (pc3c29 p q)
                  (pc3c2d p q))))
            (SiteRange.join (SiteRange.join (pc3c32 p q)
                (pc3c34 p q))
              (SiteRange.join (pc3c3a p q)
                (SiteRange.join (pc3c42 p q)
                  (pc3c45 p q)))))
          (SiteRange.join (SiteRange.join (SiteRange.join (pc3c4a p q)
                (pc3c50 p q))
              (SiteRange.join (pc3c55 p q)
                (SiteRange.join (pc3c5c p q)
                  (pc3c5f p q))))
            (SiteRange.join (SiteRange.join (pc3c66 p q)
                (SiteRange.join (pc3c6b p q)
                  (pc3c6d p q)))
              (SiteRange.join (pc3c73 p q)
                (SiteRange.join (pc3c77 p q)
                  (pc3c7c p q)))))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3970
