import Harness.Proofs.HighPC4490Range
import Harness.Proofs.ProcessTransportHighStep
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotWordSpec
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotReadAluSpec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4490
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

open Kernel.Proofs.Direct.UserStepBus (LoadForm StoreEncoding)

private theorem wordAt (p : Horizon r k t) (rule : MovLoadTransport)
    (i : Nat) (rex : UInt8) (reg : BitVec 3) (am : AddrMode)
    (prefixOk : RexWPrefix rex.toBitVec := by decide)
    (valid : am.Valid := by decide)
    (hx : rexX rex.toBitVec = am.rexX := by decide)
    (hb : rexB rex.toBitVec = am.rexB := by decide)
    (access : siteAccess i = .data 8 am := by rfl)
    (size : (rex :: 0x8b :: am.modrm reg :: am.tail).length = movLoadLen am := by rfl)
    (live : Enough (needed (pcAt i)) (liveOut i) := by decide)
    (pin : Slice image i (rex :: 0x8b :: am.modrm reg :: am.tail) :=
      by exact sectionAt (by decide +kernel))
    (len : siteLength i = (rex :: 0x8b :: am.modrm reg :: am.tail).length := by rfl) :
    ExecutesSite r t i := by
  refine High.executes p rule ?_ pin len
  intro s _ ip operand
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access, size] at operand
  refine ⟨knownAt (pcAt i), ⟨rex, reg, am, prefixOk, valid, hx, hb, rfl,
    ⟨rfl, ?_⟩, fun _ h => h⟩, fun _ h => live.bit h⟩
  rw [ip]
  have bytes : OperandBytes s (am.addr s (offsetBy (pcAt i) (movLoadLen am))) 8 := operand
  exact bytes.perms.1

theorem wordSites (p : Horizon r k t) (rule : MovLoadTransport) : Checked r t wordStarts := by
  simp only [wordStarts, Checked]
  exact ⟨
    wordAt p rule 0x44c4 0x48 0 (.base 5 (.d8 0xc0)),
    wordAt p rule 0x453f 0x4c 5 (.base 5 (.d8 0xb8)),
    wordAt p rule 0x4548 0x4c 4 (.base 5 (.d8 0xd0)),
    wordAt p rule 0x4561 0x48 0 (.base 5 (.d8 0xc0)),
    wordAt p rule 0x456e 0x4c 4 (.base 5 (.d8 0xd0)),
    wordAt p rule 0x45a4 0x4c 4 (.base 5 (.d8 0xd0)),
    wordAt p rule 0x45b5 0x4c 4 (.base 5 (.d8 0xd0)),
    wordAt p rule 0x45b9 0x48 0 (.base 5 (.d8 0xc0)),
    wordAt p rule 0x45c2 0x48 0 (.base 5 (.d8 0xb0)),
    trivial⟩

private theorem loadAt (p : Horizon r k t) (rule : LoadTransport)
    (i : Nat) {bs : List UInt8} {am : AddrMode} {n : Nat}
    {dst : BitVec 5} {update : BitVec 32 → BitVec 64 → BitVec 64}
    (op : LoadForm bs am n 32 dst update)
    (access : siteAccess i = .data 4 am := by rfl)
    (size : bs.length = n := by rfl)
    (live : Enough (needed (pcAt i)) (liveOut i) := by decide)
    (pin : Slice image i bs := by exact sectionAt (by decide +kernel))
    (len : siteLength i = bs.length := by rfl) : ExecutesSite r t i := by
  refine High.executes p rule ?_ pin len
  intro s _ ip operand
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access, size] at operand
  have bytes : OperandBytes s (am.addr s (offsetBy (pcAt i) n)) 4 := operand
  refine ⟨knownAt (pcAt i), ⟨am, n, 32, dst, update, op, ⟨rfl, ?_⟩, rfl⟩,
    fun _ h => live.bit h⟩
  rw [ip]
  exact bytes.perms.1

theorem loadSites (p : Horizon r k t) (rule : LoadTransport) : Checked r t loadStarts := by
  simp only [loadStarts, Checked]
  exact ⟨
    loadAt p rule 0x4493
      (.r32Rex 0x41 (by decide) 7 (.sib 12 none 0 .none) (by decide) (by decide) (by decide)),
    loadAt p rule 0x44cc
      (.r32Rex 0x45 (by decide) 5 (.sib 12 none 0 .none) (by decide) (by decide) (by decide)),
    loadAt p rule 0x4565
      (.r32Low 0 (.sib 6 (some 0) 2 (.d8 0x4)) (by decide) (by decide) (by decide)),
    loadAt p rule 0x4579
      (.r32Low 1 (.sib 6 (some 2) 2 .none) (by decide) (by decide) (by decide)),
    loadAt p rule 0x4581
      (.r32Rex 0x44 (by decide) 7 (.sib 6 (some 2) 2 (.d8 0x4)) (by decide) (by decide) (by decide)),
    loadAt p rule 0x4595
      (.r32Rex 0x43 (by decide) 1 (.sib 15 (some 12) 0 (.d8 0x18)) (by decide) (by decide) (by decide)),
    loadAt p rule 0x459a
      (.r32Low 2 (.base 3 .none) (by decide) (by decide) (by decide)),
    loadAt p rule 0x45bd
      (.r32Rex 0x44 (by decide) 7 (.sib 6 (some 0) 2 (.d8 0x4)) (by decide) (by decide) (by decide)),
    loadAt p rule 0x461f
      (.r32Rex 0x43 (by decide) 7 (.sib 12 (some 15) 2 (.d8 0xc)) (by decide) (by decide) (by decide)),
    loadAt p rule 0x4649
      (.r32Low 0 (.rip 0x8a30f5) (by decide) (by decide) (by decide)),
    loadAt p rule 0x466f
      (.r32Rex 0x41 (by decide) 7 (.base 13 (.d8 0x0)) (by decide) (by decide) (by decide)),
    loadAt p rule 0x467d
      (.r32Rex 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide)),
    loadAt p rule 0x468b
      (.r32Low 6 (.sib 1 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide)),
    loadAt p rule 0x469e
      (.r32Low 0 (.rip 0x8a30a0) (by decide) (by decide) (by decide)),
    loadAt p rule 0x46fb
      (.r32Low 1 (.sib 6 (some 1) 2 (.d8 0xc)) (by decide) (by decide) (by decide)),
    trivial⟩

private theorem storeAt (p : Horizon r k t) (rule : StoreTransport)
    (i : Nat) {bs : List UInt8} {am : AddrMode} {n : Nat}
    {src : Operand 32 ⊕ BitVec 32}
    (op : StoreEncoding am n bs 32 src)
    (access : siteAccess i = .data 4 am := by rfl)
    (size : bs.length = n := by rfl)
    (live : Enough (needed (pcAt i)) (liveOut i) := by decide)
    (pin : Slice image i bs := by exact sectionAt (by decide +kernel))
    (len : siteLength i = bs.length := by rfl) : ExecutesSite r t i := by
  refine High.executes p rule ?_ pin len
  intro s _ ip operand
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access, size] at operand
  have bytes : OperandBytes s (am.addr s (offsetBy (pcAt i) n)) 4 := operand
  refine ⟨knownAt (pcAt i), ⟨am, n, 32, src, op, ⟨rfl, ?_⟩, rfl⟩,
    fun _ h => live.bit h⟩
  rw [ip]
  exact bytes.perms.2

theorem storeSites (p : Horizon r k t) (rule : StoreTransport) : Checked r t storeStarts := by
  simp only [storeStarts, Checked]
  exact ⟨
    storeAt p rule 0x4543
      (.mov_m32_r32 0x45 (by decide) 7 (.sib 13 (some 3) 2 (.d8 0x0)) (by decide) (by decide) (by decide)),
    storeAt p rule 0x46b4
      (.mov_m32_r32_low 1 (.rip 0x8a308a) (by decide) (by decide) (by decide)),
    storeAt p rule 0x46c3
      (.mov_m32_r32_low 3 (.sib 1 (some 0) 2 .none) (by decide) (by decide) (by decide)),
    trivial⟩

private abbrev comparisonFlags (i : Nat) (eff : Effect) : Nat → Bool :=
  _root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt i)) eff

private theorem readAt (p : Horizon r k t) (rule : ReadAlu.Transport)
    (i : Nat) {bs : List UInt8} {am : AddrMode} {n count : Nat}
    {eff : Slot.CPU → Effect}
    (op : ∀ s : Slot.CPU, ReadAlu.Encoding s am n count bs (eff s))
    (access : siteAccess i = .data count am := by rfl)
    (size : bs.length = n := by rfl)
    (defined : ∀ s, comparisonFlags i (eff s) 0 = true ∧
      comparisonFlags i (eff s) 6 = true := by intro; exact ⟨rfl, rfl⟩)
    (live : Enough 65 (liveOut i) := by decide)
    (pin : Slice image i bs := by exact sectionAt (by decide +kernel))
    (len : siteLength i = bs.length := by rfl) : ExecutesSite r t i := by
  refine High.executes p rule ?_ pin len
  intro s _ ip operand
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  rw [access, size] at operand
  have bytes : OperandBytes s (am.addr s (offsetBy (pcAt i) n)) count := operand
  have flags : FlagSet 65 (comparisonFlags i (eff s)) :=
    FlagSet.cfZf (defined s).1 (defined s).2
  refine ⟨comparisonFlags i (eff s), ⟨am, n, count, eff s, op s,
    ⟨rfl, ?_⟩, fun _ h => h⟩, flags.project live⟩
  rw [ip]
  exact bytes.perms.1

theorem readSites (p : Horizon r k t) (rule : ReadAlu.Transport) : Checked r t readStarts := by
  simp only [readStarts, Checked]
  exact ⟨
    readAt p rule 0x44b3 (fun _ =>
      .cmp_m32_imm8 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide) 0x1),
    readAt p rule 0x4516 (fun _ =>
      .cmp_m32_imm8 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide) 0x1),
    readAt p rule 0x4552 (fun _ =>
      .cmp_m32_imm8 (.base 3 .none) (by decide) (by decide) (by decide) 0x2),
    readAt p rule 0x45c6 (fun _ =>
      .cmp_r32_m32_rex 0x44 (by decide) 7 (.base 0 .none) (by decide) (by decide) (by decide)),
    readAt p rule 0x4614 (fun _ =>
      .cmp_m32_imm8_rex 0x43 (by decide) (.sib 12 (some 15) 2 .none) (by decide) (by decide) (by decide) 0x3),
    readAt p rule 0x462b (fun _ =>
      .cmp_m8_imm8 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0),
    readAt p rule 0x46f5 (fun _ =>
      .cmp_m32_imm8 (.sib 6 (some 1) 2 .none) (by decide) (by decide) (by decide) 0x3),
    readAt p rule 0x470a (fun _ =>
      .cmp_m8_imm8 (.sib 1 (some 7) 0 .none) (by decide) (by decide) (by decide) 0x0),
    trivial⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4490
