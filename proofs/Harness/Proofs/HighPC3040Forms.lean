import Harness.Proofs.HighPC3040Spec
import Harness.Proofs.ProcessTransportHighStep
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotRegAluSbb
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotCondSpec
import Harness.Proofs.ProcessSlotReadAluSpec
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotWordSpec
import Harness.Proofs.ProcessSlotExtendForms

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3040
open JobChannel.Startup
open _root_.Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Rules : Prop where
  move : RegMove.Replay
  alu : RegAluTransport
  logic : RegLogicTransport
  sbb : RegSbbTransport
  branch : JumpTransport
  stack : StackTransport
  call : SlotTransportFor callForm
  cond : CondTransport
  read : ReadAlu.Transport
  load : LoadTransport
  store : StoreTransport
  loadWord : MovLoadTransport
  storeWord : MovStoreTransport
  extend : ExtendTransport

variable {i : Nat} {bytes : List UInt8} {f : FormFamily}

theorem preserves (enc : ∀ (s : Slot.CPU) (phys : Bindings), s.RIP = pcAt i →
    (siteAccess i).Mapped s i bytes.length →
    f JobChannel.Broker.Linked.Binary.Slot3.profile phys (knownAt (pcAt i)) s bytes
      (knownAt (pcAt i)))
    (ok : Enough (needed (pcAt i)) (liveOut i)) : High.Supports f i bytes :=
  fun s phys ip access => ⟨_, enc s phys ip access, fun _ live => ok.bit live⟩

theorem condition {cc : BitVec 4}
    (h : (X86Proofs.Lift.condFlags cc).all
      (fun flag => knownAt (pcAt i) (statusBit flag)) = true) :
    KnownCondition (knownAt (pcAt i)) cc :=
  List.all_eq_true.mp h

private theorem project {flags : Nat → Bool} {m : BitVec 64}
    (ok : Enough m (liveOut i))
    (h : ∀ b : Fin 64, m.getLsbD b.val = true → flags b.val = true) :
    ∀ b, (liveOut i).getLsbD b = true → flags b = true := by
  intro b live
  by_cases small : b < 64
  · exact h ⟨b,small⟩ (ok.bit live)
  rw [BitVec.getLsbD_of_ge _ _ (by omega)] at live
  contradiction

theorem arithmetic {keep : Bool} (enc : RegAlu bytes keep)
    (ok : Enough (if keep then 0x8c0 else 0x8c1) (liveOut i)) :
    High.Supports regAluForm i bytes := by
  intro s phys ip access
  refine ⟨regAluFlags keep (knownAt (pcAt i)), ⟨keep,enc,fun _ h => h.2⟩, project ok ?_⟩
  cases keep
  · have bits : ∀ b : Fin 64, (0x8c1#64).getLsbD b.val = true →
        b.val = 0 ∨ b.val = 6 ∨ b.val = 7 ∨ b.val = 11 := by decide +kernel
    intro b h
    rcases bits b h with e | e | e | e <;> rw [e] <;> rfl
  · have bits : ∀ b : Fin 64, (0x8c0#64).getLsbD b.val = true →
        b.val = 6 ∨ b.val = 7 ∨ b.val = 11 := by decide +kernel
    intro b h
    rcases bits b h with e | e | e <;> rw [e] <;> rfl

theorem logical (enc : ∀ s : Slot.CPU,
    RegLogicEncoding (knownAt (pcAt i)) s bytes (logicKnown (knownAt (pcAt i))))
    (ok : Enough 0xc0 (liveOut i)) : High.Supports regLogicForm i bytes := by
  intro s phys ip access
  refine ⟨logicKnown (knownAt (pcAt i)), ⟨_,enc s,fun _ h => h⟩, project ok ?_⟩
  have bits : ∀ b : Fin 64, (0xc0#64).getLsbD b.val = true →
      b.val = 6 ∨ b.val = 7 := by decide +kernel
  intro b h
  rcases bits b h with e | e <;> rw [e] <;> rfl

theorem compared {flags : Nat → Bool} (ok : Enough 65 (liveOut i))
    (c : flags 0 = true) (z : flags 6 = true) :
    ∀ b, (liveOut i).getLsbD b = true → flags b = true := by
  apply project ok
  have bits : ∀ b : Fin 64, (65#64).getLsbD b.val = true →
      b.val = 0 ∨ b.val = 6 := by decide +kernel
  intro b h
  rcases bits b h with e | e
  · rw [e]; exact c
  · rw [e]; exact z

theorem mappedBytes {s : Slot.CPU} {am : AddrMode} {n len : Nat}
    (ip : s.RIP = pcAt i) (access : (siteAccess i).Mapped s i bytes.length)
    (data : siteAccess i = .data n am) (size : bytes.length = len) :
    OperandBytes s (am.addr s (offsetBy s.RIP len)) n := by
  rw [data,size] at access
  rw [ip]
  exact access

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3040
