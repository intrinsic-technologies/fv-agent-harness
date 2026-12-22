import Harness.Proofs.ProcessScrubSites
import Harness.Proofs.Service.ElfBytes
import Harness.Proofs.ProcessTransportHighStep
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotRetSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.CoreTransfer JobChannel.Gate
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

namespace Erase
variable {r : KernelRun} {k t i : Nat}

private theorem site (p : Horizon r k t) (i : Nat) (bs : List UInt8)
    (family : FormFamily)
    (transport : SlotTransportFor family)
    (form : ∀ (s : Slot.CPU) (phys : Bindings), s.RIP = pcAt i →
      (siteAccess i).Mapped s i bs.length →
      family JobChannel.Broker.Linked.Binary.Slot3.profile phys
        (knownAt (pcAt i)) s bs (liveOut i).getLsbD)
    (pin : Slice image i bs := by exact sectionAt (by decide +kernel))
    (size : siteLength i = bs.length := by rfl) :
    ExecutesSite r t i := by
  refine High.executes (f := family) p transport ?_ pin size
  intro s phys ip operand
  exact ⟨(liveOut i).getLsbD, form s phys ip operand, fun _ on => on⟩

private theorem zf {b : Nat} (h : (64#64).getLsbD b = true) : b = 6 :=
  of_decide_eq_true (FlagSet.zf (known := fun i => decide (i = 6)) rfl b h)

private theorem push (p : Horizon r k t) (stack : StackTransport) :
    ExecutesSite r t 0x18cc :=
  site p 0x18cc [0x55] stackForm stack fun s _ _ operand => by
    letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
    rw [show siteAccess 0x18cc = .push from rfl] at operand
    simp only [AccessAt.Mapped] at operand
    exact ⟨.push 0x55 (by decide) operand.perms.2, rfl⟩

private theorem move (p : Horizon r k t) (mov : RegMove.Replay) :
    ExecutesSite r t 0x18cd :=
  site p 0x18cd [0x48,0x89,0xe5] RegMove.form mov fun _ _ _ _ =>
    ⟨.mov_r64_r64 0x48 0xe5 (by decide) (by decide), rfl⟩

private theorem test (p : Horizon r k t) (logic : RegLogicTransport) :
    ExecutesSite r t 0x18d0 :=
  site p 0x18d0 [0x48,0x85,0xf6] regLogicForm logic fun _ _ _ _ => by
    refine ⟨_, .test_r64_r64 0x48 0xf6 (by decide) (by decide), ?_⟩
    intro b on
    rw [zf on]
    rfl

private theorem skip (p : Horizon r k t) (jump : JumpTransport) :
    ExecutesSite r t 0x18d3 :=
  site p 0x18d3 [0x74,0x0e] jumpForm jump fun s _ ip _ => by
    refine ⟨.jcc8 4 0x0e ?_ ?_, ?_⟩
    · intro f hf
      cases f <;> revert hf <;> decide
    · intro _
      rw [ip]
      decide
    · intro b on
      change (0#64).getLsbD b = true at on
      rw [BitVec.getLsbD_zero] at on
      contradiction

private theorem init (p : Horizon r k t) (logic : RegLogicTransport) :
    ExecutesSite r t 0x18d5 :=
  site p 0x18d5 [0x31,0xc0] regLogicForm logic fun _ _ _ _ => by
    refine ⟨_, .xor_r32_r32 0xc0 (by decide), ?_⟩
    intro b on
    change (0#64).getLsbD b = true at on
    rw [BitVec.getLsbD_zero] at on
    contradiction

private theorem store (p : Horizon r k t) (writes : StoreTransport) :
    ExecutesSite r t 0x18d7 :=
  site p 0x18d7 [0xc6,0x04,0x07,0x00] storeForm writes fun s _ _ operand => by
    letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
    rw [show siteAccess 0x18d7 = .data 1 (.sib 7 (some 0) 0 .none) from rfl] at operand
    simp only [AccessAt.Mapped] at operand
    exact ⟨_, _, _, _, .mov_m8_imm8 (.sib 7 (some 0) 0 .none)
      (by decide) (by decide) (by decide) 0, ⟨rfl, operand.perms.2⟩, rfl⟩

private theorem inc (p : Horizon r k t) (alu : RegAluTransport) :
    ExecutesSite r t 0x18db :=
  site p 0x18db [0x48,0xff,0xc0] regAluForm alu fun _ _ _ _ => by
    refine ⟨true, .inc_r64 0x48 0xc0 (by decide) (by decide) (by decide), ?_⟩
    intro b on
    have h : (0#64).getLsbD b = true := on.2
    rw [BitVec.getLsbD_zero] at h
    contradiction

private theorem compare (p : Horizon r k t) (alu : RegAluTransport) :
    ExecutesSite r t 0x18de :=
  site p 0x18de [0x48,0x39,0xc6] regAluForm alu fun _ _ _ _ => by
    refine ⟨false, .cmp_r64_r64 0x48 0xc6 (by decide) (by decide), ?_⟩
    intro b on
    rw [zf on.2]
    rfl

private theorem again (p : Horizon r k t) (jump : JumpTransport) :
    ExecutesSite r t 0x18e1 :=
  site p 0x18e1 [0x75,0xf4] jumpForm jump fun s _ ip _ => by
    refine ⟨.jcc8 5 0xf4 ?_ ?_, ?_⟩
    · intro f hf
      cases f <;> revert hf <;> decide
    · intro _
      rw [ip]
      decide
    · intro b on
      change (0#64).getLsbD b = true at on
      rw [BitVec.getLsbD_zero] at on
      contradiction

private theorem pop (p : Horizon r k t) (stack : StackTransport) :
    ExecutesSite r t 0x18e3 :=
  site p 0x18e3 [0x5d] stackForm stack fun s _ _ operand => by
    letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
    rw [show siteAccess 0x18e3 = .pop from rfl] at operand
    simp only [AccessAt.Mapped] at operand
    exact ⟨.pop 0x5d (by decide) operand.perms.1, rfl⟩

private theorem ret (p : Horizon r k t) (returns : RetTransport) :
    ExecutesSite r t 0x18e4 :=
  site p 0x18e4 [0xc3] retForm returns fun s _ _ operand => by
    letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
    rw [show siteAccess 0x18e4 = .ret from rfl] at operand
    simp only [AccessAt.Mapped] at operand
    exact ⟨rfl, ⟨⟨rfl, operand.1.perms.1⟩, operand.2⟩, rfl⟩

theorem sites (stack : StackTransport) (mov : RegMove.Replay)
    (logic : RegLogicTransport) (jump : JumpTransport) (writes : StoreTransport)
    (alu : RegAluTransport) (returns : RetTransport) : EraseSites := by
  intro r k t p _
  exact SiteRange.join
    (SiteRange.one (b := 0x18cd) (push p stack) (by decide +kernel)) <|
    SiteRange.join (SiteRange.one (b := 0x18d0) (move p mov) (by decide +kernel)) <|
    SiteRange.join (SiteRange.one (b := 0x18d3) (test p logic) (by decide +kernel)) <|
    SiteRange.join (SiteRange.one (b := 0x18d5) (skip p jump) (by decide +kernel)) <|
    SiteRange.join (SiteRange.one (b := 0x18d7) (init p logic) (by decide +kernel)) <|
    SiteRange.join (SiteRange.one (b := 0x18db) (store p writes) (by decide +kernel)) <|
    SiteRange.join (SiteRange.one (b := 0x18de) (inc p alu) (by decide +kernel)) <|
    SiteRange.join (SiteRange.one (b := 0x18e1) (compare p alu) (by decide +kernel)) <|
    SiteRange.join (SiteRange.one (b := 0x18e3) (again p jump) (by decide +kernel)) <|
    SiteRange.join (SiteRange.one (b := 0x18e4) (pop p stack) (by decide +kernel))
      (SiteRange.one (b := 0x18e5) (ret p returns) (by decide +kernel))

end Erase
end JobChannel.HTTPS.Agent.ServiceElf.Transport
