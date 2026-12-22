import Harness.Proofs.ServiceHistoryReturn

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

open JobChannel.Controller (natWord)
open _root_.JobChannel.Harness
variable {n k : Nat}

theorem requestGuard (small : n < 2^32) :
    ((word n + 0xffffffffffffffff).setWidth 32).toNat ≤ 0x1fffff ↔ fits requestMax n := by
  change _ ↔ 0 < n ∧ n ≤ 0x200000
  rw [BitVec.toNat_setWidth,BitVec.toNat_add,natWord (by omega),
    show (0xffffffffffffffff : Word).toNat = 0xffffffffffffffff by decide]
  omega

theorem responseGuard (small : n < 2^32) :
    ((word n + 0xffffffffffbfffff).setWidth 32).toNat < 0xffc00000 ↔ ¬ fits (4*replyMax) n := by
  change _ ↔ ¬ (0 < n ∧ n ≤ 0x400000)
  rw [BitVec.toNat_setWidth,BitVec.toNat_add,natWord (by omega),
    show (0xffffffffffbfffff : Word).toNat = 0xffffffffffbfffff by decide]
  omega

theorem batchGuard (small : n < 2^32) :
    ((word n + 0xffffffffffefffff).setWidth 32).toNat < 0xfff00000 ↔ ¬ fits replyMax n := by
  change _ ↔ ¬ (0 < n ∧ n ≤ 0x100000)
  rw [BitVec.toNat_setWidth,BitVec.toNat_add,natWord (by omega),
    show (0xffffffffffefffff : Word).toNat = 0xffffffffffefffff by decide]
  omega

theorem addedGuard (small : n < 2^32) (space : k < 2^32) :
    ((word n + 0xffffffffffffffff).setWidth 32).toNat < k ↔ fits k n := by
  unfold fits
  rw [BitVec.toNat_setWidth,BitVec.toNat_add,natWord (by omega),
    show (0xffffffffffffffff : Word).toNat = 0xffffffffffffffff by decide]
  omega

theorem providerGuard (small : n ≤ 0x400000) :
    (word n + 0xffffffffffc007a7).toNat < 0x7a8 ↔ ¬ n + providerEnd.length ≤ 4*replyMax := by
  change _ ↔ ¬ n + 0x7a8 ≤ 0x400000
  rw [BitVec.toNat_add,natWord (by omega),
    show (0xffffffffffc007a7 : Word).toNat = 0xffffffffffc007a7 by decide]
  omega

def Accepts (m : Mode) : Prop := m = .first ∨ ∃ items, m = .next items

theorem modeGuard (m : Mode) :
    ((if (m.word &&& 0xfffffffd) == 0 then 1 else 0 : BitVec 8) == 0) = true ↔
      ¬ Accepts m := by
  cases m <;> simp [Mode.word,Accepts] <;> decide

theorem check_inactive (h : History.State) (xs : Bytes) (no : ¬ Accepts h.mode) :
    check h xs = close h := by
  have e : splitQuery h xs = none := by
    cases p : h.mode <;> simp [p,Accepts,splitQuery] at no ⊢
  rw [check,e]
  split <;> rfl

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
