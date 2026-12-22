import Harness.Spec.Channel.HTTPS.Approval

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Main
open _root_.JobChannel.Harness

/-- The unsigned guard at 0x4ac3 handles zero and excessive lengths together. -/
theorem credit (n remaining : BitVec 32) (small : remaining.toNat ≤ allowance) :
    (n - 1).toNat < remaining.toNat ↔
      0 < n.toNat ∧ n.toNat ≤ remaining.toNat := by
  have := n.isLt
  unfold allowance at small
  rw [BitVec.toNat_sub,show (1 : BitVec 32).toNat = 1 by rfl]
  omega

def parseHeader : Bytes → Option Nat
  | [tag,a,b,c,d] =>
    let size := read32 a b c d
    if tag = 0x10 ∧ size ≠ 0 ∧ size ≤ 0x200000 then some size else none
  | _ => none

theorem validHeader {h q : Bytes} (ok : parseHeader h = some q.length) :
    h ++ q = (Frame.request q).bytes ∧ fits requestMax q.length := by
  unfold parseHeader at ok
  split at ok
  · dsimp only at ok
    split at ok
    · rename_i good
      have len := Option.some.inj ok
      rw [Frame.bytes,Frame.header,Frame.request]
      dsimp only
      rw [←len,le32_read32,good.1]
      unfold fits requestMax
      exact ⟨rfl,by omega,good.2.2⟩
    · contradiction
  · contradiction

end JobChannel.HTTPS.Agent.ServiceElf.Main
