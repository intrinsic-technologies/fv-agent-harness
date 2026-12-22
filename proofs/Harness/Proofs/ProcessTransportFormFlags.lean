import Harness.Proofs.ProcessTransportCursorSiteResult

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

def FlagSet (mask : BitVec 64) (known : Nat → Bool) : Prop :=
  ∀ bit, mask.getLsbD bit = true → known bit = true

namespace FlagSet
variable {known : Nat → Bool} {m n : BitVec 64}

theorem empty (known : Nat → Bool) : FlagSet 0 known := by
  intro bit live
  change (0#64).getLsbD bit = true at live
  rw [BitVec.getLsbD_zero] at live
  contradiction

theorem single {i : Nat} (available : known i = true) :
    FlagSet (1#64 <<< i) known := by
  intro bit live
  by_cases eq : bit = i
  · exact eq.symm ▸ available
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one] at live
  by_cases lt : bit < i
  · simp [lt] at live
  · simp [show bit-i ≠ 0 by omega] at live

theorem union (left : FlagSet m known) (right : FlagSet n known) :
    FlagSet (m ||| n) known := by
  intro bit live
  rw [BitVec.getLsbD_or, Bool.or_eq_true] at live
  exact live.elim (left bit) (right bit)

theorem project {i : Nat} (h : FlagSet m known) (ok : Enough m (liveOut i)) :
    ∀ bit, (liveOut i).getLsbD bit = true → known bit = true :=
  fun bit live => h bit (ok.bit live)

theorem zf (h : known 6 = true) : FlagSet 64 known :=
  single (i := 6) h

theorem cfZf (c : known 0 = true) (z : known 6 = true) : FlagSet 65 known :=
  union (single (i := 0) c) (single (i := 6) z)

theorem sf (h : known 7 = true) : FlagSet 128 known :=
  single (i := 7) h

end FlagSet
end JobChannel.HTTPS.Agent.ServiceElf.Transport
