import Kernel.Proofs.AssemblyLeafRule
import Kernel.Proofs.FamilyVmMapLoggedStores

namespace Kernel.Proofs.Registry.PC.MapJournal
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct Direct.NetRun.DenialVisit
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def kept (p : Addr) := Widen Journal.kept p ∨ Window 0x20c3c0 24 p
abbrev Cert := Avoid.OtherCert kept

theorem stackAvoid {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 2^30) :
    Avoids kept (Write.store a v).journal := by
  have old := Journal.stackAvoid (v := v) lo hi
  have extra : Avoids (fun p => PassiveBytes p ∨ Window 0x20c3c0 24 p) (Write.store a v).journal := by
    refine .store old.1 ?_ (by omega)
    rintro p hp (hit|f)
    · have := hit.bounds
      unfold Window at hp
      omega
    · unfold Window at hp f
      omega
  refine ⟨old.1,?_⟩
  rintro p b mem ((h|h)|h)
  · exact old.2 p b mem h
  · exact extra.2 p b mem (.inl h)
  · exact extra.2 p b mem (.inr h)

leaf_journal_in Kernel.Proofs.Registry.PC.MapJournal SlotModel.UserMap.page_to_branch

end Kernel.Proofs.Registry.PC.MapJournal
