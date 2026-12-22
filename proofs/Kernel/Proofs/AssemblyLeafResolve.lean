import Kernel.Proofs.AssemblyLeafRule
import Kernel.Proofs.FamilyPathsResolveJournal

namespace Kernel.Proofs.Registry.PC.PhysicalJournal
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct Direct.SlotModel.FsRun.Resolve Direct.NetRun.DenialVisit
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem name_store {a : Addr} (name : NameBuf a) {t n : Nat} {v : BitVec n} (h : t + n/8 ≤ 61) :
    Avoids (Widen Journal.kept) (Write.store (a + BitVec.ofNat 64 t) v).journal := by
  have old := Journal.name_store (v := v) name h
  obtain ⟨lo,hi⟩ := name
  have e := addr_sum a t (by omega)
  apply widenStore old (by omega)
  intro p hp hit
  have := hit.bounds
  unfold Window at hp
  omega

theorem name_store0 {a : Addr} (name : NameBuf a) {n : Nat} {v : BitVec n} (h : n/8 ≤ 61) :
    Avoids (Widen Journal.kept) (Write.store a v).journal := by
  have old := Journal.name_store0 (v := v) name h
  obtain ⟨lo,hi⟩ := name
  apply widenStore old (by omega)
  intro p hp hit
  have := hit.bounds
  unfold Window at hp
  omega

leaf_replay Kernel.Proofs.Registry.PC.Journal keeping Kernel.Proofs.Registry.PC.Journal.kept for
  above_stack out_store

leaf_journal SlotModel.FsRun.Resolve.Copied.resolve

end Kernel.Proofs.Registry.PC.PhysicalJournal
