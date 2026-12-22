import Kernel.Proofs.ProcessOutRenameResolve
import Kernel.Proofs.PrepCopyPipeFs

namespace Kernel.Proofs.Direct.ProcessOutside.ResolveWalk
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Proofs.Registry.PC
open LoaderBoundary (Avoids)
open SlotModel.FsRun.Resolve
open NetRun.DenialVisit (Widen)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def kept (p : Addr) : Prop := Widen Journal.kept p ∨ FsRun.Metadata p
abbrev Cert := Avoid.OtherCert kept

theorem input (p : Addr) (h : kept p) : Inputs p :=
  h.elim (Widen.input (fun _ => Journal.kept_input) p) PrepCopy.Pipe.metaInput

private theorem away {a : Addr} {n : Nat} {v : BitVec n}
    (h : Avoids (Widen Journal.kept) (Write.store a v).journal)
    (lo : 0x629300 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 2^64) :
    Avoids kept (Write.store a v).journal := by
  refine ⟨h.1,?_⟩
  rintro p b hit (old|metaBytes)
  · exact h.2 p b hit old
  obtain ⟨j,lt,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp hit
  unfold FsRun.Metadata Window at metaBytes
  rw [addr_sum _ _ (by omega)] at metaBytes
  omega

theorem above {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids kept (Write.store a v).journal :=
  away (PhysicalJournal.above lo hi) (by omega) (by omega)

theorem above_stack {s : Addr} (st : Stack s) {off n : Nat} {v : BitVec n}
    (h : off + n/8 ≤ 192) :
    Avoids kept (Write.store (s + BitVec.ofNat 64 off) v).journal := by
  have e := stack_off st off (by omega)
  have lo := st.lo
  have hi := st.hi
  exact above (by rw [e]; omega) (by rw [e]; omega)

theorem out_store {a : Addr} {v : BitVec 32}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + 4 ≤ 0x1240000) :
    Avoids kept (Write.store a v).journal :=
  above lo (by omega)

theorem name_store {a : Addr} (name : NameBuf a) {t n : Nat} {v : BitVec n} (h : t + n/8 ≤ 61) :
    Avoids kept (Write.store (a + BitVec.ofNat 64 t) v).journal := by
  apply away (PhysicalJournal.name_store name h)
  all_goals
    obtain ⟨lo,hi⟩ := name
    rw [addr_sum _ _ (by omega)]
    omega

theorem name_store0 {a : Addr} (name : NameBuf a) {n : Nat} {v : BitVec n} (h : n/8 ≤ 61) :
    Avoids kept (Write.store a v).journal :=
  away (PhysicalJournal.name_store0 name h) (by have := name.1; omega)
    (by have := name.2; omega)

leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.ResolveWalk SlotModel.FsRun.Resolve.Linked.Copied.resolve

theorem step [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k : Nat} {a c : PlatformState} {o : StepObs} (hit : Avoid.OtherStep kept w e sig k a c o) :
    WalkTickX w e sig k a c o ∧ Frame FsRun.Metadata a.cpu.external c.cpu.external := by
  exact ⟨⟨⟨hit.1.1.mono fun _ hp => .inl hp,hit.1.2⟩,hit.2⟩,
    hit.1.1.frame.mono fun _ hp => .inr hp⟩

end Kernel.Proofs.Direct.ProcessOutside.ResolveWalk
