import Kernel.Proofs.PrepRamHeader
import Kernel.Proofs.PrepRamArrive
import Kernel.Proofs.PrepRamPlaced

namespace Kernel.Proofs.Direct.PrepRam
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def Keep (p : Addr) : Prop :=
  ¬ PrepNmi.Scratch false p ∧
    ((0x200000 ≤ p.toNat ∧ p.toNat < 0x20d210) ∨
     (0x1200000 ≤ p.toNat ∧ p.toNat < 0x1220000) ∨
     (0x1240000 ≤ p.toNat ∧ p.toNat < 0x21a00000) ∨ 0xbc0000000 ≤ p.toNat)

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {m r t u : Ram}
  {p : Addr} {span : PhysRange}

theorem Keep.stack (hp : Keep p) : Outside 0x1220000 0x1240000 p := by
  have range := hp.2
  unfold Outside
  omega

theorem Keep.safe (hp : Keep p) (safe : SafeSpan span) : ¬ span.contains p := by
  have range := hp.2
  change 4096 ≤ span.base.toNat ∧ span.base.toNat + span.size ≤ 0x40000000 ∧
    (span.base.toNat + span.size ≤ 0x9e000 ∨
    (0x100000 ≤ span.base.toNat ∧ span.base.toNat + span.size ≤ 0x200000) ∨
    (0x62b000 ≤ span.base.toNat ∧ span.base.toNat + span.size ≤ 0x1200000) ∨
    0x21a00000 ≤ span.base.toNat) at safe
  unfold PhysRange.contains
  omega

theorem Keep.pool (hp : Keep p) : ¬ c6iMetalLayout.ramfsPool.contains p := by
  have range := hp.2
  change ¬ (0x100000000 ≤ p.toNat ∧ p.toNat < 0xbc0000000)
  omega

theorem Keep.low (hp : Keep p) : ¬ PrepMemory.low p := by
  have range := hp.2
  unfold PrepMemory.low
  omega

theorem Keep.source (hp : Keep p) (h : l.Valid w e m) : ¬ ScrubSourceByte w l p := by
  rintro ⟨a,idx,hit⟩
  obtain ⟨b,x⟩ := LoaderSpan.host h
  obtain rfl := Option.some.inj (x.source.symm.trans idx)
  exact hp.safe x.safe hit

theorem keep_header (hp : Window 0x200000 0xd210 p) : Keep p := by
  refine ⟨?_,.inl hp⟩
  change ¬ (0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000)
  unfold Window at hp
  omega

theorem AtPrepare.keep {z : View} (h : AtPrepare l m z) : Frame Keep m z.ram := by
  apply h.frame.mono
  intro p hp
  have range := hp.stack
  exact ⟨by unfold Outside at *; omega,hp.1⟩

theorem preserved_keep (h : l.Valid w e m) (pres : PrepMemory.Preserved w l m r) :
    Frame Keep m r :=
  pres.kept.mono fun _ hp => ⟨hp.pool,hp.low,hp.source h⟩

theorem prepared_keep (hw : valid w) (h : l.Valid w e m)
    (done : Frame Keep (PrepMemory.prepared l w e m) r) : Frame Keep m r :=
  (preserved_keep h (PrepMemory.prepared_preserved hw h)).trans done

theorem return_keep (image : Frame Keep m r) (pci : PrepPci.Kept 0x123fef0 r t)
    (quiet : Frame (fun p => ¬ PrepNmi.Scratch false p) t u) : Frame Keep m u := by
  refine image.trans (Frame.trans (pci.frame.mono ?_) (quiet.mono fun _ hp => hp.1))
  intro p hp
  refine ⟨hp.1,?_⟩
  have range := hp.stack
  change p.toNat < 0x123fea8 ∨ 0x123fef0 ≤ p.toNat
  unfold Outside at range
  omega

theorem Tags.keep (tags : Tags l m) (image : Frame Keep m r) : Tags l r :=
  tags.header (image.mono fun _ hp => keep_header hp)

theorem AtClear.keep {key : Addr} {s : GrubBoot.State} (clear : AtClear r key s)
    (image : Frame Keep m r) :
    Frame (fun p => Keep p ∧ Outside 0x20d20c 0x20d210 p) m s.cpu.external :=
  (image.mono fun _ hp => hp.1).trans (clear.outside.mono fun _ hp => ⟨hp.2,hp.1.1⟩)

end Kernel.Proofs.Direct.PrepRam
