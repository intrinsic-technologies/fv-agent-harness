import Kernel.Proofs.PrepMemoryParams

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Elf
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {l : Loader} {w : InitialWorld} {e : PlatformEnv} {m r t original : Ram}
variable {p : Addr} {s : GrubBoot.State} {span : PhysRange}

def away (p : Addr) : Prop := p.toNat < 0x1200000 ∨ 0x1600000 ≤ p.toNat

theorem safe_away (safe : SafeSpan span) (hp : span.contains p) : away p := by
  have sep := (safe_disjoint safe).2.1
  change 0x1600000 ≤ span.base.toNat ∨ span.base.toNat + span.size ≤ 0x1200000 at sep
  unfold PhysRange.contains at hp
  unfold away
  omega

theorem input_away (h : l.Valid w e m) (hp : inputBytes l w p) : away p := by
  obtain ⟨region,mem,inside⟩ := hp
  exact safe_away (h.spanLayout.2.1 region mem).1 inside

theorem loader_away (h : l.Valid w e m) (hf : Frame away m r) : l.Valid w e r :=
  valid_frame h (hf.mono fun _ hp => input_away h hp)

theorem required_safe (h : l.Valid w e m) (hp : required w l p) :
    ∃ region, SafeSpan region ∧ region.contains p := by
  obtain ⟨⟨a,idx,hit⟩,_⟩ := hp
  obtain ⟨b,x⟩ := host h
  obtain rfl := Option.some.inj (x.source.symm.trans idx)
  exact ⟨_,x.safe,hit⟩

def Needed (w : InitialWorld) (l : Loader) (p : Addr) : Prop :=
  required w l p ∨ low p ∨ c6iMetalLayout.ramfsPool.contains p

theorem Needed.zone (hp : Needed w l p) (h : l.Valid w e m) : away p := by
  rcases hp with erased | below | high
  · obtain ⟨_,safe,inside⟩ := required_safe h erased
    exact safe_away safe inside
  · exact .inl below.2
  · exact .inr (Nat.le_trans (by decide : 0x1600000 ≤ 0x100000000) high.1)

theorem Needed.tags (hp : Needed w l p) (h : l.Valid w e m) :
    p.toNat < 0x20d208 ∨ 0x20d210 ≤ p.toNat := by
  rcases hp with erased | below | high
  · obtain ⟨_,safe,inside⟩ := required_safe h erased
    have no : ¬ (0x200000 ≤ p.toNat ∧ p.toNat < 0x62b000) :=
      fun hit => not_shared (safe_disjoint safe).1 hit inside
    omega
  · exact .inr below.1
  · exact .inr (Nat.le_trans (by decide : 0x20d210 ≤ 0x100000000) high.1)

variable [Kernel.Proofs.NetworkConfig]

structure Placed (w : InitialWorld) (l : Loader) (e : PlatformEnv) (original r : Ram) : Prop where
  zero : ∀ p, required w l p → peek r p = some 0
  area : ∀ z, Frame low (installed w e z) r
  pool : Frame c6iMetalLayout.ramfsPool.contains (installWorldPayloads w original) r

theorem Placed.frame (k : Placed w l e original r) (hf : Frame (Needed w l) r t) :
    Placed w l e original t :=
  ⟨fun p hp => (hf p (.inl hp)).trans (k.zero _ hp),
   fun z => (k.area z).trans (hf.mono fun _ hp => .inr (.inl hp)),
   k.pool.trans (hf.mono fun _ hp => .inr (.inr hp))⟩

theorem Placed.scrubbed (k : Placed w l e original s.cpu.external) (h : l.Valid w e m) :
    SourceScrubbed pin w l s := (scrubbed_iff h).mpr k.zero

theorem Placed.of_frame (hw : valid w) (h : l.Valid w e m)
    (start : Frame c6iMetalLayout.ramfsPool.contains original m)
    (done : Frame away (prepared l w e m) r) : Placed w l e original r := by
  have k := prepared_preserved hw h
  have placed : Placed w l e original (prepared l w e m) :=
    ⟨k.scrub,prepared_installed hw h,(payload_same hw start).trans k.high⟩
  exact placed.frame (done.mono fun _ hp => hp.zone h)

theorem Placed.of_records (hw : valid w) (h : l.Valid w e m)
    (start : Frame c6iMetalLayout.ramfsPool.contains original m)
    (seed : Bytes r 0x123fef8 32 (baByte e.bootSeed))
    (epoch : WordAt r 0x123ff18 e.bootEpochSec.toBitVec)
    (copy : PrepCopy.Copied r t 0x801000 0x123fef8 40)
    (apart : Frame (fun p => away p ∧ ¬ Window 0x801000 40 p) (relocateAll l w m) t) :
    Placed w l e original (header (wireRecords w t)) :=
  Placed.of_frame hw h start (records_post hw h seed epoch copy apart)

theorem Placed.installed_frame (k : Placed w l e original r) (hw : valid w)
    {z : Ram} (hf : Frame c6iMetalLayout.ramfsPool.contains z original) :
    Frame (fun p => low p ∨ c6iMetalLayout.ramfsPool.contains p) (installed w e z) r := by
  intro p hp
  rcases hp with below | high
  · exact k.area z p below
  · apply (k.pool p high).trans
    apply payload_same hw _ p high
    intro a ha
    exact (hf a ha).trans (pool_before_payload hw e z a ha).symm

end Kernel.Proofs.Direct.PrepMemory
