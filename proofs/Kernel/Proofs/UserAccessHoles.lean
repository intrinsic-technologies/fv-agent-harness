import Kernel.Proofs.UserStateRegion
import Kernel.Proofs.UserRunBacking
import Kernel.Proofs.SlotModelLeaves
import Kernel.Proofs.CertificateLift
import Kernel.Proofs.Descriptors

namespace Kernel.Proofs.Direct.UserAccess

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def hole (p : Addr) : Prop :=
  0x1a02000 ≤ p.toNat ∧ p.toNat < 0x1a09000 ∧ ¬ BootPT.used p ∧ ¬ BootPT.ucUsed p

def Holes (m : Ram) : Prop :=
  ∀ p, hole p → peek m p = some 0

structure Tables (m : Ram) (i : Fin 16) : Prop where
  tree : UserState.Tree m i
  boot : BootPT.Ready m
  devices : UcWalk.Slots m
  absent : Holes m
  backed : UserRun.SlotBacked m i

variable {m n : Ram} {p a : Addr} {i : Fin 16} {b : PlatformState}

theorem hole.area (h : hole p) : BootPT.area p := by
  unfold hole at h
  unfold BootPT.area
  omega

theorem hole.shared (h : hole p) (i : Fin 16) : UserState.PageReads i p := by
  refine ⟨h.area, fun _ _ hi => ?_⟩
  have := UserState.slot_tables hi
  exact absurd (Nat.lt_of_lt_of_le h.2.1 (by decide : 0x1a09000 ≤ 0x1c10000))
    (Nat.not_lt_of_le this.1)

theorem Holes.frame (h : Holes m) (hf : Frame hole m n) : Holes n :=
  fun p hp => (hf p hp).trans (h p hp)

theorem hole.protected (hp : hole p) : SlotModel.Protected p := by
  refine ⟨hp.area,fun h => ?_⟩
  exact absurd (Nat.lt_of_lt_of_le hp.2.1 (by decide : 0x1a09000 ≤ 0x1c10000))
    (Nat.not_lt_of_le h.bounds.1)

theorem hole.inputs (hp : hole p) : Inputs p := Inputs.tables hp.area

theorem hole.stable {w : InitialWorld} (hw : valid w) (hp : hole p) : Resume.StableByte w p :=
  Inputs.stable hw hp.inputs

theorem Holes.keep (h : Holes m) (hf : Frame BootPT.area m n) : Holes n :=
  h.frame (hf.mono fun _ hp => hp.area)

theorem Holes.slot (h : Holes m) (hf : Frame SlotModel.Protected m n) : Holes n :=
  h.frame (hf.mono fun _ hp => hp.protected)

theorem Holes.install (m : Ram) : Holes (installBootPageTables c6iMetalLayout m) := by
  rw [BootPT.real]
  apply Holes.frame (m := zeroPhysRange ⟨0x1a00000,0x9000⟩ m)
  · intro p hp
    rw [peek_zero_range _ _ _ (by decide),ite_eq_left]
    change 0x1a00000 ≤ p.toNat ∧ p.toNat < 0x1a09000
    unfold hole at hp
    omega
  · apply Table.frame_all
    intro t ht
    refine ⟨BootPT.bounded t ht,?_⟩
    intro p hp
    apply Classical.byContradiction
    intro h
    apply hp.2.2.1
    apply BootPT.table_used ht
    change t.base.toNat ≤ p.toNat ∧ p.toNat < t.base.toNat + 8*t.count
    omega

theorem Holes.boot [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} (hb : Booted pin w e b) :
    Holes b.cpu.external := by
  obtain ⟨_,_,_,hm⟩ := (entry hb).memory
  rw [hm,installed,hb.1.1.layoutIsC6iMetal]
  exact (install _).frame ((payload_frame hb.1 _).mono
    (fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2.1 (by decide))))

theorem Holes.word (h : Holes m)
    (lo : 0x1a02000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1a09000)
    (high : a.toNat + 8 ≤ 0x1a02020 ∨ 0x1a02800 ≤ a.toNat)
    (small : a.toNat + 8 ≤ 0x1a04000 ∨ 0x1a05000 ≤ a.toNat)
    (nic : a.toNat + 8 ≤ 0x1a03000 ∨ 0x1a03010 ≤ a.toNat)
    (serial : a.toNat + 8 ≤ 0x1a08000 ∨ 0x1a08008 ≤ a.toNat)
    (nicDir : a.toNat + 8 ≤ 0x1a06a00 ∨ 0x1a06a08 ≤ a.toNat)
    (serialDir : a.toNat + 8 ≤ 0x1a07a98 ∨ 0x1a07aa0 ≤ a.toNat) :
    WordAt m a 0 := by
  intro j hj
  have eq := addr_sum a j (by omega)
  have zero : octet 0 j = 0 := by
    simp [octet, BitVec.extractLsb']
  rw [zero]
  apply h
  refine ⟨by omega,by omega,?_,?_⟩
  · unfold BootPT.used
    omega
  · rintro ⟨x,hx,k,hk,e⟩
    have := hx.bounds
    have e' := congrArg BitVec.toNat e
    rw [eq,addr_sum _ _ (by omega)] at e'
    cases hx <;> simp only [BitVec.reduceToNat] at e' <;> omega

theorem Tables.frame (h : Tables m i) (hf : Frame (UserState.Reads i) m n) :
    Tables n i := by
  refine ⟨h.tree.frame (hf.mono ?_), h.boot.keep (hf.mono ?_),
    BootPT.slots_keep h.devices (hf.mono ?_), h.absent.frame (hf.mono ?_),
    h.backed.frame (hf.mono fun _ hp => .inl hp)⟩
  · intro p hp
    refine .inr (.inl (UserState.PageReads.slot ?_))
    change (c6iMetalLayout.slotPml4 i).toNat ≤ p.toNat ∧
      p.toNat < (c6iMetalLayout.slotPml4 i).toNat + 0x48000
    unfold SlotInit.pages Window at hp
    omega
  · exact fun _ hp => .inr (.inl (UserState.PageReads.shared _ hp))
  · exact fun _ hp => .inr (.inl (UserState.PageReads.mmio _ hp))
  · exact fun _ hp => .inr (.inl (hp.shared _))

end Kernel.Proofs.Direct.UserAccess
