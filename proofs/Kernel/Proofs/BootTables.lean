import Kernel.Proofs.BootPTInstall
import Kernel.Proofs.Initial

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace BootPT

theorem install (m : Ram) : Ready (installBootPageTables c6iMetalLayout m) := by
  rw [real]
  intro t ht
  exact Table.holds_all bounded pairwise _ ht

variable {m r : Ram}
theorem Ready.frame (h : Ready m) (hf : Frame area m r) : Ready r := by
  intro t ht
  apply (h t ht).frame (bounded _ ht)
  apply hf.mono
  intro p hp
  have := inside _ ht
  change t.base.toNat ≤ p.toNat ∧ p.toNat < t.base.toNat + 8*t.count at hp
  unfold area
  omega

theorem boot [NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} (hb : Booted pin w e b) :
    Ready b.cpu.external := by
  obtain ⟨_,_,_,hm⟩ := (entry hb).memory
  rw [hm,installed,hb.1.1.layoutIsC6iMetal]
  apply (install _).frame
  exact (payload_frame hb.1 _).mono (fun p hp => .inl (Nat.lt_of_lt_of_le hp.2 (by decide)))

theorem Ready.low (h : Ready m) :
    WordAt m 0x1a00000 0x1a01023 ∧ WordAt m 0x1a01000 0x1a04023 ∧
    (∀ j < 512, WordAt m (0x1a04000 + BitVec.ofNat 64 (8*j)) (dirLo.word j)) ∧
    (∀ i < 512*512, WordAt m (0x1a10000 + BitVec.ofNat 64 (8*i)) (leafLo.word i)) :=
  ⟨h _ (.head _) 0 (by decide),h _ (.tail _ (.head _)) 0 (by decide),
    h _ (.tail _ (.tail _ (.head _))),h _ (.tail _ (.tail _ (.tail _ (.head _))))⟩

theorem Ready.high (h : Ready m) :
    WordAt m 0x1a00800 0x1a02023 ∧
    (∀ j < 252, WordAt m (0x1a02020 + BitVec.ofNat 64 (8*j)) (ptrHi.word j)) ∧
    (∀ j < 252*512, WordAt m (0x2104000 + BitVec.ofNat 64 (8*j)) (dirHi.word j)) ∧
    (∀ i < 252*512*512, WordAt m (0x2200000 + BitVec.ofNat 64 (8*i)) (leafHi.word i)) :=
  ⟨h rootHi (by simp [tables]) 0 (by decide),h ptrHi (by simp [tables]),
   h dirHi (by simp [tables]),h leafHi (by simp [tables])⟩

end BootPT
end Kernel.Proofs.Direct
