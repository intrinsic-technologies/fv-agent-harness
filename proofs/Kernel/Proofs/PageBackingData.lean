import Kernel.Proofs.BootImage
import Kernel.Proofs.Words

namespace Kernel.Proofs.Direct.PageBacking
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} {p : Addr}

private theorem written_pair (m : Ram) :
    WordAt (ramWriteU32 (ramWriteU32 m 0x20d208 0x2badb002) 0x20d20c 0x800000)
      0x20d208 0x008000002badb002 :=
  written_word m 0x20d208 0x008000002badb002

variable [Kernel.Proofs.NetworkConfig]

private theorem installed_pair (hw : valid w) (e : PlatformEnv) (k : Nat) (m : Ram) :
    WordAt (installBootTablesAndModules pin w e k m).1 0x20d208 0x008000002badb002 := by
  unfold installBootTablesAndModules
  rw [hw.1.layoutIsC6iMetal]
  dsimp only
  exact written_pair _

theorem multiboot (hb : Booted pin w e b) :
    WordAt b.cpu.external 0x20d208 0x008000002badb002 := by
  obtain ⟨d,_,_,hm⟩ := (entry hb).memory
  rw [hm,installed,hb.1.1.layoutIsC6iMetal]
  intro i hi
  have addr : (0x20d208 + BitVec.ofNat 64 i).toNat = 0x20d208 + i :=
    addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)
  rw [payload_frame hb.1 _ _ (.inl (by omega)),paging_frame _ _ (.inl (by omega))]
  exact installed_pair hb.1 e (bootSecretKeyLen w) (loaded d.ram) i hi

theorem data_prefix (hb : Booted pin w e b) {p : Addr} (hp : inData p)
    (early : p.toNat < 0x20d208) : peek b.cpu.external p = some (atPhysical p) := by
  obtain ⟨d,_,_,hm⟩ := (entry hb).memory
  rw [hm,install_keeps hb.1 e d.ram p (by unfold Kept OutPT Outside; omega)]
  exact peek_loaded_file d.ram p (.inr (.inr hp))

theorem data_eq (hb : Booted pin w e b) {p : Addr} (hp : inData p) :
    peek b.cpu.external p = some (if p.toNat < 0x20d208 then atPhysical p
      else octet 0x008000002badb002 (p.toNat - 0x20d208)) := by
  split
  · exact data_prefix hb hp ‹_›
  · unfold inData at hp
    have read := multiboot hb (p.toNat - 0x20d208) (by omega)
    have pos : (0x20d208 : Addr) + BitVec.ofNat 64 (p.toNat - 0x20d208) = p := by
      change BitVec.ofNat 64 0x20d208 + _ = _
      rw [← BitVec.ofNat_add,Nat.add_sub_cancel' (by omega : 0x20d208 ≤ p.toNat)]
      simp
    rw [pos] at read
    exact read

theorem data_present (hb : Booted pin w e b) {p : Addr} (hp : inData p) :
    (peek b.cpu.external p).isSome := by
  rw [data_eq hb hp]
  rfl

end Kernel.Proofs.Direct.PageBacking
