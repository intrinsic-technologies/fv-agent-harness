import Kernel.Proofs.PageBackingData
import X86Proofs.Program.ReadWrite.Store

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def Controls (p : Addr) : Prop := 0x20d1f0 ≤ p.toNat ∧ p.toNat < 0x20d1fc

structure Counters (m : Ram) (pid : BitVec 32) : Prop where
  current : memLoad m 0x20d1f0 32 = 0xffffffff
  next : memLoad m 0x20d1f4 32 = pid
  owner : memLoad m 0x20d1f8 32 = 0xffffffff

def Fx (m : Ram) (a : Addr) : Prop :=
  ∀ i < 512, peek m (a + BitVec.ofNat 64 i) =
    some (pinnedByte (0xd040+i))

variable {w : InitialWorld} {b : PlatformState} {e : PlatformEnv}
  {m t : Ram} {pid : BitVec 32} {a : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem Counters.frame (h : Counters m pid) (hf : Frame Controls m t) : Counters t pid := by
  have same (p : Addr) (lo : 0x20d1f0 ≤ p.toNat) (hi : p.toNat + 4 ≤ 0x20d1fc) :
      memLoad t p 32 = memLoad m p 32 := by
    apply memLoad_congr
    intro i h
    apply congrArg (fun x : Option UInt8 => x.getD 0)
    apply hf
    unfold Controls
    rw [addr_sum _ _ (by omega)]
    omega
  exact ⟨(same _ (by decide) (by decide)).trans h.current,
    (same _ (by decide) (by decide)).trans h.next,
    (same _ (by decide) (by decide)).trans h.owner⟩

theorem boot_counters (hb : Booted pin w e b) : Counters b.cpu.external 1 := by
  have read (p : Nat) (v : BitVec 32) (lo : 0x20d1f0 ≤ p) (hi : p + 4 ≤ 0x20d1fc)
      (digits : ∀ i : Fin 4, pinnedByte (p - 0x1ff000 + i.val) = storedByte v i.val) :
      memLoad b.cpu.external (BitVec.ofNat 64 p) 32 = v := by
    have bytes := peek_window (r := b.cpu.external) (a := p) (n := 4) (by omega) (by omega)
      (fun _ _ _ => PageBacking.data_prefix hb (by unfold inData; omega) (by omega))
    apply memLoad_eq_of_memByte rfl
    intro i h
    change (peek b.cpu.external _).getD 0 = _
    rw [bytes i h,ofFile_fixed (p - 0x1ff000 + i) (by unfold configurable filterOffset; omega),digits ⟨i,h⟩]
    rfl
  exact ⟨read 0x20d1f0 _ (by decide) (by decide) (by decide +kernel),
    read 0x20d1f4 _ (by decide) (by decide) (by decide +kernel),
    read 0x20d1f8 _ (by decide) (by decide) (by decide +kernel)⟩

theorem canonical_fx (h : Immutable m) : Fx m 0x20c040 := by
  exact peek_fixed_window (r := m) (a := 0x20c040) (n := 512) (by decide) (by decide)
    (fun p lo hi => h p (.inr (by unfold inRO; omega)))
    (by intro i hi; unfold configurable filterOffset; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem Fx.mxcsr (fx : Fx m a) : memLoad m (a + 24) 32 = 0x1f80 := by
  have digits : ∀ i : Fin 4, pinnedByte (0xd058 + i.val) =
      storedByte (0x1f80 : BitVec 32) i.val := by decide +kernel
  apply memLoad_eq_of_memByte rfl
  intro i h
  have byte := fx (24+i) (by omega)
  rw [show 0xd040 + (24+i) = 0xd058+i by omega,digits ⟨i,h⟩] at byte
  change (peek m (a + BitVec.ofNat 64 24 + BitVec.ofNat 64 i)).getD 0 = _
  rw [BitVec.add_assoc,← BitVec.ofNat_add,byte]
  rfl

end Kernel.Proofs.Direct.RoleLoader
