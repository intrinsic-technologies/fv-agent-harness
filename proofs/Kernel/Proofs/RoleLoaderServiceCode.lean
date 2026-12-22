import Kernel.Proofs.UserMapRunAccess
import Kernel.Proofs.RoleLoaderEnd

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open UserMap Kernel.Spec.Elf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

def ServiceCode (p : Addr) := SlotInit.pages 0 p ∨ Window 0xbc0000000 0x2000007 p

variable {w : InitialWorld} {m n : Ram} {p va : Addr} {a : Nat} {v : UInt8}
  {x y z t u q : View} {r : Role}

theorem ServiceCode.high (hp : ServiceCode p) : 0x1a00000 ≤ p.toNat := by
  rcases hp with table | data
  · exact (UserState.pages_area 0 _ table).1
  · unfold Window at data
    omega

theorem service_range (h : Window 0xbc0000000 0x2000007 p) :
    (c6iMetalLayout.slotRange 0).contains p := by
  have lo : (c6iMetalLayout.slotBase 0).toNat = 0xbc0000000 := by decide
  have size : 0x2000007 ≤ c6iMetalLayout.slotSize 0 := by decide
  change (c6iMetalLayout.slotBase 0).toNat ≤ p.toNat ∧
    p.toNat < (c6iMetalLayout.slotBase 0).toNat + c6iMetalLayout.slotSize 0
  unfold Window at h
  omega

theorem ServiceCode.other (hp : ServiceCode p) (ne : (0 : Fin 16) ≠ r.slot) :
    AcrossRole r.slot p := by
  rcases hp with table | data
  · exact AcrossRole.pages ne table
  · exact .inr (.inr (Registry.outside_bytes ne (service_range data)))

theorem small_byte_nat {i : Fin 16} (tree : UserState.Tree m i) (small : Small va)
    {wr : Bool} (hit : userByteAddress m i va.toNat wr p) :
    p.toNat = (c6iMetalLayout.slotBase i).toNat + (va.toNat - 0x100000000) := by
  obtain ⟨_,eq,nz⟩ := (translate_iff tree).mp hit
  rw [translatePA,ite_eq_left small] at eq
  split at eq
  · exact (nz eq).elim
  rw [eq,BitVec.toNat_add,BitVec.toNat_sub_of_le (by
    rw [BitVec.le_def]
    exact small.1)]
  have bound : (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i ≤ 2^38 :=
    (c6iMetalLayout_slotBounds i).2.1
  have top := small.2
  simp only [BitVec.reduceToNat]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem service_address (tree : UserState.Tree m 0)
    (lo : 0x100000000 ≤ va.toNat) (hi : va.toNat < 0x102000007)
    {wr : Bool} (hit : userByteAddress m 0 va.toNat wr p) :
    Window 0xbc0000000 0x2000007 p := by
  have small : Small va := ⟨lo,by omega⟩
  have addr := small_byte_nat tree small hit
  have base : (c6iMetalLayout.slotBase 0).toNat = 0xbc0000000 := by decide
  unfold Window
  omega

theorem service_translate (f : Frame ServiceCode m n) (small : Small va) :
    translatePA n 0 va = translatePA m 0 va := by
  have tables : Frame (SlotInit.pages 0) m n := f.mono fun _ h => .inl h
  have area : Inside (SlotInit.pages 0) (pte 0 va) 8 :=
    SlotInit.cell_inside 0 (p := 3+(dir va).val) (by have := small.dir_lt; omega) (idx va)
  rw [translatePA,translatePA,ite_eq_left small,ite_eq_left small,tables.load (n := 64) area]

theorem service_code (tree : UserState.Tree m 0) (f : Frame ServiceCode m n)
    (lo : 0x100000000 ≤ a) (hi : a < 0x102000007) :
    userMappedByte n a v 0 ↔ userMappedByte m a v 0 := by
  let va := bump a
  have eq : va.toNat = a := addr_nat (by omega)
  have low : 0x100000000 ≤ va.toNat := by omega
  have high : va.toNat < 0x102000007 := by omega
  have other := tree.frame (f.mono fun _ hp => Or.inl hp)
  have tr := service_translate (va := va) f ⟨low,by omega⟩
  have addr (wr : Bool) (p : Addr) :
      userByteAddress n 0 va.toNat wr p ↔ userByteAddress m 0 va.toNat wr p := by
    rw [translate_iff other,translate_iff tree,tr]
  rw [← eq]
  constructor
  · rintro ⟨wr,p,hit,read⟩
    have before := (addr wr p).mp hit
    have same := f p (.inr (service_address tree low high before))
    exact ⟨wr,p,before,same.symm.trans read⟩
  · rintro ⟨wr,p,hit,read⟩
    have same := f p (.inr (service_address tree low high hit))
    exact ⟨wr,p,(addr wr p).mpr hit,same.trans read⟩

variable [Kernel.Proofs.NetworkConfig]

theorem service_roles (tools : RoleInstalled w .tools y z) (core : RoleInstalled w .core z u)
    (d : Directory u q) (b : Handoff q t) : Frame ServiceCode y.ram t.ram := by
  refine (tools.frame.mono (fun _ hp => ServiceCode.other hp (r := .tools) (by decide))).trans ?_
  refine (core.frame.mono (fun _ hp => ServiceCode.other hp (r := .core) (by decide))).trans ?_
  refine (d.frame.mono ?_).trans (b.frame.mono ?_)
  · intro p hp
    have := ServiceCode.high hp
    unfold DirectoryKeep Window
    omega
  · intro p hp
    have := ServiceCode.high hp
    apply PipeKeep.high (by omega)
    unfold Window
    omega

end Kernel.Proofs.Direct.RoleLoader
