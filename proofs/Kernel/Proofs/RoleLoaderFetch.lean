import Kernel.Proofs.RoleLoaderServiceEntry

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable Kernel.Spec.Elf
open UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {m n : Ram} {va : Addr} {v : UInt8} {w : InitialWorld}
  {x a y z u q t : View}

theorem fetch_pte (lo : 0x100000000 ≤ va.toNat) (hi : va.toNat < 0x102000007) :
    Inside (Window ((c6iMetalLayout.slotPml4 0).toNat + 0x3000) 0x10008) (pte 0 va) 8 := by
  have small : Small va := ⟨lo,by omega⟩
  have addr := small.pte_nat 0
  have ok := small.pte_write 0
  refine ⟨ok.1,ok.2.1,?_⟩
  intro p l u
  unfold Window
  omega

theorem fetch_leaf (before : UserState.Tree m 0) (after : UserState.Tree n 0)
    (frame : Frame (ProgramData 0) m n) (lo : 0x100000000 ≤ va.toNat)
    (hi : va.toNat < 0x102000007) (word : memLoad n (pte 0 va) 64 = memLoad m (pte 0 va) 64) :
    userMappedByte n va.toNat v 0 ↔ userMappedByte m va.toNat v 0 := by
  have small : Small va := ⟨lo,by omega⟩
  have tr : translatePA n 0 va = translatePA m 0 va := by
    rw [translatePA,translatePA,ite_eq_left small,ite_eq_left small,word]
  have addr (wr : Bool) (p : Addr) :
      userByteAddress n 0 va.toNat wr p ↔ userByteAddress m 0 va.toNat wr p := by
    rw [translate_iff after,translate_iff before,tr]
  constructor
  · rintro ⟨wr,p,hit,read⟩
    have prev := (addr wr p).mp hit
    have same := frame p (service_address before lo hi prev)
    exact ⟨wr,p,prev,same.symm.trans read⟩
  · rintro ⟨wr,p,hit,read⟩
    have same := frame p (service_address before lo hi hit)
    exact ⟨wr,p,(addr wr p).mpr hit,same.trans read⟩

variable [Kernel.Proofs.NetworkConfig]

theorem service_loaded (hw : valid w) (before : UserState.Tree m 0)
    (mapped : MappedRole w .service x a)
    (bytes : Frame (ProgramData 0) m a.ram)
    (words : Frame (Window ((c6iMetalLayout.slotPml4 0).toNat + 0x3000) 0x10008) m a.ram)
    (keep : Frame (ProgramKeep 0) a.ram y.ram)
    (tools : RoleInstalled w .tools y z) (core : RoleInstalled w .core z u)
    (d : Directory u q) (b : Handoff q t) (off : Nat) (len : off < 7) (value : UInt8) :
    userMappedByte t.ram (elfEntry w.elfService + off) value 0 ↔
      userMappedByte m (elfEntry w.elfService + off) value 0 := by
  refine (service_fetch hw mapped keep tools core d b off len value).trans ?_
  have bounds : 0x100000000 ≤ elfEntry w.elfService ∧ elfEntry w.elfService < 0x102000000 :=
    Role.entry_bounds .service hw
  let ip := bump (elfEntry w.elfService + off)
  have eq : ip.toNat = elfEntry w.elfService + off := addr_nat (by omega)
  have lo : 0x100000000 ≤ ip.toNat := by omega
  have hi : ip.toNat < 0x102000007 := by omega
  rw [← eq]
  exact fetch_leaf before (mapped.data.memory.toSlotMemory.tree 0) bytes lo hi (words.load (fetch_pte lo hi))

end Kernel.Proofs.Direct.RoleLoader
