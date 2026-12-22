import Kernel.Proofs.SlotLinks

namespace Kernel.Proofs.Direct.SlotInit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

open SlotMap
variable {s : Fin 16} {x y : View}

def setup (s : Fin 16) (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore
    m (table s 0) (link s 1)) (table s 0 + 2048) 0x1a02023#64)
    (table s 1) 0x1a04023#64) (table s 1 + 16) 0x1a06023#64)
    (table s 1 + 24) 0x1a07023#64) (table s 1 + 32) (link s 2)

theorem setup_written {m : Ram} (h : cleared s 67 m) :
    Written s m (leaves s 0) (setup s m) := by
  rw [leaves_zero]
  have p := (blank_start h).write 0 (by decide) 0 (link s 1)
  have q := p.write 0 (by decide) 256 0x1a02023
  have r := q.write 1 (by decide) 0 0x1a04023
  have t := r.write 1 (by decide) 2 0x1a06023
  have u := t.write 1 (by decide) 3 0x1a07023
  have v := u.write 1 (by decide) 4 (link s 2)
  simp only [cell_0] at v
  exact v

theorem early {b a : Addr} {m : Ram} {v : Addr}
    (hi : b.toNat + 8 ≤ 0x1a01020)
    (lo : 0x1c10000 ≤ a.toNat) (endA : a.toNat + 8 ≤ 0x2090000) :
    memLoad (memStore m a v) b 64 = memLoad m b 64 :=
  read_past _ _ _ _ _ (by unfold Separate; omega)

theorem copy (h : Located s x y) (src : Source x.ram) (blank : cleared s 67 x.ram) :
    Cert 15 y (Leaf s x 0) := by
  have b0 := bounds s 0 (by decide)
  have b1 := bounds s 1 (by decide)
  have hi : memLoad x.ram 0x1a00800#64 64 = 0x1a02023#64 := src.hi.read
  have dir : memLoad x.ram 0x1a01000#64 64 = 0x1a04023#64 := src.dir.read
  have nic : memLoad x.ram 0x1a01010#64 64 = 0x1a06023#64 := src.nic.read
  have uart : memLoad x.ram 0x1a01018#64 64 = 0x1a07023#64 := src.uart.read
  have ok0 : Inside Workspace (table s 0) 8 := by
    simpa using (workspace s 0 (by decide)).sub 0 8 (by decide)
  have ok1 : Inside Workspace (table s 0 + 2048#64) 8 := by
    simpa using (workspace s 0 (by decide)).sub 2048 8 (by decide)
  have ok2 : Inside Workspace (table s 1) 8 := by
    simpa using (workspace s 1 (by decide)).sub 0 8 (by decide)
  have ok3 : Inside Workspace (table s 1 + 16#64) 8 := by
    simpa using (workspace s 1 (by decide)).sub 16 8 (by decide)
  have ok4 : Inside Workspace (table s 1 + 24#64) 8 := by
    simpa using (workspace s 1 (by decide)).sub 24 8 (by decide)
  have ok5 : Inside Workspace (table s 1 + 32#64) 8 := by
    simpa using (workspace s 1 (by decide)).sub 32 8 (by decide)
  have a : (table s 0 + 2048#64).toNat = (table s 0).toNat + 2048 :=
    addr_sum _ 2048 (by omega)
  have b : (table s 1 + 16#64).toNat = (table s 1).toNat + 16 :=
    addr_sum _ 16 (by omega)
  have d : (table s 1 + 24#64).toNat = (table s 1).toNat + 24 :=
    addr_sum _ 24 (by omega)
  have load0 : Inside Inputs 0x1a00800#64 8 := by direct_bounds
  have load1 : Inside Inputs 0x1a01000#64 8 := by direct_bounds
  have load2 : Inside Inputs 0x1a01010#64 8 := by direct_bounds
  have load3 : Inside Inputs 0x1a01018#64 8 := by direct_bounds
  apply Cert.atPc h.pc
  slot_copy [h.r0,h.r1,h.r2,h.r3,h.r6,h.r7,h.r8,h.r11,h.ram,early,hi,dir,nic,uart]
  apply Cert.done
  refine ⟨⟨?_,h.keep.trans ?_,?_,?_⟩,rfl,?_,?_,?_,?_,?_⟩
  · simp [h.r4]
  · slot_keeps
  · obtain ⟨_,he⟩ := h.flags
    simp only [he,Form.overwrite]
    exact ⟨_,rfl⟩
  · exact setup_written blank
  · simp [h.r0]
  · simp [h.r1]
  · simp [table]
  · simp [h.r3]
  · simp [bump]

end Kernel.Proofs.Direct.SlotInit
