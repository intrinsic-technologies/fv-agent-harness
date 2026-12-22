import Kernel.Proofs.PrepMapAccept
import Kernel.Proofs.PrepMapCallsSites
import Kernel.Proofs.PrepMapCompareLift
import Kernel.Proofs.PrepMapNear
import Kernel.Proofs.PrepMapSafeReturn

namespace Kernel.Proofs.Direct.PrepMap.Meta
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {l : Loader} {o x : View} {s : Scan} {r : PhysRange}
variable {i a dest : Addr} {b : Bool}

structure Cursor (o : View) (pc i : Addr) (x : View) : Prop where
  ip : x.pc = pc
  ix : x.regs[1] = i
  keep : KeepsRegs [0,1,2] o.regs x.regs
  ram : x.ram = o.ram

theorem enterLoop (ip : o.pc = 0x20a722) (ax : o.regs[0] = 1) :
    PrepCert.Cert w l 5 o (Cursor o 0x20a742 0) := by
  apply PrepCert.Cert.atPc ip
  map_flag_near ip20a722 ip20a724 false to 0x20a72a
  · prep_regs [ax]
    rfl
  prep_step ip20a72a
  prep_step ip20a72c
  prep_jmp8 ip20a733 to 0x20a742
  refine .done ⟨rfl,?_,?_,rfl⟩
  · prep_regs []
  · intro j hj fresh
    simp at fresh
    obtain ⟨h0,h1,_⟩ := fresh
    prep_regs []
    simp [Ne.symm h0,Ne.symm h1]

def cell (i : Addr) := 0x123fff0 + (i <<< 3) + 0xffffffffffffff50

theorem compareLo (h : Cursor o 0x20a742 i x) (bp : o.regs[5] = 0x123fff0)
    (stack : Stack o.ram) (slot : Slot a) (addr : cell i = a)
    (st : Stored o.ram a r) (cond : condHolds 7 (cmpSpec (spanLo r) 0xfffff) = b)
    (jump : (if b then (0x20a74d#64)+2+(0xe6#8).signExtend 64 else 0x20a74d+2) = dest)
    (text : inText dest) :
    PrepCert.Cert w l 2 x (Cursor o dest i) := by
  have ea : x.regs[5] + (x.regs[1] <<< 3) + 0xffffffffffffff50 = a := by
    rw [h.keep 5 (by decide) (by decide),bp,h.ix]
    exact addr
  have lo := slot.1
  have hi := slot.2
  apply PrepCert.Cert.atPc h.ip
  refine .issue Compare.ip20a742.site ?_ ?_ fun _ =>
    ⟨show inText 0x20a74d by unfold inText; decide,trivial,?_⟩
  · rfl
  · change PrepCert.Read x.ram (x.regs[5] + (x.regs[1] <<< 3) + 0xffffffffffffff50) 4
    rw [ea,h.ram]
    exact (stack.slot (by omega) (by omega)).1
  refine branch ip20a74d b dest rfl ?_ jump text (.done ⟨rfl,h.ix,h.keep,h.ram⟩)
  change condHolds 7 (StatusFlags.ofRFLAGS
    ((cmpSpec (memLoad x.ram (x.regs[5] + (x.regs[1] <<< 3) + 0xffffffffffffff50) 32)
      0xfffff).store x.flags)) = b
  rw [StatusFlags.ofRFLAGS_store,ea,h.ram,st.lo]
  exact cond

theorem checkTop (h : Cursor o 0x20a756 i x)
    (cond : condHolds 3 (cmpSpec x.regs[14] x.regs[2]) = true) :
    PrepCert.Cert w l 2 x (Cursor o 0x20a735 i) := by
  apply PrepCert.Cert.atPc h.ip
  map_flag ip20a756 ip20a759 true to 0x20a735
  · prep_regs []
    exact cond
  exact .done ⟨rfl,h.ix,h.keep,h.ram⟩

theorem compareHi (h : Cursor o 0x20a74f i x) (bp : o.regs[5] = 0x123fff0)
    (conv : o.regs[14] = bump s.conventional) (stack : Stack o.ram)
    (slot : Slot a) (addr : cell i = a) (st : Stored o.ram a r)
    (cond : condHolds 3 (cmpSpec (bump s.conventional) ((spanHi r).setWidth 64)) = true) :
    PrepCert.Cert w l 3 x (Cursor o 0x20a735 i) := by
  have ea : x.regs[5] + (x.regs[1] <<< 3) + 0xffffffffffffff54#64 = a+4 := by
    rw [h.keep 5 (by decide) (by decide),bp,h.ix,← addr,cell,BitVec.add_assoc _ 0xffffffffffffff50 4]
    rfl
  have lo := slot.1
  have hi := slot.2
  have off := slot.off
  apply PrepCert.Cert.atPc h.ip
  refine .issue ip20a74f rfl ?_ fun _ =>
    ⟨show inText 0x20a756 by unfold inText; decide,trivial,?_⟩
  · change PrepCert.Read x.ram (x.regs[5] + (x.regs[1] <<< 3) + 0xffffffffffffff54#64) 4
    rw [ea,h.ram]
    exact (stack.slot (by omega) (by omega)).1
  refine checkTop ⟨rfl,?_,?_,h.ram⟩ ?_
  · prep_regs [h.ix]
  · intro j hj fresh
    have ne : 2 ≠ j := by simp at fresh; omega
    rw [← h.keep j hj fresh]
    prep_regs [ne]
  · have val : memLoad x.ram (x.regs[5] + (x.regs[1] <<< 3) + 0xffffffffffffff54#64) 32 =
        spanHi r := by rw [ea,h.ram,st.hi]
    have r14 := (h.keep 14 (by decide) (by decide)).trans conv
    prep_regs [val,r14]
    exact cond

def visitCost (r : PhysRange) : Nat :=
  if condHolds 7 (cmpSpec (spanLo r) 0xfffff) then 2 else 5

theorem visit (h : Cursor o 0x20a742 i x) (bp : o.regs[5] = 0x123fff0)
    (conv : o.regs[14] = bump s.conventional) (stack : Stack o.ram)
    (slot : Slot a) (addr : cell i = a) (st : Stored o.ram a r)
    (fits : FitsConventional s r) :
    PrepCert.Cert w l (visitCost r) x (Cursor o 0x20a735 i) := by
  rcases fits_loop fits with high | ⟨low,top⟩
  · rw [visitCost,high]
    exact compareLo h bp stack slot addr st high (by decide +kernel) (by unfold inText; decide)
  · rw [visitCost,low]
    refine (compareLo (dest := 0x20a74f) h bp stack slot addr st low
      (by decide +kernel) (by unfold inText; decide)).bind (k := 3) fun _ mid => ?_
    exact compareHi mid bp conv stack slot addr st top

theorem advance (h : Cursor o 0x20a735 i x) (cond : condHolds 4 (cmpSpec (i+1) 2) = b)
    (jump : (if b then (0x20a73c#64)+6+(0x1fb#32).signExtend 64 else 0x20a73c+6) = dest)
    (text : inText dest) :
    PrepCert.Cert w l 3 x (Cursor o dest (i+1)) := by
  apply PrepCert.Cert.atPc h.ip
  prep_step ip20a735 with [h.ix]
  prep_step ip20a738
  refine branchNear ip20a73c b dest rfl ?_ jump text (.done ⟨rfl,?_,?_,h.ram⟩)
  · rw [StatusFlags.ofRFLAGS_store]
    exact cond
  · prep_regs [h.ix]
  · intro j hj fresh
    have ne : 1 ≠ j := by simp at fresh; omega
    rw [← h.keep j hj fresh]
    prep_regs [ne]

end Kernel.Proofs.Direct.PrepMap.Meta
