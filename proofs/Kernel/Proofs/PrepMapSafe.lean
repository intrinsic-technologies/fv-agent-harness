import Kernel.Proofs.PrepMapSafeTests
import Kernel.Proofs.PrepMapSafeReturn

namespace Kernel.Proofs.Direct.PrepMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

variable {w : InitialWorld} {l : Loader} {x y : View} {r : PhysRange} {a ret : Addr}

namespace Safe

structure Written (x : View) (a : Addr) (r : PhysRange) (y : View) : Prop where
  pc : y.pc = 0x20ae9f
  ax : y.regs[0] = 1
  sp : y.regs[4] = 0x123fee0
  di : y.regs[7] = r.base
  si : y.regs[6].setWidth 32 = spanHi r
  keep : KeepsRegs [0,1,4,5,6] x.regs y.regs
  mem : y.ram = saveSpan x.ram x.regs[5] a r

theorem entry (safe : SafeSpan r) (pos : 0 < r.size) (slot : Slot a)
    (stack : Stack x.ram) (ip : x.pc = 0x20ae70) (sp : x.regs[4] = 0x123fee8)
    (dx : x.regs[2] = a) (di : x.regs[7] = r.base) (si : x.regs[6].setWidth 32 = spanLen r) :
    PrepCert.Cert w l 16 x (Written x a r) := by
  have lo := slot.1
  have hi := slot.2
  have off : (a + 4#64).toNat = a.toNat + 4 := slot.off
  apply PrepCert.Cert.atPc ip
  prep_step ip20ae70 with [sp]
  · exact stack.slot (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20ae71
  prep_step ip20ae74
  map_flag ip20ae76 ip20ae78 false to 0x20ae7a
  · prep_regs [si]
    exact nonempty safe pos _
  prep_step ip20ae7a with [lea32,leaSpec,di]
  map_flag ip20ae80 ip20ae86 false to 0x20ae88
  · prep_regs []
    exact span_base_check safe pos
  prep_step ip20ae88
  prep_step ip20ae8d with [sub32,di]
  map_flag ip20ae8f ip20ae91 false to 0x20ae93
  · prep_regs [si]
    exact span_room_check safe
  prep_step ip20ae93 with [add32,si,di]
  prep_step ip20ae95 with [di,dx]
  · exact (stack.store _ _).slot (by omega) (by omega)
  · exact PrepRam.stack_permit _ (by omega) (by omega)
  prep_step ip20ae97 with [dx]
  · exact ((stack.store _ _).store _ _).slot (by omega) (by omega)
  · exact PrepRam.stack_permit _ (by omega) (by omega)
  prep_step ip20ae9a
  refine .done ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · prep_regs []
  · prep_regs []
  · prep_regs [di]
  · prep_regs [spanHi,spanLo]
  · intro j hj fresh
    simp at fresh
    prep_regs []
    obtain ⟨h0,h1,h4,h5,h6⟩ := fresh
    simp [Ne.symm h0,Ne.symm h1,Ne.symm h4,Ne.symm h5,Ne.symm h6]
  · rfl

theorem exit (slot : Slot a) (stack : Stack x.ram) (text : inText ret)
    (saved : memLoad x.ram 0x123fee8 64 = ret)
    (state : Written x a r y) {z : View} (ready : Ready y z) :
    PrepCert.Cert w l 2 z (SafeReturn x a r ret) := by
  have keep : KeepsRegs [0,1,4,5,6] x.regs z.regs :=
    state.keep.trans (ready.keep.mono (by intro j hj; simp at hj ⊢; omega))
  have sp : z.regs[4] = 0x123fee0 :=
    (ready.keep 4 (by decide) (by decide)).trans state.sp
  have mem := ready.mem.trans state.mem
  rcases ready.pop with ip|ip
  · exact finish ip20aeb7 ip20aeb8 rfl slot stack text saved ip sp ready.ax keep mem
  · exact finish ip20aed7 ip20aed8 rfl slot stack text saved ip sp ready.ax keep mem

end Safe

theorem safe_span_cost (w : InitialWorld) (l : Loader)
    (safe : SafeSpan r) (pos : 0 < r.size) (slot : Slot a)
    (stack : Stack x.ram) (text : inText ret) (saved : memLoad x.ram 0x123fee8 64 = ret)
    (ip : x.pc = 0x20ae70) (sp : x.regs[4] = 0x123fee8)
    (dx : x.regs[2] = a) (di : x.regs[7] = r.base) (si : x.regs[6] = bump r.size) :
    PrepCert.Cert w l (16 + (Safe.cost r + 2)) x (SafeReturn x a r ret) := by
  have low : x.regs[6].setWidth 32 = spanLen r := by
    rw [si,bump,spanLen]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  refine (Safe.entry safe pos slot stack ip sp dx di low).bind fun y state => ?_
  exact (Safe.tests safe state.pc state.ax state.di state.si).bind fun _ ready =>
    Safe.exit slot stack text saved state ready

end Kernel.Proofs.Direct.PrepMap
