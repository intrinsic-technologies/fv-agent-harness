import Kernel.Proofs.FamilyVectorsPollNicSteps

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open Kernel.Proofs.Direct.SlotModel.StackCopy (SCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep WideKeep widen_kfree widen_klow)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {t ret : Addr} {xm z : View} {j : Nat} {m0 : Ram}

def NicReadyCall (t : Addr) (z z1 : View) : Prop :=
  z1.pc = 0x209690 ∧ NetRun.Ready.Caller (t-352) 0x2087b9 z1 ∧ KeepsRegs [0,1,2,3,4] z.regs z1.regs ∧
    z1.regs[4] = t - 352 ∧ z1.ram = memStore z.ram (t-352) (0x2087b9 : Addr)

abbrev NetAt (t ret : Addr) (xm : View) (j : Nat) (z : View) : Prop :=
  (LoopAt t ret xm j z ∧ j < (count xm).toNat) ∧ fdWord t j z.ram = 0x400

abbrev RxReturnedOrTesting (t ret : Addr) (xm : View) (j : Nat) (z' : View) : Prop :=
  ∃ z z1, NetAt t ret xm j z ∧ NicReadyCall t z z1 ∧
    (NetRun.Ready.Returned (t-352) 0x2087b9 z1 z' ∨ NetRun.Ready.AtTest (t-352) z1 z')

abbrev RxReturnedOrTested (t ret : Addr) (xm : View) (j : Nat) (z' : View) : Prop :=
  ∃ z z1, NetAt t ret xm j z ∧ NicReadyCall t z z1 ∧
    (NetRun.Ready.Returned (t-352) 0x2087b9 z1 z' ∨ ∃ z2, NetRun.Ready.AtTest (t-352) z1 z2 ∧
      z'.pc = 0x2096bc ∧ z'.regs = z2.regs ∧ z'.ram = z2.ram)

abbrev RxReadyReturned (t ret : Addr) (xm : View) (j : Nat) (z' : View) : Prop :=
  ∃ z z1, NetAt t ret xm j z ∧ NicReadyCall t z z1 ∧ NetRun.Ready.Returned (t-352) 0x2087b9 z1 z'

theorem low_nic (st : Stack t) {p : Addr} (hp : p.toNat < 0x1220000) : NicFrame t p :=
  ⟨st.far hp,by unfold Window; have := st.lo; omega⟩

theorem low_poll (st : Stack t) {i : Fin 16} {p : Addr} (hp : LowKeep i p) : pollFrame i t p :=
  ⟨by unfold offStack Window; have := st.lo; have := hp.1; omega,hp.2⟩

theorem loop_low (st : Stack t) {y0 : View} (fr0 : Frame (LowKeep 0) m0 xm.ram)
    (s : AtScan 0 t ret xm y0) (lp : LoopN t (count xm).toNat y0 j z) :
    Frame (LowKeep 0) m0 z.ram :=
  fr0.trans ((s.frame.mono fun _ hp => low_poll st hp).trans
    (lp.frame.mono fun _ hp => low_nic st hp.1))

theorem low_inside (st : Stack t) {q : Addr} (lo : 0x100000 ≤ q.toNat) (hi : q.toNat + 4 ≤ 0x1220000) :
    Inside (NicFrame t) q (32/8) :=
  ⟨by omega,lo,fun _ _ h => low_nic st (by omega)⟩

theorem t352 (st : Stack t) : 0x1220008 ≤ (t-352).toNat ∧ (t-352).toNat ≤ 0x1240000 := by
  have := st.shift352
  have := st.lo
  have := st.hi
  omega

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
