import Kernel.Proofs.PrepCert
import Kernel.Proofs.PrepJoinCpu
import Kernel.Proofs.PrepMsrSequence

namespace Kernel.Proofs.Direct.PrepMsr.Final
open X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

theorem movLen : PrepCert.Site 0x200371 (Form.move 0x48 0xd7) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    PrepCert.Form.move_local _ _,by decide +kernel,by decide,
    ⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

local macro "lowXor" : tactic => `(tactic|
  exact ⟨PrepCert.Form.xor32_ok _ rfl,PrepCert.Form.xor32_local _,
    by decide +kernel,by decide,⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩)

local macro "highXor" : tactic => `(tactic|
  exact ⟨PrepCert.Form.xor32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by decide,
    ⟨3,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩)

theorem zeroDX : PrepCert.Site 0x200374 (Form.xor32 0xd2) := by lowXor
theorem zeroSI : PrepCert.Site 0x200376 (Form.xor32 0xf6) := by lowXor
theorem zeroBX : PrepCert.Site 0x200378 (Form.xor32 0xdb) := by lowXor
theorem zeroBP : PrepCert.Site 0x20037a (Form.xor32 0xed) := by lowXor
theorem zero8 : PrepCert.Site 0x20037c (PrepCert.Form.xor32X 0x45 0xc0) := by highXor
theorem zero9 : PrepCert.Site 0x20037f (PrepCert.Form.xor32X 0x45 0xc9) := by highXor
theorem zero10 : PrepCert.Site 0x200382 (PrepCert.Form.xor32X 0x45 0xd2) := by highXor
theorem zero11 : PrepCert.Site 0x200385 (PrepCert.Form.xor32X 0x45 0xdb) := by highXor
theorem zero12 : PrepCert.Site 0x200388 (PrepCert.Form.xor32X 0x45 0xe4) := by highXor
theorem zero13 : PrepCert.Site 0x20038b (PrepCert.Form.xor32X 0x45 0xed) := by highXor
theorem zero14 : PrepCert.Site 0x20038e (PrepCert.Form.xor32X 0x45 0xf6) := by highXor
theorem zero15 : PrepCert.Site 0x200391 (PrepCert.Form.xor32X 0x45 0xff) := by highXor

def cleared (r : Vector Addr 32) : Vector Addr 32 :=
  let a := ((((r.set 7 r[2]).set 2 0).set 6 0).set 3 0).set 5 0
  let b := (((a.set 8 0).set 9 0).set 10 0).set 11 0
  (((b.set 12 0).set 13 0).set 14 0).set 15 0

def argument (len : Nat) : Vector Addr 32 :=
  ((Vector.replicate 32 (0#64)).set 4 (0x1240000#64)).set 7 (BitVec.ofNat 64 len)

theorem clear_regs (r : Vector Addr 32) (len : Nat) (upper : Upper r)
    (rsp : r[4] = 0x1240000) (rdx : r[2] = BitVec.ofNat 64 len) (rax : r[0] = 0)
    (rcx : r[1] = 0) : cleared r = argument len := by
  apply Vector.ext
  intro i hi
  have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ 16 ≤ i := by omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|high
  case inr =>
    have top : r[i] = 0 := upper ⟨i,hi⟩ high
    simp (disch := omega) [cleared,argument,top]
  all_goals simp [cleared,argument,rsp,rdx,rax,rcx]

theorem call_regs (len : Nat) :
    (argument len).set 4 0x123fff8 = PrepJoin.registers len := by
  change _ = ((Vector.replicate 32 (0#64)).set 4 (0x123fff8#64)).set 7 (BitVec.ofNat 64 len)
  apply Vector.ext
  intro i hi
  by_cases h : 4 = i
  · subst i
    simp [argument]
  · simp [argument,Vector.getElem_set,h]

theorem clear (w : InitialWorld) (l : Loader) (x : View) (ip : x.pc = 0x200371) :
    PrepCert.Cert w l 13 x (fun y => y.pc = 0x200394 ∧ y.ram = x.ram ∧
      y.regs = cleared x.regs ∧ clearStatusFlags y.flags = clearStatusFlags x.flags) := by
  apply PrepCert.Cert.atPc ip
  prep_step movLen
  prep_step zeroDX
  prep_step zeroSI
  prep_step zeroBX
  prep_step zeroBP
  prep_step zero8
  prep_step zero9
  prep_step zero10
  prep_step zero11
  prep_step zero12
  prep_step zero13
  prep_step zero14
  prep_step zero15
  refine .done ⟨rfl,rfl,?_,?_⟩
  · rfl
  · simp only [clearStatusFlags_store]

end Kernel.Proofs.Direct.PrepMsr.Final
