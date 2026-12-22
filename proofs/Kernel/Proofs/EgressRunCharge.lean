import Kernel.Proofs.EgressRunSlot

namespace Kernel.Proofs.Direct.SlotModel.EgressRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2600000

def frames (m : Ram) := memLoad m 0x62a988 64
def bytes (m : Ram) := memLoad m 0x62a990 64

def full (m : Ram) := condHolds 3 (cmpSpec (frames m) 1048576)
def borrow (m : Ram) := condHolds 2 (subSpec 1073741824 (bytes m)).2
def short (m : Ram) (len : Addr) := condHolds 2 (cmpSpec (1073741824 - bytes m) len)

structure Loaded (x y : View) : Prop where
  pc : y.pc = 0x207802
  ax : y.regs[0] = 0
  cx : y.regs[1] = bytes x.ram
  dx : y.regs[2] = frames x.ram
  si : y.regs[6] = 1073741824 - bytes x.ram
  r8 : y.regs[8] = mergeGPR 8 (setccSpec (borrow x.ram)) x.regs[8]
  regs : KeepsRegs [0,1,2,6,8] x.regs y.regs
  ram : y.ram = x.ram

theorem load {x : View} (ip : x.pc = 0x2077e4) : Cert 6 x (Loaded x) := by
  refine Cert.load64Rip ip2077e4 0x62a988 0x2077eb (by decide +kernel) rfl ip
    (by direct_bounds) ?_
  refine Cert.load64Rip ip2077eb 0x62a990 0x2077f2 (by decide +kernel) rfl rfl
    (by direct_bounds) ?_
  slot_step ip2077f2 with [Direct.EgressRun.limitLoad]
  slot_step ip2077f9 with [Direct.UserMap.sub64]
  slot_step ip2077fc with [PrepCert.Form.setByteX,Direct.PrepParams.byteWrite]
  slot_step ip207800 with []
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp
  · simp [bytes]
  · simp [frames]
  · simp [bytes]
  · simp [borrow,bytes]
  · intro j hj free
    simp at free
    obtain ⟨a0,a1,a2,a6,a8⟩ := free
    simp [Ne.symm a0,Ne.symm a1,Ne.symm a2,Ne.symm a6,Ne.symm a8]

def checks (x : View) :=
  if full x.ram then 2 else if borrow x.ram then 4 else 6

def denied (x : View) :=
  full x.ram || borrow x.ram || short x.ram x.regs[7]

structure Tested (x y : View) : Prop where
  pc : y.pc = if denied x then 0x20782e else 0x207815
  ax : y.regs[0] = 0
  cx : y.regs[1] = bytes x.ram
  dx : y.regs[2] = frames x.ram
  regs : KeepsRegs [0,1,2,6,8] x.regs y.regs
  ram : y.ram = x.ram

theorem test {x y : View} (h : Loaded x y) : Cert (checks x) y (Tested x) := by
  have di := h.regs 7 (by decide) (by decide)
  have pc : checks x = (if full x.ram then 0 else if borrow x.ram then 2 else 4) + 2 := by
    unfold checks
    split <;> first | rfl | split <;> rfl
  rw [pc]
  apply Cert.atPc h.pc
  slot_step ip207802 with [Direct.EgressRun.limitCmp,h.dx]
  refine Cert.jcc ip207809 0x20782e 0x20780b (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  change Cert _ ⟨if full x.ram then 0x20782e else 0x20780b,y.regs,_,y.ram⟩ _
  cases a : full x.ram
  · simp only [Bool.false_eq_true,ite_false]
    have count : (if borrow x.ram then 2 else 4) = (if borrow x.ram then 0 else 2) + 2 := by
      split <;> rfl
    rw [count]
    slot_step ip20780b with [PrepCert.Form.testBytesX,h.r8]
    refine Cert.jcc ip20780e 0x20782e 0x207810 (by decide +kernel) rfl (by decide) rfl ?_
    simp only [StatusFlags.ofRFLAGS_store]
    rw [Direct.EgressRun.test_setb]
    cases b : borrow x.ram
    · simp only [Bool.false_eq_true,ite_false]
      slot_step ip207810 with [h.si,di]
      refine Cert.jcc ip207813 0x20782e 0x207815 (by decide +kernel) rfl (by decide) rfl ?_
      simp only [StatusFlags.ofRFLAGS_store]
      apply Cert.done
      exact ⟨by simp only [denied,a,b,Bool.false_or]; rfl,h.ax,h.cx,h.dx,h.regs,h.ram⟩
    · simp only [ite_true]
      apply Cert.done
      exact ⟨by simp [denied,a,b],h.ax,h.cx,h.dx,h.regs,h.ram⟩
  · simp only [ite_true]
    apply Cert.done
    exact ⟨by simp [denied,a],h.ax,h.cx,h.dx,h.regs,h.ram⟩

theorem accepted {x : View} (ok : denied x = false) :
    (frames x.ram + 1).toNat = (frames x.ram).toNat + 1 ∧
    (bytes x.ram + x.regs[7]).toNat = (bytes x.ram).toNat + x.regs[7].toNat ∧
    (frames x.ram + 1).toNat ≤ 1048576 ∧ (bytes x.ram + x.regs[7]).toNat ≤ 1073741824 := by
  simp only [denied,Bool.or_eq_false_iff] at ok
  exact Direct.EgressRun.charge_bounds _ _ _ ok.1.1 ok.1.2 ok.2

end Kernel.Proofs.Direct.SlotModel.EgressRun
