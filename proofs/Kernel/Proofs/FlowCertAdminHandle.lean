import Kernel.Proofs.NicBarControlWords

namespace Kernel.Proofs.Direct.FlowCert
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m : Ram}

def armAdmin (d : Ena.Device) (tail : Nat) : Ena.Device :=
  {d with ctrl := {d.ctrl with adminTail := some tail}}

theorem adminSentinel (s : Kernel.Proofs.Checked.Ena.Step cfg m) (regs : NicBar.AdminRegs cfg s.ram) :
    NicBar.AdminRegs cfg (setReg s Reg.aqDb sentinel.toNat).ram :=
  regs.keep ((NicBar.control_write s sentinel.toNat (off := Reg.aqDb)
    (by unfold NicBar.OtherWord; decide)).mono fun _ hp => .inl hp)

theorem adminCapture (s : Kernel.Proofs.Checked.Ena.Step cfg m) (v : UInt32) (idle : s.nic.resetting = false)
    (free : s.nic.ctrl.adminTail = none) (openAQ : s.nic.ctrl.wedged = false) :
    let a := setReg s Reg.aqDb sentinel.toNat
    handle s ⟨Reg.aqDb,v⟩ = withCtrl a {a.nic.ctrl with adminTail := some v.toNat} := by
  let a := setReg s Reg.aqDb sentinel.toNat
  have nic : a.nic = s.nic :=
    (Service.Shadow.write s (off := Reg.aqDb) (by decide) sentinel.toNat).1
  change (if a.nic.resetting then a else
    if !a.nic.ctrl.wedged && a.nic.ctrl.adminTail.isNone then
      withCtrl a {a.nic.ctrl with adminTail := some v.toNat}
    else a) = _
  rw [nic,idle,openAQ,free]
  rfl

theorem adminHandle (s : Kernel.Proofs.Checked.Ena.Step cfg m) (v : UInt32) (idle : s.nic.resetting = false)
    (free : s.nic.ctrl.adminTail = none) (regs : NicBar.AdminRegs cfg s.ram)
    (openAQ : s.nic.ctrl.wedged = false) :
    let t := handle s ⟨Reg.aqDb,v⟩
    t.nic = armAdmin s.nic v.toNat ∧ NicBar.AdminRegs cfg t.ram := by
  have nic := (Service.Shadow.write s (off := Reg.aqDb) (by decide) sentinel.toNat).1
  dsimp only
  rw [adminCapture s v idle free openAQ]
  refine ⟨?_,adminSentinel s regs⟩
  simp only [withCtrl,armAdmin,nic]

end Kernel.Proofs.Direct.FlowCert
