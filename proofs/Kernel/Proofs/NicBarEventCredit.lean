import Kernel.Proofs.NicBarConfigBytes
import Kernel.Proofs.ServiceTailRegisters

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m : Ram} {head : Nat} {v : UInt32}

def AcceptHead (d : Ena.Device) (head : Nat) : Prop :=
  d.resetting = false ∧ d.ctrl.credits ≤ head + 16 ∧ head ≤ d.ctrl.produced ∧
  (d.ctrl.groups ≠ 0 ∨ d.ctrl.disabled = true)

theorem aenq_handle (s : Kernel.Proofs.Checked.Ena.Step cfg m) (ok : AcceptHead s.nic head)
    (sent : v.toNat = head + 16) (regs : AenqRegs cfg s.ram) :
    handle s ⟨Reg.aenqHead,v⟩ =
      withCtrl (setReg s Reg.aenqHead sentinel.toNat) {s.nic.ctrl with credits := head+16} := by
  let t := setReg s Reg.aenqHead sentinel.toNat
  have dev : t.nic = s.nic := (Service.Shadow.write s (off := Reg.aenqHead) (by decide) _).1
  have caps : regWord cfg t.ram Reg.aenqCaps 4 = 0x400010 :=
    (Service.Shadow.untouched s (off := Reg.aenqHead) (by decide) sentinel.toNat
      (k := Reg.aenqCaps) (by decide) (by decide)).reg.trans regs.caps
  let depth := regWord cfg t.ram Reg.aenqCaps 4 % 65536
  have size : depth = 16 := by unfold depth; rw [caps]
  change (if t.nic.resetting then t else
    if depth > 0 && t.nic.ctrl.credits ≤ v.toNat && depth ≤ v.toNat &&
        v.toNat ≤ t.nic.ctrl.produced + depth then
      withCtrl t {t.nic.ctrl with credits := v.toNat} else t) = _
  obtain ⟨normal,credits,produced,_⟩ := ok
  rw [dev,size,sent,normal]
  simp only [Bool.false_eq_true,ite_false,credits,show 16 ≤ head+16 by omega,
    show head+16 ≤ s.nic.ctrl.produced+16 by omega,decide_true]
  rfl

end Kernel.Proofs.Direct.NicBar
