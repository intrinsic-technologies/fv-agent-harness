import Kernel.Proofs.FlowCertQueueReply

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Proofs.Checked.Ena NicAdmin
open scoped Service
openEnaInternals

variable {cfg : Ena.Config} {m : Ram}

theorem queuePublish (s : Kernel.Proofs.Checked.Ena.Step cfg m) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (i : Ena.Input) (h id code : Nat) :
    Frame (Window (slot h + 8) 56) s.ram (NicAdmin.publish i h id code s).ram := by
  have keep (t : Kernel.Proofs.Checked.Ena.Step cfg m) (before : Frame (Window (slot h + 8) 56) s.ram t.ram)
      {a n : Nat} (v : Nat) (lo : slot h ≤ a) (hi : a+n ≤ slot h + 8) :
      Frame (Window (slot h + 8) 56) s.ram (putField t a n v).ram := by
    obtain ⟨low,high⟩ := slot_range h
    have fit := slotFit h
    apply before.trans
    rw [(acq_field dma t v (by omega) (by omega)).2]
    intro p hp
    unfold Window at hp
    rw [peek_put _ _ _ _ _ (by omega),ite_eq_right (by omega)]
  have ext (t : Kernel.Proofs.Checked.Ena.Step cfg m) (before : Frame (Window (slot h + 8) 56) s.ram t.ram) :
      Frame (Window (slot h + 8) 56) s.ram (if i.adminExtended.toNat == 0 then t else
        putField t (slot h + 4) 2 i.adminExtended.toNat).ram := by
    split
    · exact before
    · exact keep t before _ (by omega) (by omega)
  dsimp only [NicAdmin.publish]
  refine keep _ ?_ _ (by omega) (by omega)
  refine keep _ ?_ _ (by omega) (by omega)
  refine ext _ ?_
  refine keep _ ?_ _ (by omega) (by omega)
  refine keep _ ?_ _ (by omega) (by omega)
  split <;> exact .refl _

theorem queueNotify {h : Nat} {cmd : ByteArray} {d : Ena.Device} {post : Ram → Prop}
    (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (regs : NicBar.AdminRegs cfg s.ram) (head : s.nic.adminHead = h)
    (early : h < 11) (openAQ : s.nic.ctrl.wedged = false)
    (bytes : AqBytes s.ram h (wire h cmd))
    (keep : ∀ {r r'}, post r → Frame (Window (slot h + 8) 56) r r' → post r')
    (effect : let u := putField s (slot h + 4) 60 0
              let v := adminCommand u (wire h cmd) (slot h)
              v.2 = 0 ∧ v.1.nic = d ∧ post v.1.ram) :
    let t := adminNotify i s (h+1)
    t.nic = completedDevice (if i.adminError != 0 then s.nic else d) i (h+1) ∧
      (t.nic.ctrl.failed = false → post t.ram) := by
  obtain ⟨dev,run⟩ := wireDevice (d := d) s i dma regs head early openAQ bytes ⟨effect.1,effect.2.1⟩
  refine ⟨dev,?_⟩
  intro clean
  have good : ¬rejected i i.adminError.toNat = true := by
    intro bad
    rw [dev,completedDevice,ite_eq_left bad] at clean
    contradiction
  simp only [rejected,Bool.or_eq_true,not_or] at good
  have zero : i.adminError = 0 := UInt8.toNat_inj.mp (by simpa using good.1.1.1.1)
  have eval := wireStep s i head early openAQ bytes
  dsimp only at eval
  rw [zero,show ((0:UInt8) != 0) = false by decide,ite_eq_right (by decide)] at eval
  have out := Option.some.inj (run.symm.trans eval)
  rw [out]
  exact keep effect.2.2 (queuePublish _ dma i h h _)

end Kernel.Proofs.Direct.FlowCert
