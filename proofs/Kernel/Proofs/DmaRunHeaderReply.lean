import Kernel.Proofs.DmaRunHeaderBody
import Kernel.Proofs.NicBarAdminRegs
import Kernel.Proofs.ServiceTailStage

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open NicAdmin (slot rejected)
open Service.Shadow (Upon)
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {h : Nat} {failed : Bool} {tail : Option Nat}

structure ReplyHeader (h id : Nat) (i : Ena.Input) (failed : Bool) (tail : Option Nat)
    (d : Ena.Device) (r : Ram) : Prop where
  head : d.adminHead = h+1
  tail : d.ctrl.adminTail = tail
  result : ∃ code < 256, AcqHeader r h i id code ∧ d.ctrl.failed = (rejected i code || failed)

theorem PreparedReply.publish (dma : cfg.dma = c6iMetalLayout.nicDma)
    (i : Ena.Input) (id : Nat) (small : h < 13) {v : Kernel.Proofs.Checked.Ena.Step cfg m × Nat}
    (p : PreparedReply h failed tail v) :
    let t := NicAdmin.publish i h id v.2 v.1
    ReplyHeader h id i failed tail t.nic t.ram := by
  have zero := p.1.zero
  rw [← bump_add] at zero
  have hdr := publish_header dma i h id v.2 v.1 small p.2 zero
  dsimp only
  rw [NicAdmin.publish_nic dma]
  refine ⟨rfl,?_,v.2,p.2,hdr,?_⟩
  · dsimp only
    split <;> exact p.1.pending
  · dsimp only
    cases bad : rejected i v.2
    · exact p.1.clean
    · rfl

theorem one_header (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input)
    (s : Kernel.Proofs.Checked.Ena.Step cfg m) (aq depth : Nat) (small : s.nic.adminHead < 13) :
    Upon (fun t => ∃ cmd, readBytes s.ram (ringEntry aq depth 64 s.nic.adminHead) 64 = some cmd ∧
      ReplyHeader s.nic.adminHead (field cmd 0 2) i s.nic.ctrl.failed s.nic.ctrl.adminTail
        t.nic t.ram) (adminOne i aq enaAcqBase depth 32 s) := by
  simp only [adminOne]
  apply Upon.checked
  intro _
  apply Upon.input
  intro cmd read
  apply Upon.some
  refine ⟨cmd,read,?_⟩
  let z := putField s (slot s.nic.adminHead+4) 60 0
  let bypass := i.adminError != 0 || decide (s.nic.adminHead ≥ 11) &&
      (i.badCommandId || i.badAdminFlags || i.badAdminPhase || i.adminExtended.toNat != 0)
  let v := if bypass then (z,i.adminError.toNat) else adminCommand z cmd (slot s.nic.adminHead)
  have init := clear_payload dma s s.nic.adminHead
  have body : PreparedReply s.nic.adminHead s.nic.ctrl.failed s.nic.ctrl.adminTail v := by
    dsimp only [v]
    split
    · exact ⟨init,i.adminError.toBitVec.isLt⟩
    · exact init.command cmd
  exact PreparedReply.publish dma i (field cmd 0 2) small body

theorem notify_header (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input)
    (s : Kernel.Proofs.Checked.Ena.Step cfg m) (bell : Nat) (small : s.nic.adminHead < 13)
    (regs : NicBar.AdminRegs cfg s.ram) (next : bell = s.nic.adminHead+1) :
    let t := adminNotify i s bell
    t = s ∨ ∃ cmd, readBytes s.ram (ringEntry enaAqBase 32 64 s.nic.adminHead) 64 = some cmd ∧
      ReplyHeader s.nic.adminHead (field cmd 0 2) i s.nic.ctrl.failed s.nic.ctrl.adminTail
        t.nic t.ram := by
  have count {d n : Nat} (step : advance s.nic.adminHead (s.nic.adminHead+1) d = some n) :
      n = 1 := by
    simp only [advance] at step
    obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp step
    have eq := Option.some.inj step
    rw [← eq]
    omega
  have cap : 0x400020 % 65536 = 32 := rfl
  simp only [adminNotify,Id.run,pure,next,regs.aq,regs.acq,regs.aqCaps,regs.acqCaps,cap]
  split
  · exact .inl rfl
  split
  · exact .inl rfl
  split
  · rename_i n step
    rw [count step,consume]
    cases hit : adminOne _ _ _ _ _ _ with
    | none => exact .inl rfl
    | some t => exact .inr ((one_header dma i s enaAqBase 32 small).out hit)
  · exact .inl rfl

end Kernel.Proofs.Direct.DmaRun
