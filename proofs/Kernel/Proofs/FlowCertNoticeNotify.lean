import Kernel.Proofs.FlowCertNoticeCommand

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

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {h : Nat}

theorem Notice.publish (x : Notice h s t) (i : Ena.Input) (id code : Nat) :
    Notice h s (NicAdmin.publish i h id code t) := by
  have ext (u : Kernel.Proofs.Checked.Ena.Step cfg m) (pre : Notice h s u) :
      Notice h s (if i.adminExtended.toNat == 0 then u else
        putField u (slot h + 4) 2 i.adminExtended.toNat) := by
    split
    · exact pre
    · exact pre.field _ (by omega) (by omega)
  have head (u : Kernel.Proofs.Checked.Ena.Step cfg m) (pre : Notice h s u) :
      Notice h s {u with nic := {u.nic with adminHead := h+1}} :=
    ⟨pre.frame,pre.log,pre.tx,pre.produced,pre.link,pre.credits,pre.pending⟩
  dsimp only [NicAdmin.publish]
  refine head _ ?_
  refine Notice.field ?_ _ (by omega) (by omega)
  refine Notice.field ?_ _ (by omega) (by omega)
  refine ext _ ?_
  refine Notice.field ?_ _ (by omega) (by omega)
  refine Notice.field ?_ _ (by omega) (by omega)
  split <;> exact ⟨x.frame,x.log,x.tx,x.produced,x.link,x.credits,x.pending⟩

theorem oneNotice (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (aq depth : Nat) :
    Service.Shadow.Upon (Notice s.nic.adminHead s) (adminOne i aq enaAcqBase depth 32 s) := by
  simp only [adminOne]
  apply Service.Shadow.Upon.checked
  intro _
  apply Service.Shadow.Upon.input
  intro cmd _
  apply Service.Shadow.Upon.some
  let t := putField s (slot s.nic.adminHead + 4) 60 0
  let uncertain := decide (s.nic.adminHead ≥ 11) &&
    (i.badCommandId || i.badAdminFlags || i.badAdminPhase || i.adminExtended.toNat != 0)
  let v := if i.adminError != 0 || uncertain then (t,i.adminError.toNat)
    else adminCommand t cmd (slot s.nic.adminHead)
  have step : Notice s.nic.adminHead s t := (Notice.refl _ _).field _ (by omega) (by omega)
  refine Notice.publish (t := v.1) ?_ i (field cmd 0 2) v.2
  unfold v
  split
  · exact step
  · exact step.trans (Notice.operation _ _ _)

theorem noticeNext (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (base : regWord cfg s.ram Reg.acqBase 8 = 0x1602000)
    (depth : regWord cfg s.ram Reg.acqCaps 4 % 65536 = 32)
    (head : s.nic.adminHead = h) :
    Notice s.nic.adminHead s (adminNotify i s (h+1)) := by
  have count {d n : Nat} (step : advance s.nic.adminHead (h+1) d = some n) : n = 1 := by
    simp only [advance,head] at step
    obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp step
    have eq := Option.some.inj step
    rw [← eq]
    omega
  simp only [adminNotify,Id.run,pure,base,depth]
  split
  · exact .refl _ _
  split
  · exact .refl _ _
  split
  · rename_i n step
    rw [count step,consume]
    cases hit : adminOne _ _ _ _ _ _ with
    | none => exact .refl _ _
    | some t => exact (oneNotice s i _ _).out hit
  · exact .refl _ _

theorem notice (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (regs : NicBar.AdminRegs cfg s.ram) (head : s.nic.adminHead = h) (early : h < 11) :
    Notice s.nic.adminHead s (adminNotify i s (h+1)) := by
  rw [notifyResult dma regs head early]
  exact (oneNotice s i enaAqBase 32).getD (.refl _ _)

end Kernel.Proofs.Direct.FlowCert
