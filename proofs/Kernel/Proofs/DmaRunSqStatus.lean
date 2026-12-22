import Kernel.Proofs.DmaRunOpen
import Kernel.Proofs.DmaRunNotify
import Kernel.Proofs.FlowCertAdminPublish
import Kernel.Proofs.EgressRunControl

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open EgressRun (txView adminPart prepared_view captured)
open NicAdmin (slot rejected publish publish_nic)
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device} {i : Ena.Input}

theorem sq_notify (dma : cfg.dma = c6iMetalLayout.nicDma) (regs : NicBar.AdminRegs cfg s.ram)
    (head : s.nic.adminHead = 11) (run : adminOne i enaAqBase enaAcqBase 32 32 s = some t) :
    adminNotify i s 12 = t := by
  cases wedge : s.nic.ctrl.wedged
  case true =>
    simp only [adminOne,wedge] at run
    cases run
  have skip : (0x400020 / 65536 != 64 || 0x400020 / 65536 != 64 ||
      !ringValid cfg 0x1601000 32 64 || !ringValid cfg 0x1602000 32 64) = false := by
    unfold ringValid Config.inDma Config.dmaEnd Config.dmaBase
    rw [dma]
    decide
  simp only [adminNotify,Id.run,pure,regs.aq,regs.acq,regs.aqCaps,regs.acqCaps,
    wedge,head,show 0x400020 % 65536 = 32 from rfl,skip,Bool.false_eq_true,
    ite_false,show min 32 32 = 32 by decide,show advance 11 12 32 = some 1 by decide]
  change consume (adminOne i enaAqBase enaAcqBase 32 32) s 1 = t
  rw [consume,run] <;> rfl

private def sq_exec (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : ByteArray) (i : Ena.Input) :=
  if i.adminError != 0 || (i.badCommandId || i.badAdminFlags || i.badAdminPhase ||
      i.adminExtended.toNat != 0) then (s,i.adminError.toNat)
  else adminCommand s cmd (slot 11)

private theorem sq_effect (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : ByteArray) (i : Ena.Input)
    (fields : DestroyFields .sq cmd) :
    let v := sq_exec s cmd i
    v.1.nic.ctrl.txTail = none ∨ (v.1 = s ∧ rejected i v.2 = true) := by
  unfold sq_exec
  split
  · rename_i error
    refine .inr ⟨rfl,?_⟩
    simp only [Bool.or_eq_true,bne_iff_ne] at error
    simp only [rejected,Bool.or_eq_true,bne_iff_ne]
    rcases error with code | (((id | flags) | phase) | ext)
    · exact .inl (.inl (.inl (.inl (fun eq => code (UInt8.toNat_inj.mp eq)))))
    · exact .inl (.inl (.inl (.inr id)))
    · exact .inl (.inl (.inr flags))
    · exact .inl (.inr phase)
    · exact .inr ext
  · obtain ⟨op,idx,dir⟩ := fields
    simp only [adminCommand,op]
    simp [destroySq,Id.run,pure,dir,idx,queue]
    split
    · split
      · exact .inr ⟨rfl,rfl⟩
      · exact .inl rfl
    · exact .inr ⟨rfl,rfl⟩

theorem sq_disposition (dma : cfg.dma = c6iMetalLayout.nicDma)
    (regs : NicBar.AdminRegs cfg s.ram) (head : s.nic.adminHead = 11)
    (cmd : ByteArray) (rd : readBytes s.ram (ringEntry enaAqBase 32 64 11) 64 = some cmd)
    (fields : DestroyFields .sq cmd) (openAQ : s.nic.ctrl.wedged = false) (i : Ena.Input) :
    let z := (adminNotify i s 12).nic
    z.ctrl.txTail = none ∨ (z.ctrl.txSqDestroyed = s.nic.ctrl.txSqDestroyed ∧
      z.adminHead = 12 ∧ z.ctrl.failed = true ∧ z.ctrl.adminTail = s.nic.ctrl.adminTail) := by
  let a := putField s (slot 11 + 4) 60 0
  let v := sq_exec a cmd i
  have clear : a.nic = s.nic := RunService.field_nic s _ _ _ _
  have run : adminOne i enaAqBase enaAcqBase 32 32 s =
      some (publish i 11 (field cmd 0 2) v.2 v.1) := by
    simp only [adminOne,openAQ,head,rd,bind,Option.bind_some,
      show decide (11 ≥ 11) = true by decide,Bool.true_and]
    rfl
  dsimp only
  rw [sq_notify dma regs head run,publish_nic dma]
  rcases sq_effect a cmd i fields with cancel | ⟨same,bad⟩
  · left
    split <;> exact cancel
  · change v.1 = a at same
    change rejected i v.2 = true at bad
    rw [ite_eq_left bad,same,clear]
    exact .inr ⟨rfl,rfl,rfl,rfl⟩

def SqPending (d : Ena.Device) : Prop :=
  (d.adminHead = 11 ∧ d.ctrl.adminTail = some 12) ∨
  (d.adminHead = 12 ∧ d.ctrl.failed = true)

theorem sq_status (dma : cfg.dma = c6iMetalLayout.nicDma)
    (regs : s.nic.ctrl.adminTail ≠ none → NicBar.AdminRegs cfg s.ram)
    (wait : Waiting cfg s.nic s.ram) (pending : SqPending s.nic) (i : Ena.Input)
    (openAQ : AdminOpen s.nic) :
    let z := (adminPart s i).nic
    z.ctrl.txTail = none ∨ (z.ctrl.txSqDestroyed = s.nic.ctrl.txSqDestroyed ∧ SqPending z) := by
  cases tail : s.nic.ctrl.adminTail with
  | none =>
    simp only [adminPart,tail]
    exact .inr ⟨trivial,pending⟩
  | some t =>
    obtain ⟨c,idx,_,cmd⟩ := wait t tail
    rcases pending with live | failed
    · have head := live.1
      have sq : c = .sq := by
        cases c with
        | sq => rfl
        | cq => exact False.elim ((by decide : (11 : Nat) ≠ 12) (head.symm.trans idx))
      subst c
      obtain ⟨data,rd,fields,_⟩ := destroy_read dma cmd
      have liveTail : s.nic.ctrl.adminTail ≠ none := by simp [tail]
      simp only [adminPart,live.2]
      split
      · let a := withCtrl s {s.nic.ctrl with adminTail := none}
        rcases sq_disposition (s := a) dma (regs liveTail) head data rd fields
          (openAQ liveTail) i with no | ⟨same,next,bad,_⟩
        · exact .inl no
        · exact .inr ⟨same,.inr ⟨next,bad⟩⟩
      · exact .inr ⟨rfl,.inl live⟩
    · dsimp only [Device.owedDestroy] at cmd
      have guard := (RxPost.passed cmd).1
      simp [failed.2] at guard

theorem prepared_sq (dma : cfg.dma = c6iMetalLayout.nicDma)
    (regs : d.ctrl.adminTail ≠ none → NicBar.AdminRegs cfg m)
    (quiet : barEvents cfg m = []) (read : d.ctrl.readRequest = none)
    (wait : Waiting cfg d m) (pending : SqPending d) (i : Ena.Input)
    (openAQ : AdminOpen d) :
    let z := (prepareService cfg d m i []).nic
    z.ctrl.txTail = none ∨ (z.ctrl.txSqDestroyed = d.ctrl.txSqDestroyed ∧ SqPending z) := by
  have start : captured cfg d m = beginStep cfg d m := by rw [captured,quiet]; rfl
  have same := prepared_view (cfg := cfg) (m := m) (d := d) i (by rw [start]; exact read)
  rw [start] at same
  rw [← quiet]
  let z := txView (EgressRun.prepared cfg d m i).nic
  change z.ctrl.txTail = none ∨ (z.ctrl.txSqDestroyed = d.ctrl.txSqDestroyed ∧ SqPending z)
  unfold z
  rw [same]
  exact sq_status (s := beginStep cfg d m) dma regs wait pending i openAQ

end Kernel.Proofs.Direct.DmaRun
