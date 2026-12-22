import Kernel.Proofs.DmaRunAcqTick
import Kernel.Proofs.EgressRunRegisters

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
openEnaInternals

variable {cfg : Ena.Config} {m n : Ram} {d z : Ena.Device} {h : Nat}

theorem ReadId.frame (req : ReadId h m) (fr : Frame InputByte m n) : ReadId h n := by
  intro cmd read
  apply req
  refine Eq.trans ?_ read
  apply Service.read_agree
  intro j hj
  symm
  apply fr
  left
  change 0x1601000 ≤ (BitVec.ofNat 64 (0x1601000 + h%32*64+j)).toNat ∧
    (BitVec.ofNat 64 (0x1601000 + h%32*64+j)).toNat < 0x1601800
  rw [addr_nat (by omega)]
  omega

def AcqStep (d : Ena.Device) (m : Ram) (z : Ena.Device) (n : Ram) : Prop :=
  ∃ (cfg : Ena.Config) (i : Ena.Input) (a t : Kernel.Proofs.Checked.Ena.Step cfg m),
    cfg.dma = c6iMetalLayout.nicDma ∧ adminView a.nic = adminView d ∧
    Frame AcqArea m a.ram ∧ Notifying a i t ∧
    adminView z = adminView t.nic ∧ Frame AcqArea t.ram n ∧
    Frame InputByte m a.ram ∧ AcqTarget a ∧
    (∀ {cfg₀ : Ena.Config}, NicBar.AdminRegs cfg₀ m → NicBar.AdminRegs cfg a.ram)

private theorem admin_config {cfg₀ : Ena.Config} (regs : NicBar.AdminRegs cfg₀ m) :
    NicBar.AdminRegs cfg m := by
  have same (off len : Nat) : regWord cfg m off len = regWord cfg₀ m off len := by
    simp only [regWord,Service.bar_base]
  exact ⟨(same _ _).trans regs.aq,(same _ _).trans regs.acq,(same _ _).trans regs.aqCaps,
    (same _ _).trans regs.acqCaps,(same _ _).trans regs.mask⟩

theorem AcqStep.captured (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input)
    (f : Option ByteArray) (door : adminView (captureStep cfg d m).nic = adminView z)
    (safe : ∀ u ∈ barEvents cfg m, u.offset ≠ Reg.devCtl)
    (targets : ServiceTargets cfg d m i) :
    let io := applyBar0Writes cfg d m i
    let out := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f i
    AcqStep z m out.nic out.ram := by
  obtain ⟨a,t,_,view,mem,notify,same,fr,inputs,config,target⟩ := acq_tick dma i f d m targets
  refine ⟨cfg,i,a,t,dma,view.trans door,mem,notify,same,fr,inputs,target,?_⟩
  intro cfg₀ regs
  exact (admin_config regs).keep ((EgressRun.capture_config d safe).trans config)

theorem AcqStep.idle (st : AcqStep d m z n) (empty : d.ctrl.adminTail = none) :
    adminView z = adminView d ∧ Frame AcqArea m n := by
  obtain ⟨_,_,a,t,_,before,mem,notify,after,fr,_⟩ := st
  rcases notify with rfl | ⟨_,live,_⟩
  · exact ⟨after.trans before,mem.trans fr⟩
  · have eq := congrArg (fun x => x.ctrl.adminTail) before
    have tail : a.nic.ctrl.adminTail = none := eq.trans empty
    rw [tail] at live
    contradiction

theorem Answer.step (h0 : Answer h d m) (st : AcqStep d m z n) :
    Answer h z n ∧ Frame AcqArea m n := by
  obtain ⟨i,hdr⟩ := h0
  obtain ⟨eq,mem⟩ := st.idle hdr.tail
  exact ⟨Answer.frame ⟨i,hdr⟩ eq mem,mem⟩

def SingleAdmin (d : Ena.Device) : Prop :=
  ∀ tail, d.ctrl.adminTail = some tail → tail = d.adminHead + 1

theorem SingleAdmin.view (single : SingleAdmin d) (eq : adminView z = adminView d) :
    SingleAdmin z := by
  have tail : z.ctrl.adminTail = d.ctrl.adminTail := congrArg (fun x => x.ctrl.adminTail) eq
  have head := congrArg Ena.Device.adminHead eq
  change z.adminHead = d.adminHead at head
  intro v pending
  rw [head]
  exact single v (tail.symm.trans pending)

theorem Poll.step (p : Poll h d m) (st : AcqStep d m z n)
    (small : h < 13) (req : ReadId h m) (regs : NicBar.AdminRegs cfg m)
    (next : SingleAdmin d) : Poll h z n := by
  obtain ⟨_,i,a,t,dma,before,mem,notify,after,fr,inputs,_,keep⟩ := st
  have prior := p.frame before mem
  refine Poll.frame ?_ after fr
  rcases notify with rfl | ⟨tail,live,_,rfl⟩
  · exact prior
  · exact prior.notify dma small (req.frame inputs) i live (keep regs) (next.view before tail live)

end Kernel.Proofs.Direct.DmaRun
