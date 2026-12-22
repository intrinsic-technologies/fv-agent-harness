import Kernel.Proofs.DmaRunAdminWrites
import Kernel.Proofs.DmaRunEventWrites
import Kernel.Proofs.NicBarConfigBytes
import Kernel.Proofs.RunServiceFields

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open NicBar (readPhase adminPhase eventSuffix AdminRegs AenqRegs)
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m}

def ReadTarget (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop :=
  s.nic.ctrl.readRequest = none ∨ regWord cfg s.ram Reg.mmioResp 8 = 0x1600000

def AcqTarget (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop :=
  s.nic.ctrl.adminTail = none ∨
    (regWord cfg s.ram Reg.acqBase 8 = 0x1602000 ∧
     regWord cfg s.ram Reg.acqCaps 4 % 65536 = 32)

def AenqTarget (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop :=
  AenqRegs cfg s.ram ∨ (s.nic.ctrl.pendingEvents = [] ∧
    (s.nic.ctrl.groups = 0 ∨ s.nic.ctrl.aenqConfigured = false))

structure ControlTargets (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) : Prop where
  read : ReadTarget s
  admin : AcqTarget (readPhase s i)
  event : AenqTarget (adminPhase (readPhase s i) i)

def ControlStore (a : Nat) : Prop :=
  (0x1600000 ≤ a ∧ a < 0x1600008) ∨
  (0x1602000 ≤ a ∧ a < 0x1602800) ∨
  (0x1607000 ≤ a ∧ a < 0x1607400)

theorem readless_tagged (s : Kernel.Proofs.Checked.Ena.Step cfg m) (request : Nat)
    (addr : regWord cfg s.ram Reg.mmioResp 8 = 0x1600000) :
    TaggedWrites s (readless s request) .other (fun a => 0x1600000 ≤ a ∧ a < 0x1600008) := by
  simp only [readless,addr]
  split
  · repeat' first
      | with_reducible apply TaggedWrites.field
      | with_reducible exact TaggedWrites.refl _
      | intro i h
      | omega
  · exact .refl _

theorem read_tagged (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (addr : ReadTarget s) :
    TaggedWrites s (readPhase s i) .other (fun a => 0x1600000 ≤ a ∧ a < 0x1600008) := by
  dsimp only [readPhase]
  split
  · rename_i request pending
    split
    · exact readless_tagged (withCtrl s {s.nic.ctrl with readRequest := none}) request
        (addr.resolve_left (by simp [pending]))
    · exact .refl _
  · exact .refl _

theorem acq_tagged (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (addr : AcqTarget s) :
    TaggedWrites s (adminPhase s i) .other (fun a => 0x1602000 ≤ a ∧ a < 0x1602800) := by
  dsimp only [adminPhase]
  split
  · rename_i tail pending
    split
    · obtain ⟨base,depth⟩ := addr.resolve_left (by simp [pending])
      exact admin_tagged (withCtrl s {s.nic.ctrl with adminTail := none}) i tail base depth
    · exact .refl _
  · exact .refl _

theorem read_writes (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (addr : ReadTarget s) :
    WritesIn s (readPhase s i) (fun a => 0x1600000 ≤ a ∧ a < 0x1600008) :=
  (read_tagged s i addr).writes

theorem acq_writes (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (addr : AcqTarget s) :
    WritesIn s (adminPhase s i) (fun a => 0x1602000 ≤ a ∧ a < 0x1602800) :=
  (acq_tagged s i addr).writes

theorem event_writes (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (addr : AenqTarget s) :
    WritesIn s (eventSuffix s i) (fun a => 0x1607000 ≤ a ∧ a < 0x1607400) := by
  rcases addr with regs | ⟨empty,no⟩
  · exact eventSuffix_writes s i dma regs
  rw [eventSuffix,NicBar.offerEvent_disabled _ _ no]
  simp only [NicBar.sendEvent,empty]
  exact .refl _

theorem control_writes (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (targets : ControlTargets s i) :
    WritesIn s (serviceControl s i) ControlStore := by
  rw [NicBar.control_split]
  apply ((read_writes s i targets.read).mono (fun _ ha => Or.inl ha)).trans
  apply ((acq_writes _ i targets.admin).mono (fun _ ha => Or.inr (Or.inl ha))).trans
  exact (event_writes _ i dma targets.event).mono (fun _ ha => Or.inr (Or.inr ha))

theorem WritesIn.bar {A : Nat → Prop} (h : WritesIn s t A)
    (below : ∀ a, A a → a < 0xa8000000) : Frame cfg.bar0Range.contains s.ram t.ram := by
  apply h.frame
  intro p ha hb
  exact Nat.not_lt_of_le (Nat.le_trans cfg.inPciHole.1 hb.1) (below _ ha)

theorem ControlTargets.registered (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (read : s.nic.ctrl.readRequest = none) (reg : AdminRegs cfg s.ram)
    (event : AenqRegs cfg s.ram) : ControlTargets s i := by
  have no : readPhase s i = s := by simp only [readPhase,read]
  have acq : AcqTarget s := .inr ⟨reg.acq,by rw [reg.acqCaps]⟩
  refine ⟨.inl read,by rw [no]; exact acq,?_⟩
  rw [no]
  exact .inl (event.beforeService ((acq_writes s i acq).bar (by intro a ha; omega)))

theorem ControlTargets.cold (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (addr : ReadTarget s) (admin : s.nic.ctrl.adminTail = none)
    (empty : s.nic.ctrl.pendingEvents = []) (off : s.nic.ctrl.aenqConfigured = false) :
    ControlTargets s i := by
  let r := readPhase s i
  have same : r.nic.ctrl.adminTail = none ∧ r.nic.ctrl.pendingEvents = [] ∧
      r.nic.ctrl.aenqConfigured = false := by
    simp only [r,readPhase]
    split
    · split
      · simp only [readless]
        split
        · simp only [RunService.field_nic]
          exact ⟨admin,empty,off⟩
        · exact ⟨admin,empty,off⟩
      · exact ⟨admin,empty,off⟩
    · exact ⟨admin,empty,off⟩
  have no : adminPhase r i = r := by simp only [adminPhase,same.1]
  refine ⟨addr,.inl same.1,?_⟩
  change AenqTarget (adminPhase r i)
  rw [no]
  exact .inr ⟨same.2.1,.inr same.2.2⟩

end Kernel.Proofs.Direct.DmaRun
