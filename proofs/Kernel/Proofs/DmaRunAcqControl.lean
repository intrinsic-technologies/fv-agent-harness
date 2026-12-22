import Kernel.Proofs.DmaRunAcqFrame
import Kernel.Proofs.DmaRunQuietIo

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open NicBar (readPhase adminPhase offerEvent eventSuffix ConfigBytes)
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t u : Kernel.Proofs.Checked.Ena.Step cfg m}

structure AcqSame (s t : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  view : adminView t.nic = adminView s.nic
  mem : Frame AcqArea s.ram t.ram

private theorem read_view (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) :
    adminView (readPhase s i).nic = adminView s.nic := by
  dsimp only [readPhase]
  split
  · split
    · simp only [readless]
      split
      · simp only [RunService.field_nic]
        rfl
      · rfl
    · rfl
  · rfl

private theorem event_view (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) :
    adminView (eventSuffix s i).nic = adminView s.nic := by
  have offer : adminView (offerEvent s i).nic = adminView s.nic := by
    dsimp only [offerEvent]
    repeat' first | with_reducible rfl | split
    all_goals rfl
  unfold eventSuffix
  rcases send_effect (offerEvent s i) i with eq | ⟨_,_,eq⟩ <;> rw [eq] <;> exact offer

def Notifying (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (t : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop :=
  t = s ∨ ∃ tail, s.nic.ctrl.adminTail = some tail ∧ i.adminReady = true ∧
    t = adminNotify i (withCtrl s {s.nic.ctrl with adminTail := none}) tail

theorem acq_control (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (targets : ControlTargets s i) :
    ∃ a t, AcqSame s a ∧ Notifying a i t ∧ AcqSame t (serviceControl s i) ∧
      Frame InputByte s.ram a.ram ∧ Frame ConfigBytes s.ram a.ram ∧ AcqTarget a := by
  let a := readPhase s i
  let t := adminPhase a i
  have event : Notifying a i t := by
    dsimp only [t,adminPhase]
    split
    · rename_i tail pending
      split
      · exact .inr ⟨tail,pending,by assumption,rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  have before := read_writes s i targets.read
  have after := event_writes t i dma targets.event
  rw [NicBar.control_split]
  refine ⟨a,t,⟨read_view _ _,before.frame ?_⟩,event,⟨event_view _ _,after.frame ?_⟩,
    before.frame ?_,before.frame ?_,targets.admin⟩
  · intro p low hit
    have lo : 0x1602000 ≤ p.toNat := hit.1
    omega
  · intro p high hit
    have hi : p.toNat < 0x1602800 := hit.2
    omega
  · intro p low hit
    unfold InputByte at hit
    omega
  · intro p low hit
    unfold ConfigBytes Window at hit
    omega

end Kernel.Proofs.Direct.DmaRun
