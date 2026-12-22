import Harness.Proofs.PipeCallEvents
import Harness.Proofs.ObserverRun
import Harness.Spec.Agent.PipesTape

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.Device
open Kernel.Spec Kernel.Spec.Platform Harness.Spec.Runtime
open Disclosure
variable {σ : Type} {r : KernelRun} {n k i : Nat}
variable {d : Driver σ} {m : Monitor σ} {p : Pulse} {ps : List Pulse}
variable {log : Pipes.Tape}

theorem known (ok : Pipes.Checked r k log n) (mark : passive k n log i) :
    Low.NoIssue r i := by
  obtain ⟨lo,hi,s⟩ := mark
  have rule := ok.privateSteps (i-k) (by omega) s
  rw [Nat.add_sub_of_le lo] at rule
  exact rule

theorem Script.tracks {skip : Nat → Prop} (h : Script d r skip i m ps)
    (kernel : Kernel) (facts : ∀ j, skip j → Low.NoIssue r j)
    (mac : d.mac = r.world.deviceMac) (report : d.report.Fits r (i + ps.length))
    (sync : Synced m r i) (covered : r.Covered (i + ps.length)) : Tracks d r i m ps := by
  induction h with
  | @privateStep i m x xs matched world noWrites silent more ih =>
    have drive : Driven (d.act m.state m.bus x) m.bus r i :=
      (facts i matched).driven sync world noWrites silent
    simp only [List.length_cons] at report covered
    have ok := stepOK kernel r i (covered.mono (by omega))
    have next := (drive.tick ok mac (report.less (by omega : i+1 ≤ _)) sync).1
    exact .cons drive (ih (report.less (by omega)) next (covered.mono (by omega)))
  | @device i m x xs drive _ ih =>
    simp only [List.length_cons] at report covered
    have ok := stepOK kernel r i (covered.mono (by omega))
    have next := (drive.tick ok mac (report.less (by omega : i+1 ≤ _)) sync).1
    exact .cons drive (ih (report.less (by omega)) next (covered.mono (by omega)))
  | nil => exact .nil

theorem Inputs.controlled (h : Inputs d r k n log ps) (kernel : Kernel)
    (ok : Pipes.Checked r k log n) : Controlled d r ps :=
  ⟨h.mac,h.initial,h.profile,h.steps.tracks kernel (fun _ => known ok) h.mac
    (by simpa only [Nat.zero_add] using h.profile.fits kernel h.covered) (startSync h.initial)
    (by simpa only [Nat.zero_add] using h.covered),h.covered⟩

end JobChannel.HTTPS.Agent.Device
