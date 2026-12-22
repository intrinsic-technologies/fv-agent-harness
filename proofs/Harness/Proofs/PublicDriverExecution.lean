import Harness.Proofs.PublicTrafficObserver
import Harness.Spec.Agent.Device

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.Device
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement

open Disclosure
variable {σ : Type} {r : KernelRun} {n k : Nat}
variable {d : Driver σ} {m : Monitor σ} {p : Pulse} {ps : List Pulse}

theorem Tracks.take (h : Tracks d r n m ps) (k : Nat) :
    Tracks d r n m (ps.take k) := by
  induction h generalizing k with
  | nil => simp only [List.take_nil]; exact .nil
  | cons drive _ ih =>
    cases k with
    | zero => exact .nil
    | succ k => exact .cons drive (ih _)

theorem Tracks.recovers (h : Tracks d r n m ps)
    (mac : d.mac = r.world.deviceMac)
    (steps : ∀ i, n ≤ i → i < n + ps.length → StepOK r i)
    (report : d.report.Fits r (n + ps.length)) (sync : Synced m r n) :
    d.play m ps = (List.range' n ps.length).map r.obs := by
  induction h with
  | nil => rfl
  | @cons i b x xs drive tail ih =>
    simp only [List.length_cons] at steps report
    have ok := steps i (Nat.le_refl _) (by omega)
    obtain ⟨next,output⟩ := drive.tick ok mac (report.less (by omega : i + 1 ≤ _)) sync
    have rest := ih (fun j lo hi => steps j (by omega) (by omega)) (report.less (by omega)) next
    change (d.step b x).2 :: d.play (d.step b x).1 xs =
      r.obs i :: (List.range' (i+1) xs.length).map r.obs
    rw [rest]
    exact congrArg (· :: _) output

theorem startSync (initial : d.initial = Boot.reset r.world) : Synced d.init r 0 := by
  constructor
  · change Attached (r.state 0) d.initial
    rw [initial]
    exact Boot.launch r
  · rfl

theorem Tracks.all (h : Tracks d r 0 d.init ps) (mac : d.mac = r.world.deviceMac)
    (initial : d.initial = Boot.reset r.world) (steps : ∀ i < ps.length, StepOK r i)
    (report : d.report.Fits r ps.length) :
    d.render ps = observations r ps.length := by
  rw [observations,List.range_eq_range']
  exact h.recovers mac (by simpa only [Nat.zero_add] using fun i (_ : 0 ≤ i) => steps i)
    (by simpa only [Nat.zero_add] using report) (startSync initial)

theorem Controlled.all (h : Controlled d r ps) (kernel : Kernel) :
    d.render ps = observations r ps.length :=
  h.driver.all h.mac h.initial (fun i lt => stepOK kernel r i (h.covered.mono lt))
    (h.profile.fits kernel h.covered)

theorem Controlled.cut (h : Controlled d r ps) (k : Nat) :
    Controlled d r (ps.take k) := by
  have le : (ps.take k).length ≤ ps.length := by
    rw [List.length_take]
    exact Nat.min_le_right _ _
  exact ⟨h.mac,h.initial,fun i lt => h.profile i (Nat.lt_of_lt_of_le lt le),
    h.driver.take k,h.covered.mono le⟩

theorem Controlled.prefix (h : Controlled d r ps) (kernel : Kernel) (le : k ≤ ps.length) :
    d.render (ps.take k) = observations r k := by
  rw [(h.cut k).all kernel,List.length_take_of_le le]

theorem Controlled.event (h : Controlled d r ps) (kernel : Kernel) (lt : k < ps.length) :
    (d.render ps)[k]? = some (r.obs k) := by
  rw [h.all kernel,observations,List.getElem?_map,List.getElem?_range lt]
  rfl

end JobChannel.HTTPS.Agent.Device
