import Kernel.Proofs.UserRunOutcome
import Kernel.Proofs.RunEdge
import Kernel.Proofs.Checked.OtherSlotStep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Execution Kernel.Spec.PageTable RunSecurity
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b c x y : PlatformState} {i : Fin 16} {t : BusCpu} {m : Ram}
  {S : Addr → Prop} {p : Addr}

theorem at_prefix (h : Resume.Boundary (RunPrefix I) w e sig b k c) :
    At (RunPrefix I) w e sig b k c := by
  have init := entry h.boot
  have time := h.inv.1.fold (fun j a => a.stepNum = j ∧ a.tsc = e.clock.sample j)
    ⟨init.step,init.ticks⟩ (fun _ _ _ _ prev step _ => step.clock prev.1 prev.2)
  exact ⟨h.boot,h.covered,h.atIndex,h.inv,h.intact,h.cfg,time.1,time.2⟩

theorem bar_prefix (h : Resume.Boundary (RunPrefix I) w e sig b k c) :
    Kernel.Proofs.Checked.Ena.barEvents c.nic.cfg c.cpu.external = [] := by
  refine h.inv.1.fold (fun _ a => Kernel.Proofs.Checked.Ena.barEvents a.nic.cfg a.cpu.external = [])
    (Service.no_events (Service.boot h.boot).image) ?_
  intro j a d o _ edge _
  obtain ⟨u,_,rfl,rfl⟩ := retired_iff.mp edge
  exact (Service.rearmed e (raiseSignal (sig j) a) u).events

omit [Kernel.Proofs.NetworkConfig] in
private theorem replaced (same : StatesAgreeOutside S x y) : replaceRam x y.cpu.external = y := by
  unfold replaceRam
  rw [same.1,same.2.1,same.2.2.1,same.2.2.2.1,same.2.2.2.2.1]

theorem Retired.forward (r : Retired w e sig k c i t) (h : At I w e sig b k c)
    (inc : ∀ p, S p → HiddenFromSlot Kernel.Spec.PinnedKernel.pinnedKernel i p)
    (same : StatesAgreeOutside S (raiseSignal (sig k) c) y)
    (back : SameBacking (raiseSignal (sig k) c).cpu.external y.cpu.external) :
    ∃ z, Kernel.Proofs.Checked.Platform.step e y = .next z (complete e (raiseSignal (sig k) c) t).2 ∧
      StatesAgreeOutside S (complete e (raiseSignal (sig k) c) t).1 z := by
  have eq : AgreeOutside S y.cpu.external (raiseSignal (sig k) c).cpu.external :=
    fun p hp => (same.2.2.2.2.2 p hp).symm
  obtain ⟨u,step,pair⟩ := r.compare
    (visible (i := i) (fun p hp => .inl (inc p hp)) (fun p => (back p).symm) eq)
  rw [replaced same] at step
  have rel := complete_local same (pair.toReplay.busAgree eq)
    (fun p hp => hidden_disjoint h.boot.1 p (inc p hp)) (DmaRun.at_locality h _)
  exact ⟨_,rel.1.symm ▸ step.retire,rel.2⟩

theorem Retired.respects (r : Retired w e sig k c i t) (h : At I w e sig b k c)
    (inc : ∀ p, S p → HiddenFromSlot Kernel.Spec.PinnedKernel.pinnedKernel i p)
    (back : SameBacking m (raiseSignal (sig k) c).cpu.external)
    (eq : AgreeOutside S m (raiseSignal (sig k) c).cpu.external) :
    StepResultAgreesOutside S (Kernel.Proofs.Checked.Platform.step e (raiseSignal (sig k) c))
      (Kernel.Proofs.Checked.Platform.step e (replaceRam (raiseSignal (sig k) c) m)) := by
  obtain ⟨d,step,same⟩ := r.forward h inc (replacement eq) (fun p => (back p).symm)
  rw [r.step.retire,step]
  exact ⟨rfl,same⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem payload_hidden (hw : valid w) (p : Addr) (key : w.inPayload 3 p) :
    HiddenFromSlot Kernel.Spec.PinnedKernel.pinnedKernel i p := by
  have bound := (payload_iff hw _ p).mp key
  have size := (key_length hw).2.1
  refine .inl (.inr (.inr (.inl ?_)))
  change 0x100000000 ≤ p.toNat ∧ p.toNat < 47 * 2^30
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem private_slot (hit : privatePage.contains p) : (c6iMetalLayout.slotRange 0).contains p := by
  have bound := privatePage_layout.2.1
  change privatePage.base.toNat ≤ p.toNat ∧ p.toNat < privatePage.base.toNat + 4096 at hit
  exact ⟨Nat.le_trans bound.2.1 hit.1,Nat.lt_of_lt_of_le hit.2 bound.2.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem other_hidden (ne : i ≠ 0) (p : Addr) (hit : (c6iMetalLayout.slotRange 0).contains p) :
    HiddenFromSlot Kernel.Spec.PinnedKernel.pinnedKernel i p := .inl (.inr (.inr (.inr ⟨0,ne.symm,hit⟩)))

omit [Kernel.Proofs.NetworkConfig] in
theorem Attempt.private_gap (h : Attempt w e sig k c i) (ne : i ≠ 0) :
    GapIndependent e (raiseSignal (sig k) c) privatePage.contains :=
  h.gaps fun p hit => .inl (other_hidden ne p (private_slot hit))

omit [Kernel.Proofs.NetworkConfig] in
theorem Attempt.service_gap (h : Attempt w e sig k c i) (ne : i ≠ 0) :
    GapIndependent e (raiseSignal (sig k) c) (c6iMetalLayout.slotRange 0).contains :=
  h.gaps fun p hit => .inl (other_hidden ne p hit)

theorem Retired.other_slot (r : Retired w e sig k c i t) (h : At I w e sig b k c)
    (slot : UserState.OnSlot i c) : Kernel.Proofs.Checked.OtherSlotStep e (raiseSignal (sig k) c) := by
  intro j active ne m back eq
  have eij := Option.some.inj ((slot.raise (sig k)).active.symm.trans active)
  subst j
  refine ⟨r.respects h (fun p hit => other_hidden ne p (private_slot hit)) back eq,?_⟩
  obtain ⟨_,alt,pair⟩ := r.compare (visible (i := i)
    (fun p hp => .inl (other_hidden ne p (private_slot hp))) back eq)
  exact ⟨_,_,r.step.ram,alt.ram,(pair.toReplay.busAgree eq).ram⟩

theorem Retired.protected_step (r : Retired w e sig k c i t) (h : At I w e sig b k c)
    (ne : i ≠ 0) : Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) c) := by
  refine ⟨r.stores.other (w := w) h.boot.1 ne.symm,?_,?_⟩
  · intro d o edge
    obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (edge.symm.trans r.step.retire)
    rw [(raised_fields (sig k) c).2.2.2.2.1]
    exact fun p hp => r.full_frame h p (.inr (.inr (.inr (.inr ⟨0,ne.symm,hp⟩))))
  · intro m back eq
    obtain ⟨_,alt,pair⟩ := r.compare (visible (i := i)
      (fun p hp => .inl (other_hidden ne p hp)) back eq)
    exact ⟨r.respects h (other_hidden ne) back eq,_,_,r.step.ram,alt.ram,
      (pair.toReplay.busAgree eq).ram⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Retired.control (r : Retired w e sig k c i t) (hw : valid w) :
    RunControl (complete e (raiseSignal (sig k) c) t).1 :=
  ⟨(r.preserved hw).text,r.masked⟩

theorem Retired.edge (r : Retired w e sig k c i t)
    (h : Resume.Boundary (RunPrefix I) w e sig b k c) (user : c.cpu.CPL = 3)
    (round : Resume.Delivered c (complete e (raiseSignal (sig k) c) t).1 →
      ∃ z o, Resume.RoundTrip w e sig k c (complete e (raiseSignal (sig k) c) t).1 z
        (complete e (raiseSignal (sig k) c) t).2 o) :
    RunEdge w e sig k c (complete e (raiseSignal (sig k) c) t).1
      (complete e (raiseSignal (sig k) c) t).2 := by
  have cfg := (congrArg NicState.cfg (raised_fields (sig k) c).1).trans h.cfg
  have init := entry h.boot
  have frame := (r.preserved h.boot.1).frame.trans (device_frame_on r.step.retire r.step.ram
    (cfg.symm ▸ init.dma) (cfg.symm ▸ init.bar) (fixed_disjoint h.boot.1))
  refine ⟨?_,frame,r.ports,fun _ _ _ => mmio_empty h.boot.1 (bar_prefix h) r.writes,
    round,fun _ same back _ => r.forward (at_prefix h) (payload_hidden h.boot.1) same back⟩
  intro kernel
  rw [user] at kernel
  contradiction

theorem Retired.ordinary_edge (r : Retired w e sig k c i t)
    (h : Resume.Boundary (RunPrefix I) w e sig b k c) (slot : UserState.OnSlot i c)
    (carry : (raiseSignal (sig k) c).cpu.Event_Blocked.NMI_BLOCKED = false →
      t.Event_Blocked.NMI_BLOCKED = false) :
    RunEdge w e sig k c (complete e (raiseSignal (sig k) c) t).1
      (complete e (raiseSignal (sig k) c) t).2 := by
  refine r.edge h slot.user.cpl ?_
  rintro ⟨free,blocked⟩
  change t.Event_Blocked.NMI_BLOCKED = true at blocked
  rw [(raised_fields (sig k) c).2.2.2.2.2.2.2.2.1] at carry
  rw [carry free] at blocked
  contradiction

end Kernel.Proofs.Direct.UserRun
