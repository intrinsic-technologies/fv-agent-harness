import Kernel.Proofs.FamilyWait4NoChild
import Kernel.Proofs.SysTransitionParkGuarded
import Kernel.Proofs.AssemblyFreeRole
import Kernel.Proofs.ScheduleRunParkDriver
import Kernel.Proofs.FamilyWait4PhysicalCase

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (VisitInvariant PassiveAccess FreeChange)
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {J : Addr → UInt8 → Prop} {b a c : PlatformState} {t : Nat} {o : StepObs} {i : Fin 16}

theorem keepR_away {p : Addr} (hp : PhysKeepR p) (v : Fin 16) :
    ¬ Direct.FamilyWait4.FreeWin v.val p := by
  rcases hp with (fk | row) | h | h | h | h | h
  · exact freeKeep_away fk v
  all_goals
    intro hw
    unfold Direct.FamilyWait4.FreeWin at hw
    rw [Direct.FamilyWait4.slot_toNat v.isLt] at hw
    have := v.isLt
  · have := row.bounds
    omega
  · unfold Window at h; omega
  · unfold Window at h; omega
  · rcases h with h | h <;> unfold Window at h <;> omega
  · unfold Kernel.Proofs.Direct.NetRun.BudgetBytes Window at h; omega
  · unfold Window at h; omega

variable [Kernel.Proofs.NetworkConfig]

theorem waitRaw
    (h : CodeCheck (fun _ => False) J w e sig (WithRx (WaitKcP C e sig)) t a c o) :
    CodeCheck (fun _ => False) J w e sig (WithRx (TameKc PhysKeepR e sig)) t a c o := by
  refine ⟨⟨h.1.1,⟨?_,h.1.2.2⟩⟩,h.2⟩
  rcases h.1.2.1 with tame | ⟨r,f⟩
  · exact ⟨fun q v mem hq => tame.1.1 q v mem hq.phys,tame.1.2⟩
  · exact ⟨fun q v mem hq => f.1.1.1 q v mem ⟨hq.phys,keepR_away hq r⟩,f.1.1.2⟩

theorem waitRoles (hb : Booted pin w e b)
    (edge : Edge e sig t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t))
    (hit : WaitParkTickP w e sig b C i t (traceWith e sig b t) (traceWith e sig b (t+1))
      (obsWith e sig b t)) :
    Frame ProcessRun.RoleBytes (traceWith e sig b t).cpu.external
        (traceWith e sig b (t+1)).cpu.external ∨
      ((NetRun.PidRun (traceWith e sig b) t → NetRun.PidRun (traceWith e sig b) (t+1)) ∧
        (VisitInvariant w e sig b t (traceWith e sig b t) →
          VisitInvariant w e sig b (t+1) (traceWith e sig b (t+1)))) := by
  obtain ⟨chk,park⟩ := hit
  rcases chk.1.2.1 with tame | ⟨r,f⟩
  · exact .inl (CodeCheck.roles hb.1 ⟨⟨chk.1.1,⟨tame.1,chk.1.2.2⟩⟩,chk.2⟩)
  · have step := (CodeCheck.control chk).1
    have fr := frameR hb.1 step (fun p v mem hp =>
      f.1.1.1 p v mem ⟨(PassiveR.keepR hp).phys,keepR_away (PassiveR.keepR hp) r⟩)
    have pid : Frame (Window 0x20d1f4 4) (traceWith e sig b t).cpu.external
        (traceWith e sig b (t+1)).cpu.external := fr.mono fun _ hp => .inr (.inl hp)
    have clock : Frame NanoTime.Sys.clockBytes (traceWith e sig b t).cpu.external
        (traceWith e sig b (t+1)).cpu.external := fr.mono fun _ hp => .inr (.inr (.inl hp))
    have update : FreeChange (traceWith e sig b t) (traceWith e sig b (t+1)) := by
      refine ⟨r,?_⟩
      rcases f.2.1 with ⟨old,clear⟩ | ⟨vacant,parent⟩
      · exact .inl ⟨clear,fun h1 => absurd (old.symm.trans h1) (by decide)⟩
      · exact .inr ⟨parent,vacant⟩
    exact .inr ⟨fun old => update.pid f.2.2 pid old,fun h =>
      (NetRun.DenialVisit.VisitInvariant.waitRelease hb edge park.1.2.2.2.2.1 park.1.2.1 step.priv.2
        f.2.1 f.2.2 pid clock h).2⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
