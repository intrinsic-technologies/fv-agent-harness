import Kernel.Proofs.ProcessSwitchWaitIssue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.Kill (Family stateWord pidWord parentWord role_words)
open SlotModel.SysTransition (AtDispatchEntry Fresh GuardBytes)
open ProcessRun (field field_load lm RoleBytes)
open RunGuardCold (ParkHandler ParkOutside)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c x : PlatformState} {i v : Fin 16} {k j t n first : Nat} {ret ip pid : Addr}
  {u : Option (Fin 16)} {idle flag : Bool} {d z : View} {m r : Ram}

theorem familyAt (boot : Booted pin w e b) (cov : CoveredPrefix e sig b t)
    (seen : ∃ k ≤ t, (traceWith e sig b k).cpu.CPL = 3) (actual : traceWith e sig b t = a) :
    Family a.cpu.external := by
  subst a
  exact (ProcessBoundary.family.work.physical.cut boot cov seen).2.1.1.1.family

omit [Kernel.Proofs.NetworkConfig] in
theorem LiveTarget.ofUnique (pos : 0 < pid.toNat) (small : pid.toNat < 2^31)
    (live : Transport.live lm a v) (par : field a v 696 = field a i lm.procPidOff)
    (eq : (field a v lm.procPidOff).toNat = pid.toNat)
    (unique : ∀ s q, stateWord a.cpu.external s ≠ 0 → stateWord a.cpu.external q ≠ 0 →
      pidWord a.cpu.external s = pidWord a.cpu.external q → s = q) :
    LiveTarget a.cpu.external i v pid := by
  apply LiveTarget.ofFields pos small live par eq
  intro s zombie _ same
  have st (p : Fin 16) : stateWord a.cpu.external p = (field a p lm.procStateOff).toBitVec :=
    field_load a p (off := 688) (by decide)
  have idEq (p : Fin 16) : pidWord a.cpu.external p = (field a p lm.procPidOff).toBitVec :=
    field_load a p (off := 692) (by decide)
  apply unique
  · exact fun zero => (by decide : (3 : BitVec 32) ≠ 0)
      (((st s).trans (congrArg UInt32.toBitVec zombie)).symm.trans zero)
  · intro zero
    rcases live with run | blocked
    · exact (by decide : (1 : BitVec 32) ≠ 0)
        (((st v).trans (congrArg UInt32.toBitVec run)).symm.trans zero)
    exact (by decide : (2 : BitVec 32) ≠ 0)
      (((st v).trans (congrArg UInt32.toBitVec blocked)).symm.trans zero)
  · exact (idEq s).trans ((congrArg UInt32.toBitVec same).trans (idEq v).symm)

omit [Kernel.Proofs.NetworkConfig] in
theorem LiveTarget.frame (h : LiveTarget m i v pid) (fr : Frame RoleBytes m r) :
    LiveTarget r i v pid := by
  obtain ⟨st,who,parent⟩ := role_words fr v
  refine ⟨h.specific,st.symm ▸ h.live,parent.trans (h.parent.trans (role_words fr i).2.1.symm),
    who.trans h.target,?_⟩
  intro q dead same equal
  obtain ⟨sq,iq,pq⟩ := role_words fr q
  exact h.unique q (sq.symm.trans dead)
    (pq.symm.trans (same.trans (role_words fr i).2.1)) (iq.symm.trans (equal.trans who))

theorem LiveTarget.handler
    (h : LiveTarget (traceWith e sig b j).cpu.external i v pid)
    (entry : AtDispatchEntry w e sig b j i ip k c)
    (fresh : Fresh i (view c) d) (hd : SlotModel.SysTransition.Handler d 24 0x200cae z)
    (mt : Matches z (view a)) : LiveTarget a.cpu.external i v pid := by
  have pre := RunGuardCold.Fresh.toEntry fresh hd mt
  apply h.frame
  intro p hp
  have guard : GuardBytes p := .inr hp
  exact (pre p ⟨guard.input,guard.outside i⟩).trans (entry.frame p guard.input)

theorem LiveTarget.retry (target : LiveTarget x.cpu.external i v pid)
    (h : ParkHandler w e sig b u ret idle first n flag k x t a) :
    LiveTarget a.cpu.external i v pid := by
  apply target.frame
  refine h.outside.mono ?_
  intro p hp
  apply ParkOutside.dispatch idle
  refine ⟨GuardBytes.input (.inr hp),?_⟩
  obtain ⟨q,field⟩ := hp
  have := q.isLt
  unfold Window at field ⊢
  omega

end Kernel.Proofs.Direct.ProcessSwitch
