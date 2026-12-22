import Kernel.Proofs.AssemblyVisitBacking
import Kernel.Proofs.AssemblyServiceParent
import Kernel.Proofs.AssemblyServiceWait
import Kernel.Proofs.AssemblyBootArmed
import Kernel.Proofs.AssemblyPark

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open ProcessRun (field lm field_load role_eq RoleBytes)
open SlotModel.SysTransition (SavedFrame procWord)
open SlotModel.Schedule (roundSlot)
open RunGuardCold (ParkEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j first n : Nat} {v : Fin 16} {o : StepObs}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {H : Invariant}

theorem ServiceWait.kernel (h : ServiceWait (traceWith e sig b) k)
    (cv : CoveredPrefix e sig b k) (act : traceWith e sig b k = x)
    (path : Span e sig (PhysicalTick H w e sig b) k x j y)
    (endPriv : y.cpu.CPL = 0)
    (keep : field y 0 lm.procStateOff = 2 →
      field x 0 lm.procStateOff = 2 ∧ Frame (SavedFrame 0) x.cpu.external y.cpu.external) :
    ServiceWait (traceWith e sig b) j := by
  obtain ⟨_,post,steps⟩ := path.traced act cv
  have le : k ≤ j := path.fold (fun t _ => k ≤ t) (Nat.le_refl k)
    fun _ _ _ _ prev _ _ => Nat.le.step prev
  apply h.carry le
  · intro t lo hi user
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · rw [post,endPriv] at user
      contradiction
    rw [(steps t (Nat.le_of_lt lo) lt).priv] at user
    contradiction
  rw [act,post]
  exact keep

structure ServiceCut (s : TraceStates) (k : Nat) : Prop where
  wait : ServiceWait s k
  parent : ServiceParent (s k).cpu.external

theorem ServiceCut.firstUser (hb : Booted pin w e b) (src : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k) :
    ServiceCut (traceWith e sig b) k := ⟨.first hb src,.first hb src⟩

theorem serviceRoleFrame (log : UserRun.UserEdge w e sig b v k x y o) :
    Frame RoleBytes x.cpu.external y.cpu.external := by
  apply log.frame.mono
  rintro p ⟨i,hp⟩
  left
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
  unfold Window at hp
  omega

theorem ServiceCut.user (h : ServiceCut (traceWith e sig b) k)
    (live : field (traceWith e sig b k) v lm.procStateOff = 1)
    (log : UserRun.UserEdge w e sig b v k (traceWith e sig b k)
      (traceWith e sig b (k+1)) o) : ServiceCut (traceWith e sig b) (k+1) := by
  have frame := serviceRoleFrame log
  have state := role_eq frame 0 (off := 688) (by decide) (by decide)
  refine ⟨?_,h.parent.frame frame⟩
  by_cases zero : v = 0
  · subst v
    exact ServiceWait.wake (fun hit => (by decide : (1 : UInt32) ≠ 2)
      (live.symm.trans (state.symm.trans hit)))
  apply h.wait.carry (Nat.le_succ _)
  · intro t lo hi _ active
    have eq : t = k+1 := by omega
    subst t
    exact zero (Option.some.inj (log.active.symm.trans active))
  intro blocked
  refine ⟨state.symm.trans blocked,log.frame.mono ?_⟩
  intro p hp
  left
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
  unfold SavedFrame Window at hp
  rw [Schedule.procTF_nat] at hp
  omega

def ServiceVisits : Invariant := fun w e sig b k x =>
  WithBacking VisitInvariant w e sig b k x ∧
    (VisitUserCut e sig b k x → ServiceCut (traceWith e sig b) k)

theorem serviceStart : PhysicalStart ServiceVisits where
  initial hb src :=
    ⟨RunGuardCold.physicalVisitStart.withBacking.initial hb src,fun _ => .firstUser hb src⟩
  user p src tr log h :=
    ⟨RunGuardCold.physicalVisitStart.withBacking.user p src tr log h.1,
      fun _ => (h.2 (.inl src.user.cpu.ready.slot.user.cpl)).user src.user.runnable log⟩
  iret := by
    intro w e sig b k v p src irq h
    have before := h.2 (.inr ⟨k,rfl,src.user.cpu.ready.slot.user.cpl⟩)
    have enter := UserRun.UserEdge.enter irq p src.user.cpu src.user.system.device.boundary
    have current : field (traceWith e sig b (k+1)) v lm.procStateOff = 1 :=
      (role_eq (serviceRoleFrame enter) v (off := 688) (by decide) (by decide)).trans src.user.runnable
    exact ⟨RunGuardCold.physicalVisitStart.withBacking.iret p src irq h.1,
      fun _ => before.user current (.leave irq)⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit
