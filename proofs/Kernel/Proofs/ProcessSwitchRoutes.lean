import Kernel.Proofs.VisitTokenPlan
import Kernel.Proofs.ProcessSwitchNet
import Kernel.Proofs.ProcessSwitchOpen
import Kernel.Proofs.ProcessSwitchPoll
import Kernel.Proofs.ProcessSwitchWaitRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j l n : Nat} {i : Fin 16} {ip : Addr}

theorem tokenCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 36)
    (svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    CallCut w e sig b j i ip l := by
  obtain rfl := SlotModel.NetRow.serviceSlot entry.src svc
  have visit := handlerEntry entry
  obtain ⟨_,_,path⟩ := SlotModel.TokenRow.tokenTypedLocal visit call nr svc
  have phys := SlotModel.RandomRow.liftCall visit call nr
    (path.map (Q := SlotModel.RandomRow.CallTick 0 w e sig b) fun _ _ _ _ _ h => h.1)
  obtain ⟨_,_,jt,tl,_,_,_,_,pos,pk,res,keep,_⟩ :=
    byUser phys (fun s => s.priv) rfl entry.here.covered lt user
  exact scheduledCut call (pk.ready pos res) pk.post.answer
    (fun _ ne => RunGuardCold.Fresh.FreshKeep.held keep ne) (by omega) tl

private theorem lowCut (r : Addr) (lo : r.toNat ≤ 17) : RegularCut r := by
  intro w e sig b j i n ip l ent call nr lt user
  have cases : r.toNat = 0 ∨ r.toNat = 1 ∨ r.toNat = 2 ∨ r.toNat = 3 ∨
      r.toNat = 4 ∨ r.toNat = 5 ∨ r.toNat = 6 ∨ r.toNat = 7 ∨ r.toNat = 8 ∨
      r.toNat = 9 ∨ r.toNat = 10 ∨ r.toNat = 11 ∨ r.toNat = 12 ∨ r.toNat = 13 ∨
      r.toNat = 14 ∨ r.toNat = 15 ∨ r.toNat = 16 ∨ r.toNat = 17 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · rw [show r = 0 from BitVec.eq_of_toNat_eq h] at nr
    exact (scalarCut ent call (.inl nr) lt user).callCut
  · rw [show r = 1 from BitVec.eq_of_toNat_eq h] at nr
    exact (scalarCut ent call (.inr nr) lt user).callCut
  · rw [show r = 2 from BitVec.eq_of_toNat_eq h] at nr
    exact (vectorCut ent call (.inl nr) lt user).callCut
  · rw [show r = 3 from BitVec.eq_of_toNat_eq h] at nr
    exact (vectorCut ent call (.inr nr) lt user).callCut
  · rw [show r = 4 from BitVec.eq_of_toNat_eq h] at nr
    exact openCut ent call nr lt user
  · rw [show r = 5 from BitVec.eq_of_toNat_eq h] at nr
    exact closeCut ent call nr lt user
  · rw [show r = 6 from BitVec.eq_of_toNat_eq h] at nr
    exact seekCut ent call nr lt user
  · rw [show r = 7 from BitVec.eq_of_toNat_eq h] at nr
    exact fstatCut ent call nr lt user
  · rw [show r = 8 from BitVec.eq_of_toNat_eq h] at nr
    exact statCut ent call (.inl nr) lt user
  · rw [show r = 9 from BitVec.eq_of_toNat_eq h] at nr
    exact statCut ent call (.inr nr) lt user
  · rw [show r = 10 from BitVec.eq_of_toNat_eq h] at nr
    exact chmodCut ent call nr lt user
  · rw [show r = 11 from BitVec.eq_of_toNat_eq h] at nr
    exact getdentsCut ent call nr lt user
  · rw [show r = 12 from BitVec.eq_of_toNat_eq h] at nr
    exact mkdirCut ent call nr lt user
  · rw [show r = 13 from BitVec.eq_of_toNat_eq h] at nr
    exact rmdirCut ent call nr lt user
  · rw [show r = 14 from BitVec.eq_of_toNat_eq h] at nr
    exact unlinkCut ent call nr lt user
  · rw [show r = 15 from BitVec.eq_of_toNat_eq h] at nr
    exact renameCut ent call nr lt user
  · rw [show r = 16 from BitVec.eq_of_toNat_eq h] at nr
    exact chdirCut ent call nr lt user
  · rw [show r = 17 from BitVec.eq_of_toNat_eq h] at nr
    exact getcwdCut ent call nr lt user

theorem callRoutes (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (lt : j < l)
    (user : (traceWith e sig b l).cpu.CPL = 3) :
    let r := (regRax (traceWith e sig b j).cpu).toNat
    CallCut w e sig b j i ip l ∨ (18 ≤ r ∧ r ≤ 20) ∨ r = 22 ∨ r = 23 ∨ r = 25 ∨ r = 26 := by
  let a := regRax (traceWith e sig b j).cpu
  by_cases low : a.toNat ≤ 17
  · exact .inl (lowCut a low entry call rfl lt user)
  by_cases high : 37 ≤ a.toNat
  · exact .inl (refusedCut entry call (.inl high) lt user)
  by_cases special : (18 ≤ a.toNat ∧ a.toNat ≤ 20) ∨ a.toNat = 22 ∨
      a.toNat = 23 ∨ a.toNat = 25 ∨ a.toNat = 26
  · exact .inr special
  apply Or.inl
  have cases : a.toNat = 21 ∨ a.toNat = 24 ∨ a.toNat = 27 ∨ a.toNat = 28 ∨
      a.toNat = 29 ∨ a.toNat = 30 ∨ a.toNat = 31 ∨ a.toNat = 32 ∨ a.toNat = 33 ∨
      ((a.toNat = 34 ∨ a.toNat = 35) ∨ a.toNat = 36) := by omega
  rcases cases with h|h|h|h|h|h|h|h|h|net
  · exact archCut entry call (BitVec.eq_of_toNat_eq h) lt user
  · exact (waitCut entry call (BitVec.eq_of_toNat_eq h) lt user).1
  · exact pipe2Cut entry call (BitVec.eq_of_toNat_eq h) lt user
  · exact dupCut entry call (BitVec.eq_of_toNat_eq h) lt user
  · exact fcntlCut entry call (BitVec.eq_of_toNat_eq h) lt user
  · exact pollCut entry call (BitVec.eq_of_toNat_eq h) lt user
  · exact getpidCut entry call (BitVec.eq_of_toNat_eq h) lt user
  · exact clockCut entry call (BitVec.eq_of_toNat_eq h) lt user
  · exact randomCut entry call (BitVec.eq_of_toNat_eq h) lt user
  by_cases svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j
  · rcases net with (h|h)|h
    · exact txCut entry call (BitVec.eq_of_toNat_eq h) svc lt user
    · exact rxCut entry call (BitVec.eq_of_toNat_eq h) svc lt user
    exact tokenCut entry call (BitVec.eq_of_toNat_eq h) svc lt user
  exact refusedCut entry call (.inr ⟨net,svc⟩) lt user

end Kernel.Proofs.Direct.ProcessSwitch
