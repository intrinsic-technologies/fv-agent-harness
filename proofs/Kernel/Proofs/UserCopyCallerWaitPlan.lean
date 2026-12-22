import Kernel.Proofs.UserCopyCallerWaitBody
import Kernel.Proofs.UserCopyCallerCostReplay
import Kernel.Proofs.UserCopyCallerHandler
import Kernel.Proofs.FamilyWait4SlotKeep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x a : PlatformState}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n k j : Nat}

theorem guardedWaitRawPlanS
    (interpret : StackCopy.Certifies (CopyGuard.Caller.handler (roundSlot first n))
      (CopyGuard.Entry (roundSlot first n)) Trap.Segments w (fun _ => False) e sig)
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (roundSlot first n) x.cpu.external 14 = 24)
    (slot : roundSlot first n ≠ 0 ∨ (Kill.pidWord (view a).ram (roundSlot first n) = 1 ∧
      ∀ v : Fin 16, Kill.stateWord (view a).ram v ≠ 0 → Kill.parentWord (view a).ram v ≠ 1)) :
    ∃ m, 0 < m ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler (roundSlot first n)) e sig
      (CodeCheck (fun _ => False) (UserCopy.Bulk.slotStores true (roundSlot first n)) w e sig
        (WithRx (WaitKcS True (fun _ => False)
          (UserCopy.Bulk.slotStores true (roundSlot first n)) w e sig))) m j a
      (fun _ c => (True ∧ HighCert.TrapResult (fun _ => False) w e a
        (fun y => ∃ z : View, WaitDone (retrySp idle) (Direct.HighCert.mask w (view a))
          (roundSlot first n) z ∧ Direct.HighCert.Shadow w z y) c) ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  have hw : valid w := h.facts.boot.1
  have he : EnvValid c6iMetalLayout e := h.facts.boot.2.1
  have at₀ := h.atHandler
  have st := retrySp.choice idle
  have stack : Direct.FamilyWait4.Stack (retrySp idle) := .inr st
  have ip : (view a).pc = 0x201c50 := by
    have pc := at₀.pc
    rw [show procWord (roundSlot first n) (view x).ram 14 = 24 from nr] at pc
    exact pc
  have sh := Direct.HighCert.Shadow.masked w (view a)
  have low (p : Addr) (hp : p.toNat < 2^32) : ¬ w.inPayload 3 p := fun key => by
    rw [payload_iff hw] at key
    omega
  have mfr (P : Addr → Prop) (hp : ∀ p, P p → p.toNat < 2^32) :
      Frame P (view a).ram (Direct.HighCert.mask w (view a)).ram :=
    fun p q => (sh.mem p (low p (hp p q))).symm
  have retw : memLoad (Direct.HighCert.mask w (view a)).ram (retrySp idle) 64 = 0x20858a := by
    have g : Inside (fun p => p.toNat < 2^32) (retrySp idle) (64/8) := by
      rcases st with e1 | e1 <;> rw [e1] <;>
        exact ⟨by decide,by decide,fun _ _ hi => by simp only [BitVec.reduceToNat] at hi; omega⟩
    exact ((mfr _ fun _ h => h).load g).trans at₀.ret
  have lowRet : (memLoad (Direct.HighCert.mask w (view a)).ram (retrySp idle) 64).toNat < 2^30 := by
    rw [retw]; decide
  have caller : Inside Inputs ((view a).regs[7] + 0x2b4) 4 := by
    rw [at₀.proc]
    exact (Direct.ProcessRun.field_workspace (roundSlot first n) (off := 692) (n := 4)
      (by decide)).mono fun _ hp => .inl hp
  have layout : Direct.UserMap.LayoutWords (Direct.HighCert.mask w (view a)).ram :=
    h.facts.resources.words.1.frame (mfr _ fun p hp => by
      unfold Direct.UserMap.layoutArea Window at hp; omega)
  have tree : UserState.Tree (Direct.HighCert.mask w (view a)).ram (roundSlot first n) :=
    (h.facts.image.slots _).frame (mfr _ fun p hp => by
      have := UserState.pages_area _ p hp
      unfold BootPT.area at this; omega)
  have backed : UserRun.SlotBacked (Direct.HighCert.mask w (view a)).ram (roundSlot first n) :=
    (h.facts.common.memory.slots _).frame fun p hit =>
      (sh.mem p fun key => (UserRun.fixed_away (i := roundSlot first n) hw (.inr (.inl key))).1 hit).symm
  have present : Direct.Present (Direct.HighCert.mask w (view a)).ram := fun p hp => by
    rw [← sh.mem p (Direct.outside_payload hw 3 p (.inr (.inr hp)))]
    exact h.facts.ready.present p hp
  have safe := UserCopy.Bulk.slotStores.protects hw true (roundSlot first n)
  obtain ⟨m,code⟩ := Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.SysTransition.waitBodySlot hw safe stack ip at₀.spAt caller lowRet at₀.proc layout tree
    backed present (fun _ _ _ log => ⟨rfl,by
      obtain ⟨_,_,mapped,_⟩ := log
      exact Kernel.Spec.PageTable.userByteAddress_in_slot mapped⟩) slot
  have pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with zero | pos
    · subst zero
      cases code with
      | done q =>
        obtain ⟨z,done,shz⟩ := q
        have zpc : z.pc = 0x201c50 := shz.pc.symm.trans ip
        rcases done with ⟨_,r⟩ | ⟨_,_,_,_,r,_⟩ | ⟨_,r,_⟩ <;>
        · have := r.pc
          rw [retw,zpc] at this
          exact absurd this (by decide)
    · exact pos
  refine ⟨m,pos,?_⟩
  have kc : Direct.SysTransition.kernelCode a.cpu.CS := by
    rcases h.facts.origin with ⟨_,ks⟩ | ⟨_,_,ctx⟩
    · exact ks.cs
    · exact .inl ctx.cs
  exact followCodeUK (i := j) code (Trap.handler he)
    (HighCert.Ready.ofImage h.facts.ready h.facts.image h.facts.resources.dma) h.facts.segments
    ⟨rfl,rfl,rfl,Frame.refl _⟩ (Frame.refl _) safe Direct.HighCert.Policy.none trivial
    WaitKcS.pause kc interpret

caller_cost [] in Kernel.Proofs.Direct.SlotModel.SysTransition.waitTicksAtPairedS

theorem guardedWaitParkCaseTypedSKeep {b x a : PlatformState} {u : Option (Fin 16)} {ret : Addr}
    {idle flag : Bool} {first n k j : Nat}
    (interpret : StackCopy.Certifies (CopyGuard.Caller.handler (roundSlot first n))
      (CopyGuard.Entry (roundSlot first n)) Trap.Segments w (fun _ => False) e sig)
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (roundSlot first n) x.cpu.external 14 = 24)
    (slot : roundSlot first n ≠ 0 ∨ (Kill.pidWord (view a).ram (roundSlot first n) = 1 ∧
      ∀ v : Fin 16, Kill.stateWord (view a).ram v ≠ 0 → Kill.parentWord (view a).ram v ≠ 1)) :
    ∃ m, 0 < m ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler (roundSlot first n)) e sig (WaitParkTickS w e sig b (roundSlot first n)) m j a
      (fun l c => RunGuardCold.ParkReturn w e sig b u ret idle flag 24 j a m l c ∧
        Frame (Kept0 (retrySp idle) a.cpu.external) a.cpu.external c.cpu.external) := by
  have hw : valid w := h.facts.boot.1
  have dma : ∀ p v, UserCopy.Bulk.slotStores true (roundSlot first n) p v → ¬ Direct.HighCert.Dma p :=
    fun p v hit => HighCert.slot_away p v hit
  have nic : ∀ p v, UserCopy.Bulk.slotStores true (roundSlot first n) p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p :=
    fun _ _ hit => slotNic hw hit
  obtain ⟨m,pos,raw⟩ := guardedWaitRawPlanS interpret h nr slot
  have tk := Kernel.Proofs.CopyPlan.Kernel.Proofs.Direct.SlotModel.SysTransition.waitTicksAtPairedS b
    (CopyGuard.Caller.PlanCost.history raw) h.facts.available hw dma nic
  have tk2 := CopyGuard.Caller.carryPrior (CopyGuard.Caller.PlanCost.history tk) h.facts.prior
  refine ⟨m,pos,(CopyGuard.Caller.PlanCost.map tk2 fun _ _ _ _ _ hit => ⟨hit.1,hit.2.1.tick,hit.2.2⟩).weaken ?_⟩
  rintro l c ⟨⟨sp,le,⟨⟨_,_,⟨_,_,⟨⟨_,res⟩,kcc⟩⟩⟩,_⟩⟩,pr⟩
  refine ⟨waitParkReturn h (sp.map fun _ _ _ _ _ hit => hit.2.1.tick) le res pr
    (ParkRich.mxcsr (sp.map fun _ _ _ _ _ hit => hit.2.1)) (waitOriginAt h res kcc),?_⟩
  obtain ⟨_,_,_,_,_,_,y,⟨z,done,sh⟩,_,stable⟩ := res
  exact waitActual hw (.inr (retrySp.choice idle)) done sh stable

end Kernel.Proofs.Direct.SlotModel.SysTransition
