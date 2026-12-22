import Kernel.Proofs.ProcessOutsideWaitTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Wait
open SlotModel.SysTransition
open SlotModel.SysSeek (ReadByte)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x a : PlatformState}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n k j : Nat}

theorem rawPlan
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (roundSlot first n) x.cpu.external 14 = 24) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig
      (Raw w e sig (roundSlot first n ≠ 0) (roundSlot first n)) m j a
      (fun _ c => (True ∧ SlotModel.HighCert.TrapResult (fun _ => False) w e a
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
  have retw := maskRet (a := a) hw st at₀.ret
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
  have safe := SlotModel.UserCopy.Bulk.slotStores.protects hw true (roundSlot first n)
  obtain ⟨m,code⟩ := Kernel.Proofs.OutsideWait.Kernel.Proofs.Direct.SlotModel.SysTransition.waitBodyS
    (e := e) (sig := sig) (C := roundSlot first n ≠ 0) hw safe stack ip at₀.spAt caller lowRet at₀.proc layout tree
    backed present (fun _ _ _ log => ⟨rfl,by
      obtain ⟨_,_,mapped,_⟩ := log
      exact Kernel.Spec.PageTable.userByteAddress_in_slot mapped⟩) id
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
  exact followCodeXK (i := j) code (SlotModel.Trap.handler he)
    (SlotModel.HighCert.Ready.ofImage h.facts.ready h.facts.image h.facts.resources.dma) h.facts.segments
    ⟨rfl,rfl,rfl,Frame.refl _⟩ (Frame.refl _) safe Direct.HighCert.Policy.none trivial
    Kernel.Proofs.OutsideWait.Kernel.Proofs.Direct.SlotModel.SysTransition.WaitKcS.pause kc

theorem waitFrames : WaitFrames := by
  intro w e sig b u ret idle first n flag k x j a h nr
  obtain ⟨m,pos,plan⟩ := rawPlan h nr
  refine ⟨m,pos,(plan.history.map (Q := KeptTick ReadByte)
    fun _ _ _ _ _ hit => frame h.facts.boot.1 hit).weaken ?_⟩
  rintro l c ⟨path,elapsed,⟨_,res⟩,kc⟩
  have rich := park h path
  have secure := path.map (Q := SlotModel.HighCert.TrapSecure (fun _ => False)
    (SlotModel.UserCopy.Bulk.slotStores true (roundSlot first n)) w e sig)
    fun _ _ _ _ _ hit => hit.1.1.1
  exact waitParkReturn h (rich.map fun _ _ _ _ _ hit => hit.tick) elapsed res
    (SlotModel.HighCert.TrapSecure.priorBlock secure h.facts.prior)
    (ParkRich.mxcsr rich) (waitOriginAt h res kc)

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Wait
