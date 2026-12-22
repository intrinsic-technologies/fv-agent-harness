import Kernel.Proofs.UserCopyCallerPlanReplay
import Kernel.Proofs.UserCopyCallerPollCode
import Kernel.Proofs.UserCopyCallerPollTrack
import Kernel.Proofs.UserCopyCallerWaitBody
import Kernel.Proofs.ScheduleRunQueuePollFrame

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.ATrackC.backed
    {P : View → Prop} {w : InitialWorld} {C : Prop} {K D : Addr → Prop}
    {J : Addr → UInt8 → Prop} {n : Nat} {x : View} {Q : View → Prop}
    (h : HighCert.ATrackUC P w C K D J n x Q) :
    HighCert.ATrackUC P w C K D J n x (fun y => Q y ∧ Direct.HighCert.Backing x.ram y.ram) :=
  h.keep

theorem StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.ATrackC.backed
    {P : View → Prop} {w : InitialWorld} {C : Prop} {K D : Addr → Prop}
    {J : Addr → UInt8 → Prop} {n : Nat} {x : View} {Q : View → Prop}
    (h : HighCert.ATrackUS P w C K D J n x Q) :
    HighCert.ATrackUS P w C K D J n x (fun y => Q y ∧ Direct.HighCert.Backing x.ram y.ram) :=
  h.keep

end Kernel.Proofs.Direct.SlotModel

caller_plan [
  Kernel.Proofs.Direct.SlotModel.SysTransition.ATrackC.trapCodeXR =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.ATrackUC.trapCodeXR,
  Kernel.Proofs.Direct.SlotModel.SysTransition.ATrackS.trapCodeSR =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.ATrackUS.trapCodeSR,
  Kernel.Proofs.Direct.SlotModel.SysTransition.TrapCodeX =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.SlotTrap,
  Kernel.Proofs.Direct.SlotModel.SysTransition.TrapCodeX.bind =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.SlotTrap.bind,
  Kernel.Proofs.Direct.SlotModel.SysTransition.TrapCodeX.weaken =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.SlotTrap.weaken,
  Kernel.Proofs.Direct.SlotModel.SysTransition.TrapCodeX.mono =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.SlotTrap.mono,
  Kernel.Proofs.Direct.SlotModel.SysTransition.followCodeXK =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.followCallerK
] in
  Kernel.Proofs.Direct.SlotModel.SysTransition.segmentTypedXAtK0Z
  Kernel.Proofs.Direct.SlotModel.SysTransition.segmentTypedSAtK

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.StackCopy
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp stateWord)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtRetryHandler procWord saved ParkKeep PollServiceKeep
  pollServiceKeep_kfree pollServiceKeep_klow)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Kernel.Proofs.Direct.Schedule (procAddr)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x a c : PlatformState}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n k j l : Nat}
  {t : Addr} {i : Fin 16} {xm z y : View} {r : Addr} {m0 : Ram}

section
variable [Kernel.Proofs.NetworkConfig]

theorem pollFrontZeroXZChecked
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (roundSlot first n) (view x).ram 14 = 30)
    (zero : roundSlot first n = 0)
    (small : (count (Direct.HighCert.mask w (view a))).toNat ≤ 32) :
    ∃ m, 0 < m ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler (roundSlot first n)) e sig (SysTransition.PollTickXZ w e sig b (pollJ (roundSlot first n))) m j a
      (Stage w e a (FrontEnd (roundSlot first n) (retrySp idle) 0x20858a (Direct.HighCert.mask w (view a)))) := by
  have hw : valid w := h.facts.boot.1
  have he : EnvValid c6iMetalLayout e := h.facts.boot.2.1
  have st' := retry_stack_cases idle
  have st := retrySp_stack idle
  have mf := Direct.HighCert.mask_frame w (view a)
  have hA := AtRetryHandler.masked hw st' h.atHandler
  have words := masked_words hw (handler_words h.atHandler st' h.outside) h.atHandler.proc
  have readyA : HighCert.Ready w e a :=
    HighCert.Ready.ofImage h.facts.ready h.facts.image h.facts.resources.dma
  have data : Direct.UserMap.LayoutWords (Direct.HighCert.mask w (view a)).ram :=
    (h.facts.resources.words.1).frame (mf.mono fun q hq => by
      unfold UserMap.layoutArea Window at hq
      exact low_unmasked hw (by omega))
  have tree : UserState.Tree (Direct.HighCert.mask w (view a)).ram (roundSlot first n) :=
    (h.facts.image.slots _).frame (mf.mono fun q hq => low_unmasked hw (slot_pages_low _ hq))
  have back := Direct.HighCert.mask_backed (x := view a) hw
    (h.facts.common.memory.slots (roundSlot first n))
  have present : Present (Direct.HighCert.mask w (view a)).ram := by
    intro q hq
    rw [mf q (input_unmasked hw hq)]
    exact readyA.present q hq
  have parked : memLoad (Direct.HighCert.mask w (view a)).ram
      (fieldAddr (roundSlot first n) 688) 32 = 2 := by
    have px : memLoad (view x).ram (fieldAddr (roundSlot first n) 688) 32 = 2 :=
      h.entry.blocked
    have b4 := field_nat (roundSlot first n) (off := 688) (by decide)
    have := (roundSlot first n).isLt
    have pa : memLoad (view a).ram (fieldAddr (roundSlot first n) 688) 32 = 2 := by
      rw [← px]
      refine h.outside.load (n := 32) ⟨by omega,by omega,fun q lo hi => ⟨?_,?_⟩⟩
      · exact Workspace.input (.inl ⟨by omega,by omega⟩)
      · unfold Window
        rcases st' with h | h <;> rw [h] <;> simp only [BitVec.reduceSub,BitVec.reduceToNat] <;>
          omega
    rw [← pa]
    exact mf.load (n := 32) ⟨by omega,by omega,fun q _ hq => low_unmasked hw (by omega)⟩
  have bb : (bytes (Direct.HighCert.mask w (view a))).toNat ≤ 256 := (bytes_bound _ small).2
  have kc : Direct.SysTransition.kernelCode a.cpu.CS := by
    rcases h.facts.origin with ⟨_,ks⟩ | ⟨_,_,ctx⟩
    · exact ks.cs
    · exact .inl ctx.cs
  obtain ⟨m,cert⟩  :=
    Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.AtRetryHandler.pollFrontAllX hw hA st nr words small data tree back
    present parked (C := False) (K := PollServiceKeep) (D := fun _ => False) (J := pollJ (roundSlot first n))
    (fun _ _ _ log => tx_stack st bb log) (fun f => f.elim)
    (fun f => f.elim) (fun _ hq => pollServiceKeep_kfree hq)
    (fun _ hq => pollServiceKeep_klow hq) (fun k hk => pollServiceKeep_array st (by omega))
  have pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      exfalso
      cases cert.original with
      | done q =>
        have pc : (Direct.HighCert.mask w (view a)).pc = 0x208680 := by
          rw [hA.pc,nr]
          rfl
        rcases q with s | f
        · have hs := s.pc
          rw [pc] at hs
          split at hs <;> exact absurd hs (by decide)
        · have hf := f.pc
          rw [pc] at hf
          exact absurd hf (by decide)
    · exact h0
  have plan := Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.SysTransition.segmentTypedXAtK0Z (sig := sig) (k := j) b he hw (.refl _) (.refl _) cert
    (pollJ.protects hw _) readyA h.facts.segments h.facts.available
    (SysTransition.serviceRoot h zero) (pollJ.dma _) (pollJ.nic hw _) kc
  refine ⟨m,pos,CopyGuard.Caller.PlanCost.weaken plan ?_⟩
  rintro l c ⟨⟨sp,_,⟨⟨_,res⟩,kc'⟩⟩,hm,_⟩
  exact ⟨a,⟨readyA,h.facts.segments,.refl _,.refl _,.refl _,fun _ hp => hp,h.facts.available⟩,
    id,res,hm,kc',Trap.MxKeeps.along sp (fun hit => (SysTransition.CodeCheck.check hit).1.2)⟩

end
end Kernel.Proofs.Direct.SlotModel.Borrow.Poll

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp stateWord)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtRetryHandler procWord saved ParkKeep WideKeep
  widen_kfree widen_klow)
open Kernel.Proofs.Direct.SlotModel.StackCopy (KStack)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

section
variable [Kernel.Proofs.NetworkConfig]
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x a c : PlatformState}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n k j l : Nat}
  {t : Addr} {i : Fin 16} {xm z y : View} {r : Addr} {m0 : Ram}

open RunGuardCold in
theorem ParkHandler.pollFrontPlanSChecked {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    {u : Option (Fin 16)} {ret : Addr} {idle : Bool} {first n : Nat} {flag : Bool}
    {k : Nat} {x : PlatformState} {j : Nat} {a : PlatformState}
    (p : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (Schedule.roundSlot first n) (view x).ram 14 = 30)
    (ne : Schedule.roundSlot first n ≠ 0)
    (small : (count (Direct.HighCert.mask w (view a))).toNat ≤ 32)
    (dma : ∀ q v, pollJ (Schedule.roundSlot first n) q v → ¬ Direct.HighCert.Dma q)
    (nic : ∀ q v, pollJ (Schedule.roundSlot first n) q v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w q) :
    ∃ m, 0 < m ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler (roundSlot first n)) e sig (SysTransition.PollTickS w e sig base (pollJ (Schedule.roundSlot first n))) m j a (fun l c =>
      (Span e sig (SysTransition.CodeCheck (fun _ => False) (pollJ (Schedule.roundSlot first n)) w e sig
        (SysTransition.WithRx (SysTransition.TameKcS True WideKeep (fun _ => False) (pollJ (Schedule.roundSlot first n)) w e sig))) j a l c ∧ j + m ≤ l ∧
        ((True ∧ HighCert.TrapResult (fun _ => False) w e a (fun y => ∃ z,
          (AtScan (Schedule.roundSlot first n) (Schedule.retrySp idle) 0x20858a
              (Direct.HighCert.mask w (view a)) z ∨
            ReadFault (Schedule.retrySp idle) 0x20858a (Direct.HighCert.mask w (view a)) z) ∧
          Direct.HighCert.Shadow w z y) c) ∧ Direct.SysTransition.kernelCode c.cpu.CS)) ∧
      restricted w c.cpu.external) := by
  have st' := retry_stack_cases idle
  have st := retrySp_stack idle
  have mf := Direct.HighCert.mask_frame w (view a)
  have hA := AtRetryHandler.masked hw st' p.atHandler
  have words := masked_words hw (handler_words p.atHandler st' p.outside) p.atHandler.proc
  have readyA : HighCert.Ready w e a :=
    HighCert.Ready.ofImage p.facts.ready p.facts.image p.facts.resources.dma
  have data : Direct.UserMap.LayoutWords (Direct.HighCert.mask w (view a)).ram :=
    (p.facts.resources.words.1).frame (mf.mono fun q hq => by
      unfold UserMap.layoutArea Window at hq
      exact low_unmasked hw (by omega))
  have tree : UserState.Tree (Direct.HighCert.mask w (view a)).ram (Schedule.roundSlot first n) :=
    (p.facts.image.slots _).frame (mf.mono fun q hq => low_unmasked hw (slot_pages_low _ hq))
  have back := Direct.HighCert.mask_backed (x := view a) hw
    (p.facts.common.memory.slots (Schedule.roundSlot first n))
  have present : Present (Direct.HighCert.mask w (view a)).ram := by
    intro q hq
    rw [mf q (input_unmasked hw hq)]
    exact readyA.present q hq
  have parked : memLoad (Direct.HighCert.mask w (view a)).ram
      (fieldAddr (Schedule.roundSlot first n) 688) 32 = 2 := by
    have px : memLoad (view x).ram (fieldAddr (Schedule.roundSlot first n) 688) 32 = 2 :=
      p.entry.blocked
    have b4 := field_nat (Schedule.roundSlot first n) (off := 688) (by decide)
    have := (Schedule.roundSlot first n).isLt
    have pa : memLoad (view a).ram (fieldAddr (Schedule.roundSlot first n) 688) 32 = 2 := by
      rw [← px]
      refine p.outside.load (n := 32) ⟨by omega,by omega,fun q lo hi => ⟨?_,?_⟩⟩
      · exact Workspace.input (.inl ⟨by omega,by omega⟩)
      · unfold Window
        rcases st' with h | h <;> rw [h] <;> simp only [BitVec.reduceSub,BitVec.reduceToNat] <;>
          omega
    rw [← pa]
    exact mf.load (n := 32) ⟨by omega,by omega,fun q _ hq => low_unmasked hw (by omega)⟩
  have bb : (bytes (Direct.HighCert.mask w (view a))).toNat ≤ 256 := (bytes_bound _ small).2
  obtain ⟨m,cert⟩  :=
    Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.AtRetryHandler.pollFrontAllS hw hA st nr words small data tree back
    present parked (C := True) (K := WideKeep) (D := fun _ => False) (J := pollJ (Schedule.roundSlot first n))
    (fun _ _ _ log => tx_stack st bb log) (fun _ => ne)
    (fun _ k hk => service_array st (by omega)) (fun _ hq => widen_kfree hq)
    (fun _ hq => widen_klow hq) (fun k hk => widen_array st (by omega))
  have pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      exfalso
      cases cert.original with
      | done q =>
        have pc : (Direct.HighCert.mask w (view a)).pc = 0x208680 := by
          rw [hA.pc,nr]
          rfl
        rcases q with s | f
        · have hs := s.pc
          rw [pc] at hs
          split at hs <;> exact absurd hs (by decide)
        · have hf := f.pc
          rw [pc] at hf
          exact absurd hf (by decide)
    · exact h0
  have kc : Direct.SysTransition.kernelCode a.cpu.CS := by
    rcases p.facts.origin with ⟨_,ks⟩ | ⟨_,_,ctx⟩
    · exact ks.cs
    · exact .inl ctx.cs
  exact ⟨m,pos,Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.SysTransition.segmentTypedSAtK base he hw (.refl _) (.refl _) cert
    (pollJ.protects hw _) readyA p.facts.segments p.facts.available dma nic kc⟩

end
end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
