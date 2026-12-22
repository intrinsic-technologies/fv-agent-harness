import Harness.Proofs.Guarantees.SegmentBase
import Harness.Proofs.Guarantees.SegmentRegular
import Harness.Proofs.ProcessTransportReadDeltaFrame

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS
open Kernel.Spec.Machine (stackPtr stackTop)
open X86Proofs (ReadyToStep)
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSlot (SecureForeign pcAt)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall)
open _root_.Harness.Proofs.ServiceObservable (serviceUser_iff)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k t i a m : Nat} {f : SecureForeign} {v u : Slot.CPU}

private theorem changes (run : ServiceTrace.Run r k t) (ka : k ≤ a) (atCut : a ≤ t)
    (before : Boundary r a v) (dest : Boundary r m u) {entry : Slot.CPU}
    (foot : mbedFootprint f entry (slotCpu r a) (slotCpu r m)) :
    SameTransport v u ∧ LibraryChanges f v u (stackPtr entry).toNat := by
  have delta := LibraryChanges.ofFootprint foot (sampleBacked run.view ka atCut before.user)
  exact Segment.transfer before dest (Segment.same foot) delta

private theorem steps (run : ServiceTrace.Run r k t) (ka : k ≤ a) (mt : m ≤ t)
    (ticks : ∀ j, a ≤ j → j < m → mbedTick r i j)
    (terminal : serviceUser r m = true →
      mbedInsideRegion (slotCpu r m).RIP ∨ ¬ CallbackSite (slotCpu r m).RIP ∨
      (slotCpu r m).RIP = pcAt ServiceSite.sendBlock ∨
      (slotCpu r m).RIP = pcAt ServiceSite.receiveBlock) :
    ServiceTrace.During (Regular r k t) a m := by
  intro j aj jm
  apply Segment.regular run (Nat.le_trans ka aj) (Nat.lt_of_lt_of_le jm mt) (ticks j aj jm)
  rcases Nat.lt_or_eq_of_le (show j+1 ≤ m from jm) with lt | eq
  · exact fun user => .inl (((ticks (j+1) (by omega) lt).2 user).1)
  · rw [eq]
    exact terminal

theorem advance (run : ServiceTrace.Run r k t) (atCut : a ≤ t)
    (before : Boundary r a v) (live : InLibrary r k i a f)
    (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1)))) :
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) a t fun m =>
      ∃ u, a < m ∧ Boundary r m u ∧ ReadyToStep u ∧ SameTransport v u ∧
        LibraryChanges f v u (stackPtr (slotCpu r (i+1))).toNat ∧
        (∀ x, a ≤ x → x < m → serviceUser r x = true → CallbackSite (slotCpu r x).RIP) ∧
        ((mbedBioCapable f ∧
          (u.RIP = pcAt ServiceSite.sendBlock ∨ u.RIP = pcAt ServiceSite.receiveBlock) ∧
          bioArguments (slotCpu r (i+1)) (slotCpu r m)) ∨
         (mbedReturn (slotCpu r (i+1)) (slotCpu r m) ∧
          mbedResult f (slotCpu r (i+1)) (slotCpu r m))) := by
  have ka := Nat.le_trans live.lo (Nat.le_of_lt live.before)
  obtain ⟨m,_,mt,ticks,stop⟩ := live.segment run.tls atCut outer
    (serviceUser_iff.mpr before.user)
  have path := steps run ka mt ticks
  have region : ∀ x, a ≤ x → x < m → serviceUser r x = true →
      CallbackSite (slotCpu r x).RIP :=
    fun x lo hi user => Segment.site (((ticks x lo hi).2 user).1)
  rcases stop with ⟨eq,cut⟩ |
    ⟨d,eq,ad,dt,cap,pre,_,post,hit,args,clear,clean,first,last⟩ |
    ⟨d,eq,ad,dt,_,post,back,result,clean,foot⟩
  · subst m
    exact .inl ⟨path (fun user => .inl (cut user).1),
      Segment.quiet (entry := slotCpu r (i+1)) (fun user => (cut user).2)⟩
  · subst m
    have kd := Nat.le_trans ka ad
    have kt := Nat.le_succ_of_le kd
    have le := Nat.le_of_lt dt
    obtain ⟨b,src,_,_⟩ := Segment.guest run.view kd le pre clear (Segment.window run kd le pre)
    obtain ⟨u,dest,ready,_⟩ := Segment.guest run.view kt mt post clean
      (Segment.window run kt mt post)
    obtain ⟨same₁,delta₁⟩ := changes run ka atCut before src first
    obtain ⟨same₂,delta₂⟩ := changes run kd le src dest last
    refine .inr ⟨d+1,by omega,mt,path (fun _ => .inr (.inr hit)),u,by omega,dest,
      ready,same₁.trans same₂,delta₁.join delta₂,region,.inl ⟨cap,?_,args⟩⟩
    exact hit.imp (dest.rip.symm.trans ·) (dest.rip.symm.trans ·)
  · subst m
    have kt := Nat.le_succ_of_le (Nat.le_trans ka ad)
    obtain ⟨u,dest,ready,_⟩ := Segment.guest run.view kt mt post clean
      (Segment.window run kt mt post)
    obtain ⟨same,delta⟩ := changes run ka atCut before dest foot
    have outside : ¬ CallbackSite (slotCpu r (d+1)).RIP := by
      rw [back.1]
      exact outer
    exact .inr ⟨d+1,by omega,mt,path (fun _ => .inr (.inl outside)),u,by omega,dest,
      ready,same,delta,region,.inr ⟨back,result⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS
