import Kernel.Proofs.FamilyWait4RxCheckSites
import Kernel.Proofs.NicAdminMacTrapRxCheck

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j n m : Nat}
  {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {x z : View} {Q R : View → Prop}
  {Kc Kc' : Check} {S : Addr} {b c : PlatformState} {o : StepObs}

theorem TrapCodeX.bind (h : TrapCodeX D J w e sig Kc n x Q)
    (next : ∀ y, Q y → TrapCodeX D J w e sig Kc m y R) : TrapCodeX D J w e sig Kc (n+m) x R := by
  induction h with
  | done q => rw [Nat.zero_add]; exact next _ q
  | step o pub skip rx kc ip g _ ih =>
    rw [Nat.succ_add]
    exact .step o pub skip rx kc ip g fun s log => ih s log next

theorem TrapCodeX.weaken (h : TrapCodeX D J w e sig Kc n x Q) (f : ∀ y, Q y → R y) :
    TrapCodeX D J w e sig Kc n x R :=
  h.bind (m := 0) fun y hy => .done (f y hy)

theorem TrapCodeX.mono (h : TrapCodeX D J w e sig Kc n x Q)
    (f : ∀ {k a c o}, Kc k a c o → Kc' k a c o) : TrapCodeX D J w e sig Kc' n x Q := by
  induction h with
  | done q => exact .done q
  | step o pub skip rx kc ip g _ ih => exact .step o pub skip rx (fun st => f (kc st)) ip g ih

theorem ATrackC.trapCodeXR (h : HighCert.ATrackC w C K D J n z Q) (sh : Direct.HighCert.Shadow w z x)
    (hw : valid w) (safe : Direct.HighCert.Protects w J) :
    TrapCodeX D J w e sig (TameKcR C K e sig) n x
      (fun y => ∃ z, Q z ∧ Direct.HighCert.Shadow w z y) := by
  induction h generalizing x with
  | done p => exact .done ⟨_,p,sh⟩
  | @issue n z _ pc op site ip g st t _ ih =>
    have o : HighCert.Origin D J z pc op := .direct site
    obtain ⟨gx,eq⟩ := o.shadow sh hw g
    have pub := o.publicAt sh g
    have rx : StackCopy.RxSiteAt pc x := by
      have r := t.2
      unfold StackCopy.RxSiteAt at r ⊢
      rw [sh.regs]
      exact r
    refine .step (o.change eq) pub t.1.1 rx
      (fun step => ⟨⟨fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log,eq] at mem
          exact st _ p v mem,step.mxKeeps t.1.2⟩,fun _ => trap_readsDirect step site⟩)
      (sh.pc.trans ip) gx ?_
    intro sample log
    rw [eq] at log ⊢
    exact ih sample (sh.apply _ ((log.frame hw safe _).mono fun _ hp => .inr (.inl hp)))
  | @memory n z _ pc op site _ priv ip g logz st t _ ih =>
    have o : HighCert.Origin D J z pc op := .memory site logz
    obtain ⟨gx,eq⟩ := o.shadow sh hw g
    have pub := o.publicAt sh g
    have rx : StackCopy.RxSiteAt pc x := by
      have r := t.2
      unfold StackCopy.RxSiteAt at r ⊢
      rw [sh.regs]
      exact r
    refine .step (o.change eq) pub t.1.1 rx
      (fun step => ⟨⟨fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log,eq] at mem
          exact st _ p v mem,step.mxKeeps t.1.2⟩,
        fun c => trap_readsMemory step site fun _ _ _ => priv c _⟩)
      (sh.pc.trans ip) gx ?_
    intro sample log
    rw [eq] at log ⊢
    exact ih sample (sh.apply _ ((log.frame hw safe _).mono fun _ hp => .inr (.inl hp)))

end Kernel.Proofs.Direct.SlotModel.SysTransition
