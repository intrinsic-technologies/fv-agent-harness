import Kernel.Proofs.UserCopyCallerSite
import Kernel.Proofs.UserCopyCallerBuffers
import Kernel.Proofs.UserCopyTrackBulk
import Kernel.Proofs.FamilyVectorIOParkServiceAccessBase

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem trackPlanUSK0 {callerSlot : Fin 16} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
    {J : Addr → UInt8 → Prop} {n j : Nat} {b : PlatformState} {Q : View → Prop}
    [Kernel.Proofs.NetworkConfig]
    (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e b)
    (seg : Trap.Segments b) (safe : Direct.HighCert.Protects w J)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS)
    (cert : HighCert.ATrackUS (CopyGuard.Entry callerSlot) w C SysTransition.PhysKeep0 (fun _ => False) J n (view b) Q) :
    CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler callerSlot) e sig (SegCheckS0 w e sig C J j b) n j b
      (fun _ c => HighCert.TrapResult NoDev w e b Q c ∧ Direct.SysTransition.kernelCode c.cpu.CS) := by
  have path := SysTransition.followCodeUK (I := fun _ _ => True) (i := j)
    (SysTransition.ATrackUS.trapCodeS (e := e) (sig := sig) cert)
    (Trap.handler (sig := sig) he) ready seg (.refl _) (.refl _) safe
    Direct.HighCert.Policy.none trivial
    (fun p => SysTransition.TameKcS.pause p fun _ hp => SysTransition.PhysKeep0.nmi hp) kc
    (CopyGuard.Caller.trap (Trap.handler he))
  refine CopyGuard.Caller.PlanCost.weaken
    (CopyGuard.Caller.PlanCost.map path (Q := SegCheckS0 w e sig C J j b) (fun _ _ _ _ _ hit =>
      SysTransition.CodeCheck.readRows ready.world .phys0 hit)) ?_
  rintro _ _ ⟨⟨_,res⟩,code⟩
  exact ⟨res,code⟩

theorem copyPublicUS0 {w : InitialWorld} {i : Fin 16} {t ret : Addr} {x : View}
    (hw : valid w) (h : Caller t ret x) (env : Env i t x)
    (small : x.regs[1].toNat ≤ 16) :
    ∃ n, ∀ {C : Prop} {J : Addr → UInt8 → Prop} {y : View}, AtCopy t x y →
      (C → i ≠ 0) →
      (C → ∀ k, k < (x.regs[1] <<< 4).toNat →
        ¬ HighCert.ServicePage.contains (t+64 + bump k)) →
      HighCert.ATrackUS (CopyGuard.Entry i) w C SysTransition.PhysKeep0 (fun _ => False) J n y
        (Direct.UserCopy.Bulk.Result false i x.regs[2] (t+64) (x.regs[1] <<< 4) (t-16) 0x2028ff y) := by
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.copyInUS (P := CopyGuard.Entry i) hw x.ram i x.regs[2] (x.regs[1] <<< 4)
  refine ⟨n,?_⟩
  intro C J y a priv pp
  have low := copyLow h env a small
  have dst : Direct.UserCopy.Bulk.user (!false) y = t+64 := by
    simp [Direct.UserCopy.Bulk.user,a.dst]
  apply HighCert.ATrackUS.journal_outside
  refine run (copyRequest h env a) ?_ ?_ priv pp SysTransition.phys0_kstack ?_
    (copyAvoids0 env small)
    (fun _ _ => low.offKey hw)
    (CopyGuard.Entry.vectors (copyRequest h env a) low a.dst a.sp env.lo env.hi
      (by rw [shiftLen small]; omega))
  · intro _ _
    rw [dst]
    exact low.buffers (fun _ => False) false
  · intro _ _
    exact low.journal (fun e => absurd e (by decide))
  · intro p hp
    have := hp.bounds
    omega

theorem Writev.copyPublicUS0 {w : InitialWorld} {i : Fin 16} {t ret : Addr} {x : View}
    (hw : valid w) (h : Writev.Caller t ret x) (env : Env i t x)
    (small : x.regs[1].toNat ≤ 16) :
    ∃ n, ∀ {C : Prop} {J : Addr → UInt8 → Prop} {y : View}, Writev.AtCopy t x y →
      (C → i ≠ 0) →
      (C → ∀ k, k < (x.regs[1] <<< 4).toNat →
        ¬ HighCert.ServicePage.contains (t+64 + bump k)) →
      HighCert.ATrackUS (CopyGuard.Entry i) w C SysTransition.PhysKeep0 (fun _ => False) J n y
        (Direct.UserCopy.Bulk.Result false i x.regs[2] (t+64) (x.regs[1] <<< 4) (t-16) 0x2029ff y) := by
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.copyInUS (P := CopyGuard.Entry i) hw x.ram i x.regs[2] (x.regs[1] <<< 4)
  refine ⟨n,?_⟩
  intro C J y a priv pp
  have low := Writev.copyLow h env a small
  have dst : Direct.UserCopy.Bulk.user (!false) y = t+64 := by
    simp [Direct.UserCopy.Bulk.user,a.dst]
  apply HighCert.ATrackUS.journal_outside
  refine run (Writev.copyRequest h env a) ?_ ?_ priv pp SysTransition.phys0_kstack ?_
    (copyAvoids0 env small)
    (fun _ _ => low.offKey hw)
    (CopyGuard.Entry.vectors (Writev.copyRequest h env a) low a.dst a.sp env.lo env.hi
      (by rw [shiftLen small]; omega))
  · intro _ _
    rw [dst]
    exact low.buffers (fun _ => False) false
  · intro _ _
    exact low.journal (fun e => absurd e (by decide))
  · intro p hp
    have := hp.bounds
    omega

end Kernel.Proofs.Direct.SlotModel.VectorIO
