import Kernel.Proofs.NicAdminMacSelected
import Kernel.Proofs.IngressRunFirstHorizon
import Kernel.Proofs.HighCertTrap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (Program)
open RunIngress (PrivateBacked)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {n : Nat}

theorem BootEvidence.backedStep (boot : BootEvidence w e sig b) (hb : Booted pin w e b)
    (before : ¬ Rest w e sig b n)
    (back : PrivateBacked (traceWith e sig b n).cpu.external) :
    PrivateBacked (traceWith e sig b (n+1)).cpu.external := by
  rcases boot.atTick hb n with log | ⟨i,le,first⟩
  · exact fun p hp => SlotModel.HighCert.replayPresent log.success log.cpu p (back p hp)
  have code : Program (traceWith e sig b i) := by
    apply Classical.byContradiction
    intro other
    exact before ⟨i,le,first,.inl other⟩
  have start := (Assembly.Slice.adminStartup hb (RunGuardCold.adminPath hb sig)).toPrefix
  obtain ⟨l,_,hi,endAt,steps⟩ := RunIngress.firstHorizon hb start first code le
  rcases Nat.eq_or_lt_of_le hi with rfl | lt
  · exact (steps n le (Nat.lt_succ_self _)).backed back
  obtain ⟨_,_,up,m,j,entry,sp,r,ret⟩ := endAt.resolve_left (Nat.ne_of_lt lt)
  exact (before ⟨i,le,first,.inr ⟨up,m,j,entry,sp,l,r,Nat.le_of_lt_succ lt,ret⟩⟩).elim

theorem BootEvidence.privateBacked (boot : BootEvidence w e sig b) (hb : Booted pin w e b)
    (before : ∀ t < n, ¬ Rest w e sig b t) :
    PrivateBacked (traceWith e sig b n).cpu.external := by
  induction n with
  | zero => exact PrivateBacked.boot hb
  | succ n ih =>
    exact boot.backedStep hb (before n (Nat.lt_succ_self _))
      (ih fun t lt => before t (Nat.lt_succ_of_lt lt))

end Kernel.Proofs.Direct.NicAdmin.Mac
