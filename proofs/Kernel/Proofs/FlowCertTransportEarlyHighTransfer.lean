import Kernel.Proofs.FlowCertTransportEarlyHighPreflight

namespace Kernel.Proofs.Direct.NetRun.Early.High.Guard
open Kernel.Proofs.Direct Kernel.Proofs.Direct.UserCopy Kernel.Proofs.Direct.UserCopy.Bulk
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {m : Ram} {i : Fin 16} {j : Nat}
  {s dst src len p a va k q ret : Addr} {x y : View}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem copyCycle (h : Head m true i s dst src len x) (ne : len ≠ 0)
    (pa : UserMap.translatePA m i (vaOf true dst src) = p) (high : 2^32 ≤ p.toNat)
    (t : Transfer D J true s dst src len p p a x)
    (source : HighCert.OffKey w a (count true dst src len))
    (dest : HighCert.OffKey w p (count true dst src len)) (hs : 0x1220000 ≤ (s-16).toNat) :
    Guard w D J (cycleCost m i (vaOf true dst src) len) x (UserCopy.Bulk.Step true s dst src len p a x) := by
  unfold cycleCost
  refine (ofGuard (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk.prepare h ne pa high)).bind ?_
  intro y c
  obtain ⟨args,log⟩ := c.bootArgs t
  refine (memcpy args source dest t.source t.dest log hs (.inr (by omega))).bind ?_
  intro z post
  obtain ⟨_,call⟩ := c.atCall
  have nz : p ≠ 0 := by intro eq; simp [eq] at high
  exact ofGuard ((Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk.advance
    (call.resume post) nz).weaken fun _ r => c.step t post r)

kept_high Kernel.Proofs.Registry.PC.High.Guard.copyProgress
kept_high Kernel.Proofs.Registry.PC.High.Guard.copyLoop

theorem guarded_success (hw : valid w) (ne : len ≠ 0) (good : Access.result m true i va len = 0) :
    ∃ n, ∀ {D J k q s ret x}, Request m true i va len s ret x → user false x = k → SlotModel.SysTransition.RxOut k →
      Buffers HighCert.Writable D true i k q len s x.ram → HighCert.OffKey w q len.toNat →
      HighCert.Protects w J → (∀ a v, journal true x.ram i va q len.toNat a v → J a v) →
      Guard w D J n x (Success true i va q len s ret x) := by
  obtain ⟨fit,allowed,n,pre⟩ := accepted ne good
  have span : UserCopy.Bulk.Span m true i va len := ⟨fit,allowed⟩
  obtain ⟨t,run⟩ := copyLoop hw span len.toNat (Nat.zero_le _) (by omega)
  refine ⟨n+t,?_⟩
  intro D J k q s ret x h arg safe b off _ record
  have rx : SlotModel.SysTransition.RxOut x.regs[2] := by
    change x.regs[2] = k at arg
    rwa [arg]
  refine (pre h rx).bind ?_
  intro y ready
  exact run h b off record (Progress.first ready h.start arg h.size)

end Kernel.Proofs.Direct.NetRun.Early.High.Guard
