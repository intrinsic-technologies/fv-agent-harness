import Kernel.Proofs.UserCopyRunBootPrepare
import Kernel.Proofs.HighCertBootCopy

namespace Kernel.Proofs.Registry.PC.High.Guard
open Kernel.Proofs.Direct Kernel.Proofs.Direct.UserCopy Kernel.Proofs.Direct.UserCopy.Bulk
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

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
  refine (ofGuard (LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk.prepare h ne pa high)).bind ?_
  intro y c
  obtain ⟨args,log⟩ := c.bootArgs t
  refine (memcpy args source dest t.source t.dest log hs (.inr (by omega))).bind ?_
  intro z post
  obtain ⟨_,call⟩ := c.atCall
  have nz : p ≠ 0 := by intro eq; simp [eq] at high
  exact ofGuard ((LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk.advance
    (call.resume post) nz).weaken fun _ r => c.step t post r)

theorem copyProgress (hw : valid w) (g : Progress true i va k q len s ret x j y)
    (h : Request m true i va len s ret x) (b : Buffers HighCert.Writable D true i k q len s x.ram)
    (span : UserCopy.Bulk.Span m true i va len) (lt : j < len.toNat)
    (off : HighCert.OffKey w q len.toNat)
    (record : ∀ a v, journal true x.ram i va q len.toNat a v → J a v) :
    Guard w D J (cycleCost m i (va+bump j) (len-bump j)) y
      (Progress true i va k q len s ret x (j+amount va len j)) := by
  have c := span.piece lt b.tree h.frame
  have t := c.transfer b (g.buffers h.space b) h.space.low g.frame record
  have hs : 0x1220000 ≤ (s-16).toNat := by
    have := h.lower.1
    have := h.lo
    omega
  have run := copyCycle (g.head h b) (pending lt)
    (congrArg (UserMap.translatePA m i) (selected true va k j)) c.high t
    (off.sub j _ c.fit) (HighCert.safeMapped hw c.access c.size).offKey hs
  exact run.weaken fun _ step => g.next h.space b span c step

theorem copyLoop (hw : valid w) (span : UserCopy.Bulk.Span m true i va len)
    (fuel : Nat) (le : j ≤ len.toNat) (bound : len.toNat ≤ j+fuel) :
    ∃ n, ∀ {D J k q s ret x y}, Request m true i va len s ret x →
      Buffers HighCert.Writable D true i k q len s x.ram → HighCert.OffKey w q len.toNat →
      (∀ a v, journal true x.ram i va q len.toNat a v → J a v) →
      Progress true i va k q len s ret x j y →
      Guard w D J n y (Success true i va q len s ret x) := by
  induction fuel generalizing j with
  | zero =>
    have eq : j = len.toNat := by omega
    subst j
    exact ⟨2+9,fun h b _ _ g => ofGuard (LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk.done g h b)⟩
  | succ fuel ih =>
    by_cases eq : j = len.toNat
    · subst j
      exact ⟨2+9,fun h b _ _ g => ofGuard (LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk.done g h b)⟩
    have lt : j < len.toNat := by omega
    obtain ⟨pos,fit⟩ := amount_fit va lt
    obtain ⟨n,tail⟩ := ih fit (by omega)
    refine ⟨cycleCost m i (va+bump j) (len-bump j) + n,?_⟩
    intro D J k q s ret x y h b off record g
    exact (copyProgress hw g h b span lt off record).bind fun _ next => tail h b off record next

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem guarded_success (hw : valid w) (ne : len ≠ 0) (good : Access.result m true i va len = 0) :
    ∃ n, ∀ {D J k q s ret x}, Request m true i va len s ret x → user false x = k →
      Buffers HighCert.Writable D true i k q len s x.ram → HighCert.OffKey w q len.toNat →
      HighCert.Protects w J → (∀ a v, journal true x.ram i va q len.toNat a v → J a v) →
      Guard w D J n x (Success true i va q len s ret x) := by
  obtain ⟨fit,allowed,n,pre⟩ := LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk.accepted ne good
  have span : UserCopy.Bulk.Span m true i va len := ⟨fit,allowed⟩
  obtain ⟨t,run⟩ := copyLoop hw span len.toNat (Nat.zero_le _) (by omega)
  refine ⟨n+t,?_⟩
  intro D J k q s ret x h arg b off _ record
  refine (ofGuard (pre h)).bind ?_
  intro y ready
  exact run h b off record (Progress.first ready h.start arg h.size)

end Kernel.Proofs.Registry.PC.High.Guard
