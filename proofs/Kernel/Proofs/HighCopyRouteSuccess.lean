import Kernel.Proofs.HighCopyRouteCycle

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.Route
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

namespace HighCert
open Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert (Recorded)

inductive FirstTrack (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | step {n x Q pc op} : SlotModel.HighCert.Origin D J x pc op → x.pc = pc → op.guard x →
      Recorded J x op → (∀ sample, Track D J n ((op.eval x sample).apply x) Q) →
      FirstTrack D J (n+1) x Q

variable {D : Addr → Prop} {J : Addr → UInt8 → Prop}
variable {n k : Nat} {x : View} {Q R : View → Prop}

theorem FirstTrack.ofStart (h : Start n x Q) : FirstTrack D J n x Q := by
  cases h with
  | step site ip g ok tail =>
    exact .step (.direct site) ip g (fun sample _ _ hit low => (low ((ok sample).dest hit)).elim)
      fun sample => .ofDirect (tail sample)

theorem FirstTrack.bind (h : FirstTrack D J n x Q) (next : ∀ y, Q y → Track D J k y R) :
    FirstTrack D J (n+k) x R := by
  cases h with
  | step site ip g log tail =>
    rw [Nat.succ_add]
    exact .step site ip g log fun sample => (tail sample).bind next

end HighCert

namespace UserCopy.Bulk
open Kernel.Proofs.Direct.UserCopy.Bulk (user Buffers journal Success Progress)
variable {m : Ram} {i : Fin 16} {wr : Bool} {va len : Addr}

theorem success (ne : len ≠ 0) (good : Direct.UserCopy.Access.result m wr i va len = 0) :
    ∃ n, ∀ {D J k q s ret x}, StackOnly.UserCopy.Bulk.Request m wr i va len s ret x →
      user (!wr) x = k → Buffers SlotModel.HighCert.Writable D wr i k q len s x.ram →
      (∀ a v, journal wr x.ram i va q len.toNat a v → J a v) →
      HighCert.FirstTrack D J n x (Success wr i va q len s ret x) := by
  obtain ⟨fit,allowed,n,pre⟩ := accepted ne good
  have span : Direct.UserCopy.Bulk.Span m wr i va len := ⟨fit,allowed⟩
  obtain ⟨t,run⟩ := loop span len.toNat (Nat.zero_le _) (by omega)
  refine ⟨n+t,?_⟩
  intro D J k q s ret x h arg b record
  refine (HighCert.FirstTrack.ofStart (pre h)).bind ?_
  intro y ready
  exact run h b record (Progress.first ready h.start arg h.size)

end UserCopy.Bulk
end Kernel.Proofs.Direct.SlotModel.StackOnly.Route
