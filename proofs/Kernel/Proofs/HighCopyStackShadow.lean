import Kernel.Proofs.HighCopyStackTrack
import Kernel.Proofs.HighCertShadow

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Direct.HighCert (mask Shadow PublicAt Protects)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
variable {n k : Nat} {op : Form} {pc : Addr} {x z : View} {Q R : View → Prop}

theorem recorded_slot (log : Recorded J x op) : SlotModel.HighCert.Recorded J x op :=
  fun sample p v hit low => log sample p v hit fun stk => low stk.slot

inductive Guarded (w : InitialWorld) (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → Guarded w D J 0 x Q
  | step {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      SlotModel.HighCert.Origin D J x pc op → PublicAt w D x op → x.pc = pc →
      op.guard x → Recorded J x op →
      (∀ sample, Guarded w D J n ((op.eval x sample).apply x) Q) → Guarded w D J (n+1) x Q

theorem Guarded.ofDirect (h : Cert n x Q) : Guarded w D J n x Q := by
  induction h with
  | done ok => exact .done ok
  | @step n x _ pc op site ip g allowed _ ih =>
    let origin : SlotModel.HighCert.Origin D J x pc op := .direct site
    refine .step origin ?_ ip g ?_ ih
    · exact (Direct.HighCert.Public.direct site.stable).atView origin.stable
    · exact fun sample _ _ hit low => (low ((allowed sample).dest hit)).elim

theorem Guarded.bind (h : Guarded w D J n x Q)
    (next : ∀ y, Q y → Guarded w D J k y R) : Guarded w D J (n+k) x R := by
  induction h with
  | done ok => rw [Nat.zero_add]; exact next _ ok
  | step site pub ip g recd _ ih =>
    rw [Nat.succ_add]
    exact .step site pub ip g recd (fun sample => ih sample next)

theorem Guarded.weaken (h : Guarded w D J n x Q) (f : ∀ y, Q y → R y) :
    Guarded w D J n x R := h.bind (k := 0) fun y hy => .done (f y hy)

theorem Track.shadow (path : Track D J n z Q) (sh : Shadow w z x)
    (hw : valid w) (safe : Protects w J) :
    Guarded w D J n x (fun y => ∃ z, Q z ∧ Shadow w z y) := by
  induction path generalizing x with
  | done ok => exact .done ⟨_,ok,sh⟩
  | @step n z _ pc op site ip g log _ ih =>
    obtain ⟨gx,eq⟩ := site.shadow sh hw g
    refine .step (site.change eq) (site.publicAt sh g) (sh.pc.trans ip) gx ?_ ?_
    · intro sample
      rw [eq]
      exact log sample
    · intro sample
      rw [eq]
      have keep := (recorded_slot log sample).frame hw safe z.ram
      exact ih sample (sh.apply _ (keep.mono fun _ hp => .inr (.inl hp)))

theorem Track.ofShadow (path : Track D J n (mask w x) Q) (hw : valid w)
    (safe : Protects w J) : Guarded w D J n x (fun y => ∃ z, Q z ∧ Shadow w z y) :=
  path.shadow (Shadow.masked w x) hw safe

end Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
