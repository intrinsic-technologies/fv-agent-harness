import Kernel.Proofs.UserCopyNetRouteCycle

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.CopyRoute.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Direct.HighCert (mask Shadow PublicAt Protects)
open Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert (Recorded recorded_slot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

section
inductive FirstTrack (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | step {n x Q pc op} : Stamp True pc op → SlotModel.HighCert.Origin D J x pc op → x.pc = pc → op.guard x →
      Recorded J x op → (∀ sample, Track D J n ((op.eval x sample).apply x) Q) →
      FirstTrack D J (n+1) x Q

variable {D : Addr → Prop} {J : Addr → UInt8 → Prop}
variable {n k : Nat} {x : View} {Q R : View → Prop}

theorem FirstTrack.ofStart (h : Start n x Q) : FirstTrack D J n x Q := by
  cases h with
  | step site stamp ip g ok tail =>
    exact .step stamp (.direct site) ip g (fun sample _ _ hit low => (low ((ok sample).dest hit)).elim)
      fun sample => .ofDirect (tail sample)

theorem FirstTrack.bind (h : FirstTrack D J n x Q) (next : ∀ y, Q y → Track D J k y R) :
    FirstTrack D J (n+k) x R := by
  cases h with
  | step stamp site ip g log tail =>
    rw [Nat.succ_add]
    exact .step stamp site ip g log fun sample => (tail sample).bind next

end

network_copy_rule UserCopy.Bulk.success

inductive Checked (w : InitialWorld) (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Prop → Nat → View → (View → Prop) → Prop
  | done {B : Prop} {x : View} {Q : View → Prop} : Q x → Checked w D J B 0 x Q
  | step {B : Prop} {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Stamp B pc op →
      SlotModel.HighCert.Origin D J x pc op → PublicAt w D x op → x.pc = pc →
      op.guard x → Recorded J x op →
      (∀ sample, Checked w D J False n ((op.eval x sample).apply x) Q) →
      Checked w D J B (n+1) x Q

variable {w : InitialWorld} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {B : Prop}
variable {n k : Nat} {op : Form} {pc : Addr} {x z : View} {Q R : View → Prop}

theorem Checked.route (h : Checked w D J B n x Q) :
    Route.HighCert.Checked w D J B n x Q := by
  induction h with
  | done ok => exact .done ok
  | step stamp site pub ip g log _ ih => exact .step stamp.copy site pub ip g log ih

theorem Checked.allow (h : Checked w D J False n x Q) : Checked w D J B n x Q := by
  cases h with
  | done ok => exact .done ok
  | step skip site pub ip g log tail =>
    exact .step ⟨fun eq => (skip.copy eq).elim,fun eq => (skip.close eq).elim,skip.book,fun eq => (skip.extra eq).elim⟩
      site pub ip g log tail

theorem Checked.bind (h : Checked w D J B n x Q)
    (next : ∀ y, Q y → Checked w D J False k y R) : Checked w D J B (n+k) x R := by
  induction h with
  | done ok => rw [Nat.zero_add]; exact (next _ ok).allow
  | step cut site pub ip g log _ ih =>
    rw [Nat.succ_add]
    exact .step cut site pub ip g log fun sample => ih sample next

theorem Checked.weaken (h : Checked w D J B n x Q) (f : ∀ y, Q y → R y) :
    Checked w D J B n x R := h.bind (k := 0) fun y hy => .done (f y hy)

theorem Checked.fixed (path : Checked w D J B n x Q) (hw : valid w) (safe : Protects w J) :
    Checked w D J B n x (fun y => Q y ∧ Frame (Fixed w) x.ram y.ram) := by
  induction path with
  | done ok => exact .done ⟨ok,.refl _⟩
  | step cut site pub ip g log _ ih =>
    refine .step cut site pub ip g log fun sample => ?_
    exact (ih sample).weaken fun _ h =>
      ⟨h.1,((recorded_slot log sample).frame hw safe _).trans h.2⟩

theorem Checked.low (cut : Stamp B pc op) (site : SlotModel.Site pc op)
    (ip : x.pc = pc) (g : op.guard x) (ok : ∀ sample, Allowed (op.eval x sample).write)
    (tail : ∀ sample, Checked w D J False n ((op.eval x sample).apply x) Q) :
    Checked w D J B (n+1) x Q := by
  let origin : SlotModel.HighCert.Origin D J x pc op := .direct site
  refine .step cut origin ?_ ip g ?_ tail
  · exact (Direct.HighCert.Public.direct site.stable).atView origin.stable
  · exact fun sample _ _ hit low => (low ((ok sample).dest hit)).elim

theorem Checked.ofDirect (h : Cert n x Q) : Checked w D J False n x Q := by
  induction h with
  | done ok => exact .done ok
  | step s ip g ok _ ih => exact .low s.other s.site ip g ok ih

theorem Checked.ofStart (h : Start n x Q) : Checked w D J True n x Q := by
  cases h with
  | step s stamp ip g ok tail =>
    exact .low stamp s ip g ok fun sample => .ofDirect (tail sample)

theorem Checked.replay (cut : Stamp B pc op)
    (site : SlotModel.HighCert.Origin D J z pc op) (ip : z.pc = pc) (g : op.guard z)
    (log : Recorded J z op) (sh : Shadow w z x) (hw : valid w) (safe : Protects w J)
    (tail : ∀ sample {u}, Shadow w ((op.eval z sample).apply z) u →
      Checked w D J False n u Q) : Checked w D J B (n+1) x Q := by
  obtain ⟨gx,eq⟩ := site.shadow sh hw g
  refine .step cut (site.change eq) (site.publicAt sh g) (sh.pc.trans ip) gx ?_ ?_
  · intro sample
    rw [eq]
    exact log sample
  · intro sample
    rw [eq]
    have keep := (recorded_slot log sample).frame hw safe z.ram
    exact tail sample (sh.apply _ (keep.mono fun _ hp => .inr (.inl hp)))

theorem Track.shadow (path : Track D J n z Q) (sh : Shadow w z x)
    (hw : valid w) (safe : Protects w J) :
    Checked w D J False n x (fun y => ∃ z, Q z ∧ Shadow w z y) := by
  induction path generalizing x with
  | done ok => exact .done ⟨_,ok,sh⟩
  | step cut site ip g log _ ih =>
    exact .replay cut site ip g log sh hw safe fun sample _ h => ih sample h

theorem FirstTrack.shadow (path : FirstTrack D J n z Q) (sh : Shadow w z x)
    (hw : valid w) (safe : Protects w J) :
    Checked w D J True n x (fun y => ∃ z, Q z ∧ Shadow w z y) := by
  cases path with
  | step stamp site ip g log tail =>
    exact .replay stamp site ip g log sh hw safe fun sample _ h =>
      (tail sample).shadow h hw safe

theorem FirstTrack.ofShadow (path : FirstTrack D J n (mask w x) Q) (hw : valid w)
    (safe : Protects w J) :
    Checked w D J True n x (fun y => ∃ z, Q z ∧ Shadow w z y) :=
  path.shadow (Shadow.masked w x) hw safe

network_copy_rule HighCert.guarded_success
network_copy_rule HighCert.rxCopy
network_copy_rule HighCert.rxBranch
end Kernel.Proofs.Direct.SlotModel.StackOnly.CopyRoute.HighCert
