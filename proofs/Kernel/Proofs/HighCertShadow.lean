import Kernel.Proofs.HighCertPresent
import Kernel.Proofs.HighCertPublic

namespace Kernel.Proofs.Direct.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

noncomputable def mask (w : InitialWorld) (x : View) : View := by
  classical
  exact {x with ram := x.ram.filter (fun p _ => decide (¬ w.inPayload 3 p))}

structure Shadow (w : InitialWorld) (z x : View) : Prop where
  pc : x.pc = z.pc
  regs : x.regs = z.regs
  flags : x.flags = z.flags
  mem : Frame (fun p => ¬ w.inPayload 3 p) z.ram x.ram
  absent : ∀ p, w.inPayload 3 p → peek z.ram p = none

variable {w : InitialWorld} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
variable {n k : Nat} {op : Form} {pc : Addr} {x y z : View} {Q R : View → Prop}

theorem Shadow.masked (w : InitialWorld) (x : View) : Shadow w (mask w x) x := by
  classical
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · intro p hp
    change x.ram[p]? = (x.ram.filter (fun q _ => decide (¬ w.inPayload 3 q)))[p]?
    rw [Std.ExtHashMap.getElem?_filter]
    simp only [Std.ExtHashMap.getKey_eq]
    cases x.ram[p]? <;> simp [Option.pfilter,hp]
  · intro p hp
    change (x.ram.filter (fun q _ => decide (¬ w.inPayload 3 q)))[p]? = none
    rw [Std.ExtHashMap.getElem?_filter]
    simp only [Std.ExtHashMap.getKey_eq]
    cases x.ram[p]? <;> simp [Option.pfilter,hp]

theorem Shadow.direct (sh : Shadow w z x) (hw : valid w) : Direct.Matches z x :=
  ⟨sh.pc,sh.regs,sh.flags,sh.mem.mono fun p h => outside_payload hw 3 p (.inr (.inr h))⟩

theorem Shadow.available (sh : Shadow w z x) : Frame (Available z.ram) z.ram x.ram := by
  intro p hp
  apply sh.mem
  intro key
  have backed := hp.2
  rw [sh.absent p key] at backed
  contradiction

theorem Shadow.maskMatch (sh : Shadow w z x) (same : Matches D x y) :
    Matches D z (mask w y) := by
  have m := Shadow.masked w y
  refine ⟨same.pc.trans sh.pc,same.regs.trans sh.regs,same.flags.trans sh.flags,?_⟩
  intro p hp
  by_cases key : w.inPayload 3 p
  · exact (m.absent p key).trans (sh.absent p key).symm
  · exact (m.mem p key).symm.trans ((same.mem p hp).trans (sh.mem p key))

theorem Shadow.apply (sh : Shadow w z x) (d : Effect)
    (fixed : Frame (w.inPayload 3) z.ram (d.write.ram z.ram)) :
    Shadow w (d.apply z) (d.apply x) :=
  ⟨rfl,rfl,rfl,Write.pair sh.mem,fun p hp => (fixed p hp).trans (sh.absent p hp)⟩

theorem Origin.shadow (site : Origin D J z pc op) (sh : Shadow w z x)
    (hw : valid w) (g : op.guard z) :
    op.guard x ∧ ∀ sample, op.eval x sample = op.eval z sample := by
  cases site with
  | direct s => exact s.stable (sh.direct hw) g
  | dma s _ => exact s.stable (sh.direct hw) g
  | memory s _ => exact s.present.transfer sh.pc sh.regs sh.flags sh.available g

theorem Origin.publicAt (site : Origin D J z pc op) (sh : Shadow w z x)
    (g : op.guard z) : PublicAt w D x op := by
  intro hw y same _ m fr
  obtain ⟨_,eq⟩ := site.shadow sh hw g
  obtain ⟨gm,em⟩ := site.stable (sh.maskMatch same) g
  have omitted := Shadow.masked w y
  have alt : Shadow w (mask w y) {y with ram := m} :=
    ⟨rfl,rfl,rfl,omitted.mem.trans fr,omitted.absent⟩
  obtain ⟨g',e'⟩ := (site.change em).shadow alt hw gm
  exact ⟨g',fun sample => (e' sample).trans ((em sample).trans (eq sample).symm)⟩

inductive Guarded (w : InitialWorld) (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → Guarded w D J 0 x Q
  | step {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Origin D J x pc op → PublicAt w D x op → x.pc = pc → op.guard x →
      (∀ sample, Journal J (op.eval x sample).write →
        Guarded w D J n ((op.eval x sample).apply x) Q) → Guarded w D J (n+1) x Q

theorem PublicTrack.guarded (h : PublicTrack w D J n x Q) : Guarded w D J n x Q := by
  induction h with
  | done p => exact .done p
  | step s pub ip g _ ih => exact .step s pub ip g (fun sample _ => ih sample)

theorem Guarded.ofDirect (h : Direct.Cert n x Q) : Guarded w D J n x Q :=
  (PublicTrack.ofDirect h).guarded

theorem Guarded.bind (h : Guarded w D J n x Q) (next : ∀ y, Q y → Guarded w D J k y R) :
    Guarded w D J (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | step site pub ip g _ ih =>
    rw [Nat.succ_add]
    exact .step site pub ip g (fun sample log => ih sample log next)

theorem Guarded.weaken (h : Guarded w D J n x Q) (f : ∀ y, Q y → R y) :
    Guarded w D J n x R := h.bind (k := 0) fun y hy => .done (f y hy)

theorem DmaTrack.shadow (h : DmaTrack D J n z Q) (sh : Shadow w z x)
    (hw : valid w) (safe : Protects w J) :
    Guarded w D J n x (fun y => ∃ z, Q z ∧ Shadow w z y) := by
  induction h generalizing x with
  | done p => exact .done ⟨_,p,sh⟩
  | @step n z _ pc op site ip g _ ih =>
    obtain ⟨gx,eq⟩ := site.shadow sh hw g
    refine .step (site.change eq) (site.publicAt sh g) (sh.pc.trans ip) gx ?_
    intro sample log
    rw [eq] at log ⊢
    exact ih sample (sh.apply _ ((log.frame hw safe _).mono fun _ hp => .inr (.inl hp)))

theorem Track.ofShadow (h : Track D J n (mask w x) Q) (hw : valid w) (safe : Protects w J) :
    Guarded w D J n x (fun y => ∃ z, Q z ∧ Shadow w z y) :=
  (DmaTrack.ofTrack h).shadow (Shadow.masked w x) hw safe

end Kernel.Proofs.Direct.HighCert

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

export Kernel.Proofs.Direct.HighCert (mask Shadow)

inductive Guarded (w : InitialWorld) (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → Guarded w D J 0 x Q
  | step {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Origin D J x pc op → PublicAt w D x op → x.pc = pc → op.guard x →
      (∀ sample, Journal J (op.eval x sample).write →
        Guarded w D J n ((op.eval x sample).apply x) Q) → Guarded w D J (n+1) x Q

slot_rule HighCert.Origin.shadow
slot_rule HighCert.Origin.publicAt
slot_rule HighCert.PublicTrack.guarded
slot_rule HighCert.Guarded.ofDirect
slot_rule HighCert.Guarded.bind
slot_rule HighCert.Guarded.weaken
slot_rule HighCert.DmaTrack.shadow
slot_rule HighCert.Track.ofShadow
end Kernel.Proofs.Direct.SlotModel.HighCert
