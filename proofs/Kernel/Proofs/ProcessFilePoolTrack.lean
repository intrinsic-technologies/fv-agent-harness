import Kernel.Proofs.ProcessFilePoolDescriptions
import Kernel.Proofs.SlotModelJournalFrame
import Kernel.Proofs.AssemblyDriverCheckedAvoid

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open SlotModel.FsRecovery.Close (Survivors)
open LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

structure ReleaseStep (m n : Ram) : Prop where
  slots : Indices m n
  rows : Survivors m n

namespace ReleaseStep

variable {m n r : Ram} {x y : View} {a c : PlatformState}
    {s : TraceStates} {i j : Nat}

theorem refl (m : Ram) : ReleaseStep m m := ⟨fun _ => rfl,.refl _⟩

theorem trans (a : ReleaseStep m n) (b : ReleaseStep n r) : ReleaseStep m r :=
  ⟨a.slots.trans b.slots,a.rows.trans b.rows⟩

theorem files (fr : Frame Registry.fileBytes m n) : ReleaseStep m n := by
  refine ⟨Indices.ofFiles fr,?_⟩
  intro o live
  rw [(FsRun.file_headers fr).1 o] at live ⊢
  exact ⟨live,rfl,rfl⟩

theorem inputs (fr : Frame Inputs m n) : ReleaseStep m n :=
  files (fr.mono fun _ hp => Registry.PC.Journal.kept_input (.inr hp))

theorem matched (step : ReleaseStep x.ram y.ram) (src : Matches x (view a))
    (dst : Matches y (view c)) : ReleaseStep a.cpu.external c.cpu.external :=
  (inputs (m := a.cpu.external) (n := x.ram) (fun p h => (src.mem p h).symm)).trans
    (step.trans (inputs dst.mem))

theorem span (steps : ∀ k, i ≤ k → k < j →
    ReleaseStep (s k).cpu.external (s (k+1)).cpu.external) (ij : i ≤ j) :
    ReleaseStep (s i).cpu.external (s j).cpu.external := by
  induction ij with
  | refl => exact .refl _
  | @step l lo ih =>
    exact (ih fun k low high => steps k low (Nat.lt_succ_of_lt high)).trans
      (steps l lo (Nat.lt_succ_self l))

theorem path (steps : ∀ k, i ≤ k → k < j →
    ReleaseStep (s k).cpu.external (s (k+1)).cpu.external) : ReleasePath s i j := by
  constructor
  · intro l lo hi
    exact (span (s := s) (fun k a b => steps k a (Nat.lt_of_lt_of_le b hi)) lo).slots
  intro l lo hi
  exact (span (s := s) (fun k a b => steps k (Nat.le_trans lo a) b) hi).rows

end ReleaseStep

inductive Tracked (P : Addr → Prop) (S : Addr → Form → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → Tracked P S 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      S pc op → x.pc = pc → op.guard x →
      (∀ q, Avoids P (op.eval x q).write.journal) →
      (∀ q, ReleaseStep x.ram ((op.eval x q).apply x).ram) →
      (∀ q, Tracked P S n ((op.eval x q).apply x) Q) → Tracked P S (n+1) x Q

namespace Tracked
variable {P T : Addr → Prop} {S : Addr → Form → Prop} {n k : Nat} {x : View}
  {Q R : View → Prop}

theorem bind (h : Tracked P S n x Q) (next : ∀ y, Q y → Tracked P S k y R) :
    Tracked P S (n+k) x R := by
  induction h with
  | done p => rw [Nat.zero_add]; exact next _ p
  | issue site pc g safe step _ ih =>
    rw [Nat.succ_add]
    exact .issue site pc g safe step fun q => ih q next

theorem mono (h : Tracked P S n x Q) (sub : ∀ p, T p → P p) : Tracked T S n x Q := by
  induction h with
  | done p => exact .done p
  | issue site pc g safe step _ ih =>
    exact .issue site pc g (fun q => (safe q).mono sub) step ih

theorem weaken (h : Tracked P S n x Q) (f : ∀ y, Q y → R y) : Tracked P S n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

theorem ofFrame (h : AvoidCert P S n x Q)
    (observes : ∀ {m r}, Frame P m r → ReleaseStep m r) : Tracked P S n x Q := by
  induction h with
  | done result => exact .done result
  | @issue n x _ pc op site atPc g safe _ ih =>
    refine .issue site atPc g safe ?_ ih
    intro q
    exact observes (SlotModel.SysTransition.journalFrame (z := (op.eval x q).write)
      x.ram (safe q).2)

theorem files (h : AvoidCert P S n x Q) (sub : ∀ p, Registry.fileBytes p → P p) :
    Tracked P S n x Q :=
  ofFrame h fun fr => ReleaseStep.files (fr.mono sub)

end Tracked

end Kernel.Proofs.Direct.ProcessFilePool
