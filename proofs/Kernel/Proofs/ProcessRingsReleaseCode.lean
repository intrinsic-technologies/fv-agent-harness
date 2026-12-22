import Kernel.Proofs.RunGuardPhysicalReleaseSweep
import Kernel.Proofs.ProcessRingsRelease

namespace Kernel.Proofs.Direct.ProcessRings.Release
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (UsedAt)
set_option autoImplicit false
set_option maxRecDepth 8192

def Protected (P : Addr → Prop) (m : Ram) (q : Addr) : Prop :=
  P q ∨ ∃ p, UsedAt m p ∧ BootRow p q

inductive Code (P : Addr → Prop) (S : Addr → Form → Prop) : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → Code P S 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      S pc op → x.pc = pc → op.guard x →
      (∀ q, Avoids (Protected P x.ram) (op.eval x q).write.journal) →
      (∀ q, Code P S n ((op.eval x q).apply x) Q) → Code P S (n+1) x Q

abbrev OtherCode (P : Addr → Prop) := Code P Kernel.Proofs.Registry.PC.Avoid.OtherSite

variable {P T : Addr → Prop} {n k : Nat} {x : View} {Q R : View → Prop}
  {S : Addr → Form → Prop}

theorem Code.bind (h : Code P S n x Q) (next : ∀ y, Q y → Code P S k y R) :
    Code P S (n+k) x R := by
  induction h with
  | done p => rw [Nat.zero_add]; exact next _ p
  | issue site ip g safe _ ih =>
    rw [Nat.succ_add]
    exact .issue site ip g safe fun q => ih q next

theorem Code.weaken {P : Addr → Prop} {S : Addr → Form → Prop} {n : Nat}
    {x : View} {Q R : View → Prop} (h : Code P S n x Q) (f : ∀ y, Q y → R y) : Code P S n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

theorem Code.fixed (h : AvoidCert P S n x Q) (sub : ∀ p, T p → P p)
    (rows : ∀ p, BootRows p → P p) : Code T S n x Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g safe _ ih =>
    refine .issue site ip g (fun q => (safe q).mono ?_) ih
    rintro p (hit | ⟨r,_,row⟩)
    · exact sub p hit
    · exact rows p ⟨r,row⟩

theorem Code.single (h : AvoidCert P S 1 x Q)
    (sub : ∀ p, Protected T x.ram p → P p) : Code T S 1 x Q := by
  cases h with
  | issue site ip g safe next =>
    refine .issue site ip g (fun q => (safe q).mono sub) ?_
    intro q
    cases next q with
    | done p => exact .done p

theorem Code.original (h : Code P S n x Q) : AvoidCert P S n x Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g safe _ ih =>
    exact .issue site ip g (fun q => (safe q).mono fun _ hp => .inl hp) ih

end Kernel.Proofs.Direct.ProcessRings.Release

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap.Live
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRings.Release (Code OtherCode Protected)
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192

variable {x : View} {o : BitVec 32} {p : Nat} {U : Fin 4 → Prop}

theorem allRows (q : Addr) (row : BootRows q) : Reap.ReleaseAll q := by
  obtain ⟨r,hit⟩ := row
  exact .inl (.inr ⟨r,trivial,.inr hit⟩)

theorem ofJournal {U : Fin 4 → Prop} {n : Nat} {x : View} {Q : View → Prop} (h : ReapJournal.Cert n x Q) :
    OtherCode (Reap.ReleaseP U) n x Q := by
  exact Code.fixed (Reap.ReleaseP.ofJournal (U := fun _ => True) h)
    (fun _ hp => Reap.ReleaseAll.of hp) allRows

theorem clearLog (hp : p < 16) (out : ∀ q : Fin 4, q.val = p → ¬ U q) :
    Avoids (fun a => Reap.ReleaseP U a ∨ BootRows a) (Write.store (pipeField p 0) 0#32).journal := by
  have eq := pipeField_toNat (i := p) (off := 0) (by omega)
  have safe := Reap.avoid_used (v := 0#32) hp out
  refine ⟨safe.1,?_⟩
  rintro q b mem (hit | ⟨r,row⟩)
  · exact safe.2 q b mem hit
  obtain ⟨i,hi,rfl,_⟩ := (BusMemory.entry_iff _ _ _ _).mp mem
  unfold BootRow Window at row
  rw [addr_sum _ _ (by omega)] at row
  omega

theorem cleared (m : Ram) : ∀ q : Fin 4, q.val = p →
    ¬ UsedAt (memStore m (pipeField p 0) 0#32) q := by
  intro q eq used
  subst p
  have h := (used_count _ q).mp used
  unfold count at h
  rw [memLoad_memStore_same _ _ _ (by decide) (by decide)] at h
  exact absurd h (by decide)

theorem resetWords (hp : o.toNat < 16) (pc : x.pc = 0x2022a2)
    (base : x.regs[0] = o.setWidth 64 * 4120#64) (out : ∀ q : Fin 4, q.val = o.toNat → ¬ U q)
    (free : ∀ q : Fin 4, q.val = o.toNat → ¬ UsedAt x.ram q) :
    OtherCode (Reap.ReleaseP U) 1 x (fun y => y.pc = 0x2022ad ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram (pipeField o.toNat 12) 0#64) := by
  have no : ∀ q : Fin 4, q.val = o.toNat → ¬ (U q ∨ UsedAt x.ram q) :=
    fun q eq h => h.elim (out q eq) (free q eq)
  refine Code.single (Reap.resetWordsAvoid (U := fun q => U q ∨ UsedAt x.ram q) hp pc base no) ?_
  rintro q (((role | ⟨r,hr,win⟩) | passive) | ⟨r,used,row⟩)
  · exact .inl (.inl role)
  · exact .inl (.inr ⟨r,.inl hr,win⟩)
  · exact .inr passive
  · exact .inl (.inr ⟨r,.inr used,.inr row⟩)

theorem freeWriterAvoid (hp : o.toNat < 16) (pc : x.pc = 0x20224f)
    (base : x.regs[0] = o.setWidth 64 * 4120#64)
    (keep : ∀ q, U q → UsedAt (reset x.ram o.toNat) q) :
    OtherCode (Reap.ReleaseP U) 3 x (PipeExit x (reset x.ram o.toNat)) := by
  have pre : Avoid.OtherCert (fun a => Reap.ReleaseP U a ∨ BootRows a) 2 x
      (fun z => z.pc = 0x2022a2 ∧ z.regs = x.regs ∧
        z.ram = memStore x.ram (pipeField o.toNat 0) 0#32) := by
    apply AvoidCert.atPc pc
    slot_avoid_step (Avoid.markOther _ _ ip20224f rfl unchanged rfl) with [Fork.storeImm32,base,used_ea]
    · exact pipe hp (by decide)
    · exact clearLog hp (reset_out keep)
    refine AvoidCert.jump (Avoid.markOther _ _ ip202259 rfl unchanged rfl) 0x2022a2
      (by decide +kernel) (by decide) rfl ?_
    exact .done ⟨rfl,rfl,rfl⟩
  refine Code.bind (k := 1) (Code.fixed pre (fun _ h => .inl h) fun _ h => .inr h) ?_
  rintro z ⟨ip,regs,ram⟩
  apply (resetWords hp ip (by rw [regs,base]) (reset_out keep) (by rw [ram]; exact cleared _)).weaken
  rintro y ⟨out,yr,ym⟩
  exact ⟨out,by rw [yr,regs]; exact .refl _ _,by rw [ym,ram]; rfl⟩

theorem freeReaderAvoid (hp : o.toNat < 16) (pc : x.pc = 0x202295)
    (base : x.regs[0] = o.setWidth 64 * 4120#64)
    (keep : ∀ q, U q → UsedAt (reset x.ram o.toNat) q) :
    OtherCode (Reap.ReleaseP U) 3 x (PipeExit x (reset x.ram o.toNat)) := by
  have pre : Avoid.OtherCert (fun a => Reap.ReleaseP U a ∨ BootRows a) 2 x
      (fun z => z.pc = 0x2022a2 ∧ z.regs[0] = x.regs[0] ∧ KeepsRegs [0,1] x.regs z.regs ∧
        z.ram = memStore x.ram (pipeField o.toNat 0) 0#32) := by
    apply AvoidCert.atPc pc
    slot_avoid_step (Avoid.markOther _ _ ip202295 rfl unchanged rfl) with [base,used_ea]
    slot_avoid_step (Avoid.markOther _ _ ip20229c rfl unchanged rfl) with [Fork.storeImm32,used_ea]
    · exact pipe hp (by decide)
    · exact clearLog hp (reset_out keep)
    apply AvoidCert.done
    refine ⟨rfl,by simp [base],?_,rfl⟩
    intro k hk free
    have ne : 1 ≠ k := fun e => free (by simp [e])
    simp [ne]
  refine Code.bind (k := 1) (Code.fixed pre (fun _ h => .inl h) fun _ h => .inr h) ?_
  rintro z ⟨ip,reg,regs,ram⟩
  apply (resetWords hp ip (reg.trans base) (reset_out keep) (by rw [ram]; exact cleared _)).weaken
  rintro y ⟨out,yr,ym⟩
  exact ⟨out,by rw [yr]; exact regs,by rw [ym,ram]; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap.Live
