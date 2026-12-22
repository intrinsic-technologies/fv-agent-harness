import Harness.Proofs.ScheduleLoadPick
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}
open Pipes Loop
variable {l u : Nat} {sp ret w : Word} {d : BitVec 5} {slot : Fin 16}

namespace Sched
variable {cur old : Option Slot} {j stop : Nat} {nxt : Slot} {rv : Word}
variable {tf : Word} {ans : Option Word}

def scheduleWrites (sp tf : Word) (cur old : Option Slot) (nxt : Slot) (ans : Option Word)
    (y : Nat) :=
  (pickWrites sp nxt ans y ∨ switchWrites sp cur old nxt y) ∨ reloadWrites tf nxt y

structure Preserved (r : KernelRun) (k l : Nat) (nxt : Slot) (ans : Option Word) : Prop where
  quiet : ∀ j, k ≤ j → j < l → NoIssue r j
  descriptors : ∀ (s : Slot) (x : Word), area (field s 776) 128 x.toNat → (M r l)[x]? = (M r k)[x]?
  files : ∀ x : Word, 0x211d60 ≤ x.toNat → x.toNat < 0x212960 → (M r l)[x]? = (M r k)[x]?
  tables : ∀ x : Word, 0x1a00000 ≤ x.toNat → x.toNat < 0x21a00000 → (M r l)[x]? = (M r k)[x]?
  high : ∀ x : Word, remoteByte x → ¬ (ans.isSome ∧ transferByte nxt x.toNat) →
    (M r l)[x]? = (M r k)[x]?
  untouched : ans = none → High (M r l) (M r k)
  pipes : ans = none → ∀ x : Word, 0x212960 ≤ x.toNat → x.toNat < 0x62a980 →
    (M r l)[x]? = (M r k)[x]?

def possible (nxt : Slot) (ans : Option Word) (y : Nat) :=
  privateData y ∨ (ans.isSome ∧ transferByte nxt y)

theorem possiblePick (hi : sp.toNat + 8 ≤ 0x1600000) (hit : pickWrites sp nxt ans j) :
    possible nxt ans j := by
  rcases hit with ⟨lo,lt⟩|⟨ok,commit|xfer⟩
  · exact .inl (.inl ⟨lo,by omega⟩)
  · refine .inl (.inr (.inr ⟨nxt,?_⟩))
    unfold commitBytes area at commit
    rw [fieldNat _ (by decide),fieldNat _ (by decide)] at commit
    unfold area; rw [procNat]; omega
  · exact .inr ⟨ok,xfer⟩

theorem possiblePost (room : Room sp 128) (t : Dest sp tf)
    (hit : switchWrites sp cur old nxt j ∨ reloadWrites tf nxt j) : privateData j := by
  have lo := room.lo
  have hi := room.hi
  have stack (st : area (down sp 48) 8 j) : privateData j := by
    unfold area at st; rw [room.downNat 48 (by decide)] at st
    exact .inl (by omega)
  rcases hit with ((st|⟨_,own|⟨s,_,fx⟩⟩)|st|⟨_,now⟩)|dst|mode
  · exact stack st
  · have : (0x20d1f8 : Word).toNat = 0x20d1f8 := rfl
    unfold area at own; exact .inr (.inl (by omega))
  · unfold area at fx
    exact .inr (.inr ⟨s,by unfold area; omega⟩)
  · exact stack st
  · have : (0x20d1f0 : Word).toNat = 0x20d1f0 := rfl
    unfold area at now; exact .inr (.inl (by omega))
  · have := t.lo; have := t.hi
    unfold area at dst; exact .inl (by omega)
  · unfold area at mode; rw [fieldNat _ (by decide)] at mode
    exact .inr (.inr ⟨nxt,by unfold area; rw [procNat]; omega⟩)

theorem possibleSchedule (room : Room sp 128) (t : Dest sp tf)
    (hit : scheduleWrites sp tf cur old nxt ans j) : possible nxt ans j := by
  rcases hit with (pk|sw)|rl
  · exact possiblePick room.hi pk
  · exact .inl (possiblePost (cur := cur) (old := old) room t (.inl sw))
  · exact .inl (possiblePost (cur := cur) (old := old) room t (.inr rl))

theorem preserve (tr : Trail r k l (possible nxt ans)) : Preserved r k l nxt ans := by
  have high (x : Word) (hx : remoteByte x) (ex : ¬ (ans.isSome ∧ transferByte nxt x.toNat)) :
      (M r l)[x]? = (M r k)[x]? := by
    apply tr.byte x (.inr hx)
    rintro (pr|bad)
    · have := privateBounds pr; unfold remoteByte at hx; omega
    · exact ex bad
  refine ⟨tr.quiet,?_,?_,?_,high,?_,?_⟩
  · intro s x fd
    unfold area at fd; rw [fieldNat _ (by decide)] at fd
    apply tr.byte x (.inl (by omega))
    rintro ((stk|g|⟨i,f⟩)|⟨_,tr⟩)
    · omega
    · omega
    · unfold area at f; rw [procNat] at f
      by_cases h : i.val ≤ s.val <;> omega
    · have := transferHigh tr; omega
  · intro x lo hi
    apply tr.byte x (.inl (by omega))
    rintro (pr|⟨_,tr⟩)
    · have := privateBounds pr; omega
    · have := transferHigh tr; omega
  · intro x lo hi
    apply high x (.inl ⟨lo,hi⟩)
    intro hit; have := transferHigh hit.2; omega
  · intro h x hx; exact high x hx (by simp [h])
  · intro h x lo hi
    apply tr.byte x (.inl (by omega))
    rintro (pr|⟨ok,_⟩)
    · have := privateBounds pr; omega
    · simp [h] at ok

theorem Picked.preserves {Post : Nat → Nat → Prop} (p : Picked r k l root sp ret nxt ans Post)
    (room : Room sp 80) : Preserved r k l nxt ans :=
  preserve (p.trail.widen (fun _ => possiblePick room.hi))

theorem chosenWord {Post : Nat → Nat → Prop} (a : Chosen r k l sp tf ret cur nxt ans Post)
    (i : Nat) (hi : i < 22) :
    D r l (row nxt i) 64 =
      if i = 14 then ans.getD (D r k (row nxt i) 64) else D r k (row nxt i) 64 := by
  have same (skip : i ≠ 14 ∨ ans = none) : D r l (row nxt i) 64 = D r k (row nxt i) 64 := by
    apply a.trail.read _ _ (by rw [rowNat _ hi]; omega)
    intro y hit
    unfold area at hit; rw [rowNat _ hi] at hit
    rintro (⟨lo,_⟩|⟨ok,commit|tr⟩)
    · omega
    · have ne := skip.resolve_right (by intro eq; simp [eq] at ok)
      unfold commitBytes area at commit
      rw [fieldNat _ (by decide),fieldNat _ (by decide)] at commit
      omega
    · have := transferHigh tr; omega
  split
  · rename_i eq
    subst i
    cases ha : ans with
    | none => exact same (.inr ha)
    | some v => exact a.result v ha
  · rename_i ne; exact same (.inl ne)

end Sched
end JobChannel.HTTPS.Agent.Low
