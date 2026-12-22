import Kernel.Proofs.ColdGuardSlotFcntlRun
import Kernel.Proofs.ColdGuardSlotFcntlFields

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline (Selected)

def outsideDup (x : View) (p : Fin 16) (dst a : Addr) : Prop :=
  ¬ Window (x.regs[4]-56).toNat 56 a ∧
  ¬ Window (refAddr (file x.ram p x.regs[6])).toNat 4 a ∧
  ¬ Window (slotAddr (procAddr p) dst).toNat 3 a

def outside (x : View) (p : Fin 16) : Action → Addr → Prop
  | .reply _ => fun _ => True
  | .setfd => fun a => a ≠ flagAddr p x.regs[6]
  | .dup dst => outsideDup x p dst

variable {x y : View} {p : Fin 16} {ret dst : Addr}

theorem spills_frame (st : Stack x.regs[4]) (dst : Addr) :
    Frame (fun a => ¬ Window (x.regs[4]-56).toNat 56 a) x.ram (spills x dst) :=
  saves_frame st.area { x with regs := Vector.set x.regs 0 dst }

theorem dup_frame (c : Source x p ret) (small : dst.toNat < 32) :
    Frame (outsideDup x p dst) x.ram (dupRam x p dst) := by
  refine ((spills_frame c.stack dst).mono fun _ h => h.1).trans ?_
  refine ((counted_frame _ c.valid).mono fun _ h => h.2.1).trans ?_
  exact (put_frame _ p small _ _).mono fun _ h => h.2.2

theorem dup_written (c : Source x p ret) (small : dst.toNat < 32) :
    Written x.ram (dupRam x p dst) p dst (file x.ram p x.regs[6])
      (copiedFlag (flags x.ram p x.regs[6]) x.regs[2]) := by
  have base := slot_nat p small
  have ref := ref_nat c.valid
  have low := c.stack.lower
  refine (put_written (counted (spills x dst) (file x.ram p x.regs[6]))
    p small _ _).prior ?_
  unfold entry
  refine Eq.trans ((counted_frame (spills x dst) c.valid).load ?_)
    ((spills_frame c.stack dst).load ?_)
  all_goals exact ⟨by omega,by omega,fun _ _ _ h => by unfold Window at h; omega⟩

def refValue (m : Ram) (n : BitVec 16) := memLoad m (refAddr n) 32

theorem dup_reference (c : Source x p ret) (small : dst.toNat < 32) :
    refValue (dupRam x p dst) (file x.ram p x.regs[6]) =
      refValue x.ram (file x.ram p x.regs[6]) + 1 := by
  have base := slot_nat p small
  have ref := ref_nat c.valid
  have high := c.valid.2
  have low := c.stack.lower
  let n := file x.ram p x.regs[6]
  let b := copiedFlag (flags x.ram p x.regs[6]) x.regs[2]
  have kept : refValue (spills x dst) n = refValue x.ram n := by
    apply (spills_frame c.stack dst).load
    dsimp only [n]
    exact ⟨by omega,by omega,fun _ _ _ h => by unfold Window at h; omega⟩
  have tail : refValue (put (counted (spills x dst) n) p dst n b) n =
      refValue (counted (spills x dst) n) n := by
    apply (put_frame _ p small n b).load
    dsimp only [n]
    exact ⟨by omega,by omega,fun _ _ _ h => by unfold Window at h; omega⟩
  refine tail.trans ?_
  have back : refValue (counted (spills x dst) n) n = refValue (spills x dst) n + 1 :=
    read_back (k := 32) _ _ _ (by decide) (by decide)
  exact back.trans (congrArg (· + 1) kept)

theorem Action.present (x : View) (p : Fin 16) (a : Action) (q : Addr)
    (old : (peek x.ram q).isSome) : (peek (a.memory x p) q).isSome := by
  cases a with
  | reply => exact old
  | setfd => exact memStore_isSome _ _ _ _ old
  | dup d =>
    change (peek (dupRam x p d) q).isSome
    unfold dupRam put counted spills saves
    dsimp only
    repeat' first | exact old | refine memStore_isSome _ _ _ _ ?_

inductive Change (x : View) (p : Fin 16) (ret : Addr) (r : Ram) : Action → Prop
  | reply (v : Addr) (same : Frame Inputs x.ram r) : Change x p ret r (.reply v)
  | setfd (src : Source x p ret)
      (recorded : Written x.ram r p x.regs[6] (file x.ram p x.regs[6])
        (setFlag (flags x.ram p x.regs[6]) x.regs[1])) :
      Change x p ret r .setfd
  | dup (d : Addr) (src : Source x p ret) (found : Selected x.ram p x.regs[1].toNat d)
      (recorded : Written x.ram r p d (file x.ram p x.regs[6])
        (copiedFlag (flags x.ram p x.regs[6]) x.regs[2]))
      (refs : refValue r (file x.ram p x.regs[6]) = refValue x.ram (file x.ram p x.regs[6]) + 1) :
      Change x p ret r (.dup d)

def Authorized (x : View) (p : Fin 16) (ret : Addr) : Action → Prop
  | .reply _ => True
  | .setfd => Source x p ret
  | .dup d => Source x p ret ∧ Selected x.ram p x.regs[1].toNat d

theorem authorized (c : Caller x p ret) : Authorized x p ret (action x p) := by
  unfold action
  split
  · rename_i good
    have src := c.source good
    unfold command
    split
    · cases h : choice x p with
      | reply => trivial
      | setfd => exact src
      | dup d => exact ⟨src,choice_selected h⟩
    · split
      · trivial
      · split
        · exact src
        · trivial
  · trivial

theorem Authorized.effects {a : Action} (h : Authorized x p ret a) :
    Change x p ret (a.memory x p) a ∧ Frame (outside x p a) x.ram (a.memory x p) := by
  cases a with
  | reply v => exact ⟨.reply v (.refl _),.refl _⟩
  | setfd =>
    change Source x p ret at h
    exact ⟨.setfd h (set_written _ p h.small _),set_frame _ p h.small _⟩
  | dup d =>
    change Source x p ret ∧ Selected x.ram p x.regs[1].toNat d at h
    exact ⟨.dup d h.1 h.2 (dup_written h.1 h.2.upper) (dup_reference h.1 h.2.upper),
      dup_frame h.1 h.2.upper⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
