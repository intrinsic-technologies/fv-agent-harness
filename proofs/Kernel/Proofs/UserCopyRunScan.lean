import Kernel.Proofs.UserCopyRunLeaf
import Kernel.Proofs.UserCopyRunGeometry

namespace Kernel.Proofs.Direct.UserCopy.Leaf
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def fault : Addr := 0xfffffffffffffff2

structure Cursor (huge wr : Bool) (i : Fin 16) (s va stop : Addr) (x y : View) : Prop extends
    Fixed s x y where
  pc : y.pc = probePC huge
  bits : y.regs[1] = mask huge wr
  vaReg : y.regs[6] = va
  upper : y.regs[2] = stop
  addressReg : y.regs[7] = base huge i
  deltaReg : y.regs[8] = delta huge
  ax : y.regs[0] = if huge then fault else 0

structure After (huge wr : Bool) (i : Fin 16) (s va stop : Addr) (x y : View) : Prop extends
    Fixed s x y where
  bits : y.regs[1] = mask huge wr
  vaReg : y.regs[6] = va
  upper : y.regs[2] = stop
  addressReg : y.regs[7] = base huge i
  deltaReg : y.regs[8] = delta huge
  ax : y.regs[0] = if huge then fault else 0

variable {huge wr : Bool} {i : Fin 16} {s va stop ret : Addr} {x y z : View}

theorem Cursor.probe (r : Cursor huge wr i s va stop x y) (h : Bounds huge va stop) :
    Cert 6 y (fun z => After huge wr i s va stop x z ∧
      z.pc = if denied huge wr (savedBP s x) (address huge i va) then deniedPC huge
             else advancePC huge) := by
  refine (Leaf.probe r.pc r.vaReg r.addressReg r.deltaReg r.bits (h.safe i)).weaken ?_
  intro z p
  have keep (k : Nat) (lt : k < 32) (ne : k ≠ 9) : z.regs[k] = y.regs[k] :=
    p.regs _ lt (by simp [ne])
  exact ⟨⟨r.toFixed.step p.mem (p.regs.mono (by simp)),
    (keep 1 (by decide) (by decide)).trans r.bits,
    (keep 6 (by decide) (by decide)).trans r.vaReg,
    (keep 2 (by decide) (by decide)).trans r.upper,
    (keep 7 (by decide) (by decide)).trans r.addressReg,
    (keep 8 (by decide) (by decide)).trans r.deltaReg,
    (keep 0 (by decide) (by decide)).trans r.ax⟩, by rw [p.pc,r.mem]; rfl⟩

theorem After.advance (a : After huge wr i s va stop x y) (pc : y.pc = advancePC huge) :
    Cert 3 y (fun z => After huge wr i s (next huge va) stop x z ∧
      z.pc = if (next huge va).toNat < stop.toNat then probePC huge else passedPC huge) := by
  refine (Leaf.advance pc a.vaReg a.upper).weaken ?_
  intro z t
  have keep (k : Nat) (lt : k < 32) (ne : k ≠ 6) : z.regs[k] = y.regs[k] :=
    t.regs _ lt (by simp [ne])
  exact ⟨⟨a.toFixed.step t.mem (t.regs.mono (by simp)),
    (keep 1 (by decide) (by decide)).trans a.bits,t.vaReg,
    (keep 2 (by decide) (by decide)).trans a.upper,
    (keep 7 (by decide) (by decide)).trans a.addressReg,
    (keep 8 (by decide) (by decide)).trans a.deltaReg,
    (keep 0 (by decide) (by decide)).trans a.ax⟩,t.pc⟩

theorem After.cursor (a : After huge wr i s va stop x y) (pc : y.pc = probePC huge) :
    Cursor huge wr i s va stop x y :=
  ⟨a.toFixed,pc,a.bits,a.vaReg,a.upper,a.addressReg,a.deltaReg,a.ax⟩

theorem After.fail (a : After huge wr i s va stop x y) (call : Caller s ret x)
    (pc : y.pc = deniedPC huge) :
    Cert (if huge then 2 else 3) y (Access.Post s ret fault x) := by
  cases huge
  · exact finish .failure call pc a.toFixed
  · have eq : y.regs[0] = fault := a.ax
    rw [← eq]
    exact finish .unchanged call pc a.toFixed

theorem After.done (a : After huge wr i s va stop x y) (call : Caller s ret x)
    (pc : y.pc = passedPC huge) :
    Cert 3 y (Access.Post s ret 0 x) := by
  cases huge
  · refine Cert.bind (m := 2) (passed pc) ?_
    intro z t
    have ax : z.regs[0] = 0 := by rw [t.2.1]; exact a.ax
    have f := a.toFixed.step t.2.2 (by rw [t.2.1]; exact KeepsRegs.refl _ _)
    rw [← ax]
    exact finish .unchanged call t.1 f
  · exact finish .success call pc a.toFixed

theorem Bounds.table (h : Bounds huge va stop) (i : Fin 16) :
    Inside (SlotInit.pages i) (address huge i va) 4 := by
  have loc := h.location i
  rw [← h.off] at loc
  have off := h.smallOff
  have multiple : (offset huge va).toNat % 8 = 0 := by rw [h.off]; omega
  refine ⟨(h.safe i).1,(h.safe i).2.1,fun p lo hi => ?_⟩
  unfold SlotInit.pages Window
  split at loc <;> omega

theorem Bounds.test_frame {m n : Ram} (h : Bounds huge va stop)
    (f : Frame (SlotInit.pages i) m n) (wr : Bool) :
    denied huge wr n (address huge i va) = denied huge wr m (address huge i va) := by
  rw [denied,denied,f.load (n := 32) (h.table i)]

open Classical in
theorem scan_frame (m : Ram) (huge wr : Bool) (i : Fin 16)
    (b : Bounds huge va stop) (fuel : Nat) (enough : stop.toNat - va.toNat ≤ fuel) :
    ∃ n, ∀ {s ret x}, Caller s ret x → Frame (SlotInit.pages i) m (savedBP s x) →
      ∀ y, Cursor huge wr i s va stop x y →
        Cert n y (Access.Post s ret (if Permitted huge wr m i va stop then 0 else fault) x) := by
  induction fuel generalizing va with
  | zero => have := b.before; omega
  | succ n ih =>
    by_cases d : denied huge wr m (address huge i va) = true
    · have fail : ¬ Permitted huge wr m i va stop := by
        intro good
        have := (b.split.mp good).1
        simp [d] at this
      rw [ite_eq_right fail]
      refine ⟨6 + (if huge then 2 else 3),fun {_ _ _} call f y r => (r.probe b).bind ?_⟩
      intro z t
      exact t.1.fail call (t.2.trans (ite_eq_left ((b.test_frame f wr).trans d)))
    have ok := Bool.eq_false_iff.mpr d
    have eq : Permitted huge wr m i va stop ↔
        Permitted huge wr m i (next huge va) stop :=
      b.split.trans (and_iff_right ok)
    rw [propext eq]
    by_cases more : (next huge va).toNat < stop.toNat
    · have pos : 0 < stride huge := by cases huge <;> decide
      obtain ⟨k,cont⟩ := ih (b.succ more) (by have := b.inc; omega)
      refine ⟨6 + (3 + k),fun {_ _ _} call f y r => (r.probe b).bind ?_⟩
      intro z t
      refine (t.1.advance (t.2.trans (ite_eq_right (fun bad => d ((b.test_frame f wr).symm.trans bad))))).bind ?_
      intro w v
      exact cont call f w (v.1.cursor (v.2.trans (ite_eq_left more)))
    · have noMore : Permitted huge wr m i (next huge va) stop := by
        intro p lo hi _
        omega
      rw [ite_eq_left noMore]
      refine ⟨6 + (3 + 3),fun {_ _ _} call f y r => (r.probe b).bind ?_⟩
      intro z t
      refine (t.1.advance (t.2.trans (ite_eq_right (fun bad => d ((b.test_frame f wr).symm.trans bad))))).bind ?_
      intro w v
      exact v.1.done call (v.2.trans (ite_eq_right more))

open Classical in
theorem scan (call : Caller s ret x) (huge wr : Bool) (i : Fin 16)
    (b : Bounds huge va stop) (fuel : Nat) (enough : stop.toNat - va.toNat ≤ fuel) :
    ∃ n, ∀ y, Cursor huge wr i s va stop x y →
      Cert n y (Access.Post s ret (if Permitted huge wr (savedBP s x) i va stop then 0 else fault) x) := by
  obtain ⟨n,h⟩ := scan_frame (savedBP s x) huge wr i b fuel enough
  exact ⟨n,h call (Frame.refl _)⟩

end Kernel.Proofs.Direct.UserCopy.Leaf
