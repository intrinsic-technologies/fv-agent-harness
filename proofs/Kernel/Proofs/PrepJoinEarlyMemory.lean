import Kernel.Proofs.Certificate
import Kernel.Proofs.PrepRam
import Kernel.Proofs.LoaderSpanMemory
import Kernel.Proofs.PrepNmiBase

namespace Kernel.Proofs.Direct.PrepJoin.Early
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

structure Matches (x y : View) : Prop where
  pc : y.pc = x.pc
  regs : y.regs = x.regs
  flags : y.flags = x.flags
  mem : Frame (fun p => ¬ PrepNmi.Scratch true p) x.ram y.ram

variable {x y z : View} {m n : Ram} {d : Write} {p : Addr}

theorem Matches.refl (x : View) : Matches x x := ⟨rfl,rfl,rfl,Frame.refl _⟩

theorem Matches.trans (h : Matches x y) (g : Matches y z) : Matches x z :=
  ⟨g.pc.trans h.pc,g.regs.trans h.regs,g.flags.trans h.flags,h.mem.trans g.mem⟩

theorem Matches.apply (h : Matches x y) (op : Effect) :
    Matches (op.apply x) (op.apply y) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  change Frame _ (op.write.ram x.ram) (op.write.ram y.ram)
  cases op.write with
  | none => exact h.mem
  | store a v => exact h.mem.storeBoth a v

theorem local_of_mem {op : Form} (h : ∀ (x : View) (m : Ram),
    Frame (fun p => ¬ PrepNmi.Scratch true p) x.ram m → op.guard x →
    op.guard {x with ram := m} ∧ ∀ q, op.eval {x with ram := m} q = op.eval x q) :
    ∀ {x y}, Matches x y → op.guard x → op.guard y ∧ ∀ q, op.eval y q = op.eval x q := by
  intro x y eq g
  have ey : y = {x with ram := y.ram} := by
    cases x
    cases y
    obtain ⟨rfl,rfl,rfl,_⟩ := eq
    rfl
  rw [ey]
  exact h x _ eq.mem g

def Allowed : Write → Prop
  | .none => True
  | .store (n := bits) a _ => 0x1201000 ≤ a.toNat ∧ a.toNat + bits/8 ≤ 0x1204069

def TableByte (p : Addr) : Prop := 0x1201000 ≤ p.toNat ∧ p.toNat < 0x1204069

theorem TableByte.declared {w : InitialWorld} (h : TableByte p) : DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p :=
  .inr (.inl ⟨Nat.le_trans (by decide) h.1, Nat.lt_of_lt_of_le h.2 (by decide)⟩)

theorem Allowed.frame (h : Allowed d) (m : Ram) :
    Frame (fun p => ¬ TableByte p) m (d.ram m) := by
  cases d with
  | none => exact Frame.refl _
  | @store bits a v =>
    change 0x1201000 ≤ a.toNat ∧ a.toNat + bits/8 ≤ 0x1204069 at h
    apply PrepRam.store_frame
    refine ⟨by omega,?_⟩
    intro p hp
    unfold TableByte at hp
    omega

theorem Allowed.pages (h : Allowed d) (m : Ram) : Frame BootPT.used m (d.ram m) := by
  apply (h.frame m).mono
  intro p hp hit
  have := hp.area
  unfold TableByte at hit
  unfold BootPT.area at this
  omega

theorem Allowed.code (h : Allowed d) (m : Ram) : Frame imm m (d.ram m) := by
  apply (h.frame m).mono
  intro p hp hit
  unfold TableByte at hit
  unfold imm inText inRO at hp
  omega

theorem Allowed.tables (h : Allowed d) (m : Ram) : Frame (PrepNmi.Area true) m (d.ram m) := by
  apply (h.frame m).mono
  intro p hp hit
  unfold TableByte at hit
  simp only [PrepNmi.Area,↓reduceIte] at hp
  omega

theorem Allowed.stack (h : Allowed d) (m : Ram) : Frame (PrepNmi.Scratch true) m (d.ram m) := by
  apply (h.frame m).mono
  intro p hp hit
  have := hp.range
  unfold TableByte at hit
  omega

theorem backed_resume {early : Bool} {r : PhysRange} (h : Backed m r)
    (stack : PrepNmi.Backed early n) (hf : Frame (fun p => ¬ PrepNmi.Scratch early p) m n) :
    Backed n r := by
  intro p hp
  by_cases scratch : PrepNmi.Scratch early p
  · exact stack _ scratch
  · change (peek n p).isSome
    rw [hf p scratch]
    exact h p hp

theorem backed_write {r : PhysRange} (h : Backed m r) (d : Write) : Backed (d.ram m) r := by
  cases d with
  | none => exact h
  | store a v => exact LoaderSpan.backed_store h a v

theorem writable [Bindings] {s : X86.State Ram} {a : Addr} {size : Nat}
    (bank : Backed s.external ⟨0x100000,0x3ff00000⟩)
    (lo : 0x1201000 ≤ a.toNat) (hi : a.toNat + size ≤ 0x1204069) :
    DataWritable s a size := by
  refine ⟨?_,⟨⟨by omega,.inr (by omega)⟩,?_⟩,?_⟩
  · change a.toNat + size ≤ 2^30
    omega
  · intro i bound
    apply bank
    change 0x100000 ≤ (a + BitVec.ofNat 64 i).toNat ∧ (a + BitVec.ofNat 64 i).toNat < 0x40000000
    rw [addr_sum _ _ (by omega)]
    omega
  · change Apart BootPT.used a size
    refine ⟨by omega,?_⟩
    intro p hp
    have := hp.area
    unfold BootPT.area at this
    omega

end Kernel.Proofs.Direct.PrepJoin.Early
