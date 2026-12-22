import Kernel.Proofs.Certificate
import Kernel.Proofs.StackRules
import Kernel.Proofs.IntegerRules
import Kernel.Proofs.BranchRules
import Kernel.Proofs.MoveRules

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem local_of_mem {op : Form} (h : ∀ (x : View) (m : Ram), Frame Inputs x.ram m → op.guard x →
    op.guard {x with ram := m} ∧ ∀ sample, op.eval {x with ram := m} sample = op.eval x sample) :
    Local op := by
  intro x y eq g
  have ey : y = {x with ram := y.ram} := by
    cases x; cases y
    obtain ⟨rfl,rfl,rfl,_⟩ := eq
    rfl
  rw [ey]
  exact h x _ eq.mem g

theorem push_local (op) : Local (push op) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem call_local (disp) : Local (call disp) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem move_local (rex m) : Local (move rex m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem imm32_local (op v) : Local (imm32 op v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem xor32_local (m) : Local (xor32 m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem add8_local (rex m v) : Local (add8 rex m v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem compare8_local (rex m v) : Local (compare8 rex m v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem nop_local (pre am) : Local (nop pre am) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem jcc_local (cc disp) : Local (jcc cc disp) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem store32_local (r am) : Local (store32 r am) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem storeImm_local (rex am v) : Local (storeImm rex am v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem pop_local (op) : Local (pop op) := by
  apply local_of_mem
  intro x m fr g
  refine ⟨g,fun sample => ?_⟩
  have rd := fr.load (a := x.sp) (n := 64) g
  simp only [pop,View.sp,View.reg] at rd ⊢
  rw [rd]; rfl

theorem load32_local (r am) : Local (load32 r am) := by
  apply local_of_mem
  intro x m fr g
  refine ⟨g,fun sample => ?_⟩
  have rd := fr.load (a := x.ea am (2+am.tail.length)) (n := 32) g
  let a := x.ea am (2+am.tail.length)
  rw [show (load32 r am).eval {x with ram := m} sample =
      Effect.mk (x.pc + BitVec.ofNat 64 (2+am.tail.length))
        (x.put (gprNumber 0 0 r) ((memLoad m a 32).setWidth 64)) x.flags .none from rfl]
  unfold a; rw [rd]; rfl

theorem ret_local : Local ret := by
  apply local_of_mem
  intro x m fr g
  have rd := fr.load (a := x.sp) (n := 64) g.1
  refine ⟨⟨g.1,?_⟩,fun sample => ?_⟩
  · change (memLoad m x.sp 64).toNat < 2^30
    rw [rd]; exact g.2
  · change Effect.mk (memLoad m x.sp 64) (x.put 4 (x.sp+8)) x.flags .none = _
    rw [rd]; rfl

end Kernel.Proofs.Direct.Form
