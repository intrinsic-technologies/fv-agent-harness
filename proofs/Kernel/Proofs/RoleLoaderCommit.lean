import Kernel.Proofs.RoleLoaderSites
import Kernel.Proofs.RoleLoaderContext

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {i : Fin 16} {x y : View} {m : Ram} {entry sp endVa : Addr}

theorem proc_inside (i : Fin 16) : Inside Workspace (proc i) 912 := by
  have := proc_nat i
  exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩

def setBreak (m : Ram) (i : Fin 16) (endVa : Addr) : Ram :=
  memStore (memStore m (proc i + 0x2e8) endVa) (proc i + 0x2f0) endVa

structure Breaks (m : Ram) (i : Fin 16) : Prop where
  lo : 0x100000000 ≤ (memLoad m (proc i + 0x2e8) 64).toNat
  order : (memLoad m (proc i + 0x2e8) 64).toNat ≤ (memLoad m (proc i + 0x2f0) 64).toNat
  hi : (memLoad m (proc i + 0x2f0) 64).toNat ≤ 0x102000000

theorem setBreak_bounds (m : Ram) (i : Fin 16)
    (lo : 0x100000000 ≤ endVa.toNat) (hi : endVa.toNat ≤ 0x102000000) :
    Breaks (setBreak m i endVa) i := by
  have p := proc_nat i
  have sep : Separate (proc i + 0x2f0) 8 (proc i + 0x2e8) 8 := by
    have a : (proc i + 0x2f0).toNat = (proc i).toNat + 0x2f0 := addr_sum _ 0x2f0 (by omega)
    have b : (proc i + 0x2e8).toNat = (proc i).toNat + 0x2e8 := addr_sum _ 0x2e8 (by omega)
    unfold Separate
    omega
  have cur : memLoad (setBreak m i endVa) (proc i + 0x2f0) 64 = endVa := word64_at _ _ _
  have start : memLoad (setBreak m i endVa) (proc i + 0x2e8) 64 = endVa := by
    unfold setBreak
    rw [read_past _ _ _ _ _ sep,word64_at]
  constructor
  · rw [start]; exact lo
  · rw [start,cur]; exact Nat.le_refl _
  · rw [cur]; exact hi

theorem setBreak_frame (m : Ram) (i : Fin 16) (endVa : Addr) :
    Frame (fun p => ¬ Window ((proc i).toNat + 0x2e8) 16 p) m (setBreak m i endVa) := by
  have p := proc_nat i
  have a : (proc i + 0x2f0).toNat = (proc i).toNat + 0x2f0 := addr_sum _ 0x2f0 (by omega)
  have b : (proc i + 0x2e8).toNat = (proc i).toNat + 0x2e8 := addr_sum _ 0x2e8 (by omega)
  unfold setBreak
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_)
    (by omega) ?_
  all_goals
    intro q hq l u
    apply hq
    unfold Window
    omega

structure Written (i : Fin 16) (endVa : Addr) (x y : View) : Prop where
  pc : y.pc = 0x20186c
  addr : y.regs[0] = endVa
  regs : KeepsRegs [0] x.regs y.regs
  flags : y.flags = x.flags
  mem : y.ram = setBreak x.ram i endVa
  bounds : Breaks y.ram i

theorem break_stores (pc : x.pc = 0x20185a) (bx : x.regs[3] = proc i)
    (info : Inside Inputs (x.regs[15]+8) 8)
    (read : memLoad x.ram (x.regs[15]+8) 64 = endVa)
    (lo : 0x100000000 ≤ endVa.toNat) (hi : endVa.toNat ≤ 0x102000000) :
    Cert 3 x (Written i endVa x) := by
  have start := (proc_inside i).sub 744 8 (by decide)
  have cur := (proc_inside i).sub 752 8 (by decide)
  have rd : memLoad x.ram (x.regs[15]+8#64) 64 = endVa := read
  apply Cert.atPc pc
  wide_step ip20185a
  · exact info
  rw [rd]
  wide_step ip20185e
  · rw [bx]; exact start
  wide_step ip201865
  · rw [bx]; exact cur
  rw [bx]
  apply Cert.done
  refine ⟨rfl,by simp,?_,rfl,rfl,setBreak_bounds x.ram i lo hi⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep]

theorem Written.context (h : Written i endVa x y) (old : Context x.ram i entry sp) :
    Context y.ram i entry sp := by
  rw [h.mem]
  apply old.frame
  refine (setBreak_frame _ _ _).mono ?_
  intro p hp
  unfold ContextRegion SavedRegion Window at hp
  unfold Window
  omega

end Kernel.Proofs.Direct.RoleLoader
