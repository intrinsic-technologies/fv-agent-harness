import Kernel.Spec.Guarantees.ProcessView.Calls
import Kernel.Proofs.FsRunChannels

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

namespace Kernel.Proofs.Direct.ProcessDescriptors
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView

def Rebinds (x : PlatformState) (fd : Nat) : Prop :=
  match x.cpu.GPR[0].toNat with
  | 5 => x.cpu.GPR[7].toNat = fd
  | 23 | 25 | 28 | 29 => True
  | _ => False

def bootIndex (p : Rings.Pipe) (write : Bool) : Nat :=
  2 * p.val + (if write then 1 else 0)

def Bound (s : TraceStates) (i : Slot) (j : Nat) (fd : Fin 32) : Prop :=
  ∃ (p : Rings.Pipe) (write : Bool), bootIndex p write + 1 = Transport.endpoint i.val fd.val ∧
    Transport.bootPipe link s j p.val ∧
    ∃ o : Fin 128, o.val = bootIndex p write ∧ descriptor (s j) i fd o ∧
      let addr := Transport.openFileAddr link o.val
      ramReadU32 (s j).cpu.external (addr + 4) = (if write then 4 else 3) ∧
      (ramReadU32 (s j).cpu.external (addr + 8)).toNat = p.val

variable {s : TraceStates} {i : Slot} {j k : Nat} {fd : Fin 32}

theorem Bound.endpoint (h : Bound s i j fd) (sel : fd.val = (s j).cpu.GPR[7].toNat) :
    ∃ (p : Rings.Pipe) (write : Bool),
      bootIndex p write + 1 = Transport.endpoint i.val fd.val ∧ Endpoint s i j p write := by
  obtain ⟨p,write,idx,boot,o,_,desc,kind,obj⟩ := h
  exact ⟨p,write,idx,boot,fd,o,sel,desc,kind,obj⟩

private theorem toUInt32_small (n : Nat) (h : n < 8) : n.toUInt32.toNat = n := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7)
    with e|e|e|e|e|e|e|e <;> subst e <;> decide

theorem bound_first (top : Transport.initialTopology link s k) (first : FirstUser s k)
    (nz : Transport.endpoint i.val fd.val ≠ 0) : Bound s i k fd := by
  obtain ⟨num,_⟩ := FsRun.boot_fd top i fd
  have roles := FsRun.endpoint_cases (i := i) (fd := fd) rfl nz
  generalize hn : Transport.endpoint i.val fd.val = n at num nz roles ⊢
  have lo : 1 ≤ n := by omega
  have hi : n ≤ 8 := by rcases roles with ⟨_,h|h⟩|⟨_,h|h⟩|⟨_,h|h|h|h⟩ <;> omega
  have bound : n - 1 < 8 := by omega
  obtain ⟨refs,tag,obj,_⟩ := top.2.2.2.2.2 ⟨n-1,bound⟩
  have pipe : (n-1)/2 < 4 := by omega
  have idx : bootIndex ⟨(n-1)/2,pipe⟩ (decide ((n-1)%2 = 1)) = n - 1 := by
    unfold bootIndex
    by_cases odd : (n-1)%2 = 1 <;> simp only [odd, decide_true, decide_false] <;> simp <;> omega
  refine ⟨⟨(n-1)/2,pipe⟩,decide ((n-1)%2 = 1),by rw [idx]; omega,
    FsRun.boot_used top ⟨first.1,first.2⟩ pipe,⟨n-1,by omega⟩,idx.symm,⟨?_,?_⟩,?_,?_⟩
  · change (ramReadU16 (s k).cpu.external (Transport.fdAddr link i fd)).toNat = n - 1 + 1
    rw [num]
    omega
  · change ramReadU32 (s k).cpu.external (Transport.openFileAddr link (n-1)) ≠ 0
    rw [refs]
    decide
  · change ramReadU32 (s k).cpu.external (Transport.openFileAddr link (n-1) + 4) = _
    rw [tag]
    by_cases odd : (n-1)%2 = 1
    · simp only [odd, decide_true]
      decide
    · have even : (n-1)%2 = 0 := by omega
      simp only [even]
      decide
  · change (ramReadU32 (s k).cpu.external (Transport.openFileAddr link (n-1) + 8)).toNat = (n-1)/2
    rw [obj]
    exact toUInt32_small _ (by omega)

end Kernel.Proofs.Direct.ProcessDescriptors
