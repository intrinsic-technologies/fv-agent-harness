import Kernel.Proofs.SysCallDup2ReleaseRun

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open Kernel.Proofs.Direct.FsRun (Balanced)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll ReleaseP PutEffect)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (Valid counted file flags Stack Caller
  lookupResult status)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {x y : View} {p : Fin 16} {ret : Addr} {words : Nat}

theorem frame_body (b : Body x y) (s : Addr) : frame s y = frame s x := by
  simp only [frame,b.ram,b.regs 5 (by decide) (by decide),b.regs 15 (by decide) (by decide),
    b.regs 14 (by decide) (by decide),b.regs 12 (by decide) (by decide),
    b.regs 3 (by decide) (by decide)]

theorem file_body (b : Body x y) : file y.ram p y.regs[6] = file x.ram p x.regs[6] := by
  simp only [b.ram,b.regs 6 (by decide) (by decide)]

theorem flags_body (b : Body x y) : flags y.ram p y.regs[6] = flags x.ram p x.regs[6] := by
  simp only [b.ram,b.regs 6 (by decide) (by decide)]

theorem releaseCost_body (b : Body x y) (j : Fin 128) :
    releaseCost x y p j = releaseCost x x p j := by
  unfold releaseCost callRam
  rw [frame_body b,file_body b]

theorem notEarly {x : View} {p : Fin 16} (e : ¬ Early x p) :
    x.regs[6].toNat < 32 ∧ x.regs[2].toNat < 32 ∧ Valid (file x.ram p x.regs[6]) := by
  have ok : lookupResult p x = 0 := Classical.byContradiction fun h => e (.inl h)
  have sm : ¬ 31 < x.regs[2].toNat := fun h => e (.inr (.inl h))
  unfold lookupResult at ok
  by_cases big : 31 < x.regs[6].toNat
  · rw [ite_eq_left big] at ok
    exact absurd ok (by decide)
  · rw [ite_eq_right big] at ok
    unfold status at ok
    by_cases v : Valid (file x.ram p x.regs[6])
    · exact ⟨by omega,by omega,v⟩
    · rw [ite_eq_right v] at ok
      exact absurd ok (by decide)

def Dup2Post (x : View) (p : Fin 16) (ret : Addr) (words : Nat) (tables : FdTables x.ram)
    (z : View) : Prop :=
  (Early x p ∧ Fcntl.Returned x ret (earlyResult x p) x.ram z) ∨
  (∃ y, Body x y ∧ ¬ Early x p ∧ file x.ram p x.regs[2] = 0 ∧ z.pc = ret ∧
    z.regs[4] = x.regs[4]+8 ∧ z.regs[0] = x.regs[2] ∧ KeepsRegs [0,1,4] x.regs z.regs ∧
    z.ram = emptyRam x y p) ∨
  (∃ y, ∃ occ : file x.ram p x.regs[2] ≠ 0, ∃ small : x.regs[2].toNat < 32, Body x y ∧
    ¬ Early x p ∧ z.pc = ret ∧ z.regs[4] = x.regs[4]+8 ∧ z.regs[0] = x.regs[2] ∧
    KeepsRegs [0,1,4,6] x.regs z.regs ∧
    ∃ mid, PutEffect (callRam x y p) ((x.regs[4]-40)-8) ((x.regs[4]-40)+32)
      ((file y.ram p y.regs[6]).setWidth 64) (targetIndex x p occ (file_bound tables p small))
      words mid ∧
      z.ram = Fcntl.put mid p x.regs[2] (((file y.ram p y.regs[6]).setWidth 64).setWidth 16)
        (((flags y.ram p y.regs[6]).setWidth 64).setWidth 8 &&& 2))

def tailCost (x : View) (p : Fin 16) (tables : FdTables x.ram) : Nat :=
  if e : Early x p then 0 else
  if h : file x.ram p x.regs[2] = 0 then 26 else
  releaseCost x x p (targetIndex x p h (file_bound tables p (notEarly e).2.1))

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
