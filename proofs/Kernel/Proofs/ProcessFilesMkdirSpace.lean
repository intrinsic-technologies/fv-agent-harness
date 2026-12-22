import Kernel.Proofs.VisitMkdirFilter
import Kernel.Proofs.ProcessFilesMkdirDecision

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.Signed
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.KernelObjects.Ramfs (inoId inoNlink inodeAddr_bounds)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd HistKept EndAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath (FilterBytes)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {m : Ram} {i : Nat}

def Space (m : Ram) : Prop := ∃ p, 0 < p ∧ p < 256 ∧ inoId m p = 0

def Room (i : Fin 16) (rs : Regs) (z : View) : Prop :=
  ∃ d, memLoad z.ram 0x123fedc 32 = BitVec.ofNat 32 d ∧ d < 256 ∧
    inoNlink (parentRam z.ram d) d ≠ 0 ∧ deniedBits i (parentRam z.ram d) d &&& 3 = 0 ∧
    nextInode (uidRam i (parentRam z.ram d)) ≠ 0xffffffffffffffff ∧
    ∃ p, 0 < p ∧ p < 256 ∧ inoId (modeRam (uidRam i (parentRam z.ram d)) rs[2]) p = 0

theorem Room.words {a : Fin 16} {rs : Regs} {z : View} (r : Room a rs z) :
    let d := (memLoad z.ram 0x123fedc 32).toNat
    inoNlink (parentRam z.ram d) d ≠ 0 ∧ deniedBits a (parentRam z.ram d) d &&& 3 = 0 ∧
    nextInode (uidRam a (parentRam z.ram d)) ≠ 0xffffffffffffffff ∧
    Space (modeRam (uidRam a (parentRam z.ram d)) rs[2]) := by
  obtain ⟨d,word,hi,link,perm,small,space⟩ := r
  have eq : (memLoad z.ram 0x123fedc 32).toNat = d := by
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [eq]
  exact ⟨link,perm,small,space⟩

theorem scanFree (m : Ram) (fuel : Nat) (stop : i + fuel = 256)
    (space : ∃ p, i ≤ p ∧ p < 256 ∧ inoId m p = 0) :
    ∃ cost j, i ≤ j ∧ j < 256 ∧ inoId m j = 0 ∧
      ∀ x, MkdirScan m i x → x.pc = 0x2046e0 →
        PhysicalJournal.Cert cost x (fun y => y.pc = 0x2046f7 ∧ MkdirTested m j y) := by
  induction fuel generalizing i with
  | zero =>
    obtain ⟨p,lo,hi,_⟩ := space
    omega
  | succ n ih =>
    obtain ⟨p,lo,hi,free⟩ := space
    by_cases empty : inoId m i = 0
    · refine ⟨4,i,Nat.le_refl i,by omega,empty,fun x h pc =>
        (PathsReplay.Direct.SlotModel.FsRun.Paths.MkdirScan.probe h pc (by omega)).weaken ?_⟩
      rintro y ⟨ip,test⟩
      exact ⟨ip.trans (ite_eq_left empty),test⟩
    have diff : i ≠ p := by intro eq; exact empty (eq.symm ▸ free)
    obtain ⟨cost,j,low,bound,vacant,run⟩ := ih (i := i+1) (by omega) ⟨p,by omega,hi,free⟩
    refine ⟨10+cost,j,by omega,bound,vacant,fun x h pc =>
      (PathsReplay.Direct.SlotModel.FsRun.Paths.MkdirScan.skip h pc (by omega) empty).bind ?_⟩
    rintro y ⟨ip,next⟩
    exact run y next (ip.trans (ite_eq_right (by omega)))

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.Signed
