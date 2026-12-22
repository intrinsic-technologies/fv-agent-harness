import Kernel.Proofs.ColdGuardSlotFcntlAlias

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRun (lm Balanced Ends)
open Kernel.Proofs.Direct.FsRecovery (descriptor_nat descriptor_reads reference_count reference_nat)

open Kernel.Proofs.Direct.FsRun (points)

variable {x : View} {p : Fin 16} {ret dst : Addr} {r : Ram} {a : Action}

def fixed (x : View) (p : Fin 16) (a : Action) (q : Addr) :=
  0x211d60 ≤ q.toNat ∧ q.toNat < 0x62a9f0 ∧
  ∀ d, a = .dup d → Valid (file x.ram p x.regs[6]) →
    ¬ Window (refAddr (file x.ram p x.regs[6])).toNat 4 q

theorem Updates.fixed (u : Updates x p ret r a) : Frame (Fcntl.fixed x p a) x.ram r := by
  refine u.inputs.mono ?_
  rintro q ⟨lo,hi,safe⟩
  refine ⟨Workspace.input (.inl ⟨by omega,hi⟩),?_⟩
  cases u.change with
  | reply => trivial
  | setfd src =>
    have addr := slot_nat p src.small
    have flag := flag_nat p src.small
    have small := src.small
    change q ≠ flagAddr p x.regs[6]
    intro e
    rw [e] at lo
    omega
  | dup d src found =>
    have start := src.stack.lower
    have addr := slot_nat p found.upper
    have bound := found.upper
    exact ⟨by unfold Window; omega,safe d rfl src.valid,by unfold Window; omega⟩

theorem Updates.above (u : Updates x p ret r a) :
    Frame (fun q => 0x212960 ≤ q.toNat ∧ q.toNat < 0x62a9f0) x.ram r := by
  refine u.fixed.mono ?_
  rintro q ⟨lo,hi⟩
  refine ⟨by omega,hi,?_⟩
  intro d _ ok
  have addr := ref_nat ok
  have high := ok.2
  unfold Window
  omega

theorem Updates.field (u : Updates x p ret r a) (j : Fin 128)
    (off : Nat) (high : off+4 ≤ 24)
    (same : 4 ≤ off ∨ (off = 0 ∧ ∀ d, a = .dup d → (file x.ram p x.regs[6]).toNat ≠ j.val+1)) :
    memLoad r (openFileAddr lm j.val + bump off) 32 =
      memLoad x.ram (openFileAddr lm j.val + bump off) 32 := by
  have addr : (openFileAddr lm j.val).toNat = 0x211d60 + 24*j.val := reference_nat j.isLt
  have offset : (openFileAddr lm j.val + bump off).toNat = (openFileAddr lm j.val).toNat + off :=
    addr_sum _ off (by omega)
  apply u.fixed.load
  refine ⟨by omega,by omega,?_⟩
  intro q l h
  refine ⟨by omega,by omega,?_⟩
  intro d dup ok
  have ref := ref_nat ok
  have nonzero := ok.1
  unfold Window
  rcases same with big | ⟨eq,miss⟩
  · omega
  · have := miss d dup
    omega

theorem Updates.untouched (u : Updates x p ret r a) (j : Fin 128)
    (same : ∀ d, a = .dup d → (file x.ram p x.regs[6]).toNat ≠ j.val+1) :
    ramReadU32 r (openFileAddr lm j.val) = ramReadU32 x.ram (openFileAddr lm j.val) := by
  have read := u.field j 0 (by decide) (.inr ⟨rfl,same⟩)
  rw [bump,BitVec.add_zero] at read
  apply UInt32.toNat_inj.mp
  rw [← reference_count,← reference_count,read]

theorem Updates.added (u : Updates x p ret r (.dup dst)) :
    Source x p ret ∧ WordCompare.Alloc.Inline.Selected x.ram p x.regs[1].toNat dst ∧
    file r p dst = file x.ram p x.regs[6] ∧
    refValue r (file x.ram p x.regs[6]) = refValue x.ram (file x.ram p x.regs[6]) + 1 := by
  cases u.change
  refine ⟨by assumption,by assumption,?_,by assumption⟩
  exact (show Written x.ram r p dst (file x.ram p x.regs[6])
    (copiedFlag (flags x.ram p x.regs[6]) x.regs[2]) from by assumption).number

theorem Updates.incremented (u : Updates x p ret r (.dup dst)) (bal : Balanced x.ram)
    (j : Fin 128) (hit : (file x.ram p x.regs[6]).toNat = j.val+1) :
    (ramReadU32 r (openFileAddr lm j.val)).toNat =
      (ramReadU32 x.ram (openFileAddr lm j.val)).toNat+1 := by
  obtain ⟨_,_,_,refs⟩ := u.added
  have addr : refAddr (file x.ram p x.regs[6]) = openFileAddr lm j.val := by
    rw [refAddr,hit,Nat.add_sub_cancel]
    rfl
  unfold refValue at refs
  rw [addr] at refs
  have bound := bal.bound j
  rw [← reference_count] at bound
  rw [← reference_count,← reference_count,refs,BitVec.toNat_add]
  exact Nat.mod_eq_of_lt (by change (memLoad _ _ 32).toNat + 1 < 2^32; omega)

theorem Updates.references (u : Updates x p ret r (.dup dst)) (bal : Balanced x.ram) (j : Fin 128) :
    (ramReadU32 r (openFileAddr lm j.val)).toNat =
      (ramReadU32 x.ram (openFileAddr lm j.val)).toNat +
        if (file x.ram p x.regs[6]).toNat = j.val+1 then 1 else 0 := by
  split
  · exact u.incremented bal j (by assumption)
  · rename_i ne
    rw [u.untouched j (fun _ _ => ne),Nat.add_zero]

theorem Updates.balanced (u : Updates x p ret r a) (bal : Balanced x.ram) : Balanced r := by
  cases a with
  | reply =>
    exact bal.frame (fun i d => (u.other i d (by intros; contradiction)).number.symm)
      fun j => (u.untouched j (by intros; contradiction)).symm
  | setfd =>
    exact bal.frame (fun i d => (u.other i d (by intros; contradiction)).number.symm)
      fun j => (u.untouched j (by intros; contradiction)).symm
  | dup v =>
    obtain ⟨_,found,recd,_⟩ := u.added
    apply bal.replace p (index v found.upper)
    · intro i d ne
      refine (u.other i d ?_).number.symm
      intro t eq
      cases eq
      exact ne.imp_right fun h e => h (Fin.ext e)
    · intro j
      have zero := selected_empty found
      rw [u.references bal j,points,points,number_at _ p found.upper,
        number_at _ p found.upper,zero,recd]
      change _ + (if (0#16).toNat = j.val+1 then 1 else 0) = _
      rw [ite_eq_right (show (0#16).toNat ≠ j.val+1 by simp),Nat.add_zero]
      rfl

theorem Updates.liveRefs (u : Updates x p ret r a) (bal : Balanced x.ram) (j : Fin 128) :
    (openFile r j).refs = 0 ↔ (openFile x.ram j).refs = 0 := by
  rw [Direct.FsRecovery.file_refs,Direct.FsRecovery.file_refs]
  by_cases same : ∀ d, a = .dup d → (file x.ram p x.regs[6]).toNat ≠ j.val+1
  · rw [u.untouched j same]
  cases a with
  | reply => exact False.elim (same (by intros; contradiction))
  | setfd => exact False.elim (same (by intros; contradiction))
  | dup v =>
    have hit : (file x.ram p x.regs[6]).toNat = j.val+1 :=
      Classical.byContradiction fun h => same fun _ _ => h
    obtain ⟨src,_⟩ := u.added
    have nz := bal.holds p (index _ src.small) j (by rw [number_at]; exact hit)
    have pos : (ramReadU32 x.ram (openFileAddr lm j.val)).toNat ≠ 0 :=
      fun e => nz (UInt32.toNat_inj.mp e)
    rw [u.incremented bal j hit]
    omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
