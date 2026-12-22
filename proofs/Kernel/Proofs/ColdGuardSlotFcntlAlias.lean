import Kernel.Proofs.ColdGuardSlotFcntl
import Kernel.Proofs.FsRunActive
import Kernel.Proofs.FsRunEdges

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

def index (fd : Addr) (small : fd.toNat < 32) : Fin 32 := ⟨fd.toNat,small⟩

theorem fd_address (p : Fin 16) {fd : Addr} (small : fd.toNat < 32) :
    fdAddr lm p (index fd small) = slotAddr (procAddr p) fd := by
  rw [Direct.FsRecovery.descriptor_addr]
  simp only [index,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rfl

theorem number_at (m : Ram) (p : Fin 16) {fd : Addr} (small : fd.toNat < 32) :
    ramReadU16 m (fdAddr lm p (index fd small)) = UInt16.ofBitVec (file m p fd) := by
  apply UInt16.toBitVec_inj.mp
  rw [← (descriptor_reads m p _).1,fd_address p small]
  rfl

theorem mark_at (m : Ram) (p : Fin 16) {fd : Addr} (small : fd.toNat < 32) :
    Direct.FsRun.marked (ramReadU32 m (fdAddr lm p (index fd small))) ↔
      flags m p fd &&& 2 ≠ 0 := by
  rw [Direct.FsRun.marked,Direct.FsRecovery.kernel_flag_iff,fd_address p small,flags,flag_offset]

structure Alias (m r : Ram) (i : Fin 16) (d src : Fin 32) : Prop where
  number : ramReadU16 r (fdAddr lm i d) = ramReadU16 m (fdAddr lm i src)
  marker : Direct.FsRun.marked (ramReadU32 m (fdAddr lm i src)) →
    Direct.FsRun.marked (ramReadU32 r (fdAddr lm i d))

variable {x : View} {p i : Fin 16} {ret fd dst : Addr} {d : Fin 32} {m r : Ram} {a : Action}

theorem Written.aliasOf {b : BitVec 8} (w : Written m r p dst (file m p fd) b)
    (small : fd.toNat < 32) (bound : dst.toNat < 32)
    (marked : b &&& 2 = flags m p fd &&& 2) :
    Alias m r p (index dst bound) (index fd small) := by
  constructor
  · rw [number_at _ p bound,number_at _ p small,w.number]
  · rw [mark_at _ p small,mark_at _ p bound,w.flag,marked]
    exact id

theorem unchanged (f : Frame (fun q => Inputs q ∧ outside x p a q) x.ram r)
    (i : Fin 16) (d : Fin 32)
    (safe : ∀ q : Addr, (fdAddr lm i d).toNat ≤ q.toNat → q.toNat < (fdAddr lm i d).toNat+4 →
      outside x p a q) : Alias x.ram r i d d := by
  have addr := descriptor_nat i d
  have same : Direct.FsRecovery.entry r i d = Direct.FsRecovery.entry x.ram i d := by
    apply f.load
    exact ⟨by omega,by omega,fun q l u => ⟨Workspace.input (.inl ⟨by omega,by omega⟩),safe q l u⟩⟩
  have fields := Direct.FsRecovery.same_entry same
  exact ⟨fields.1,by rw [fields.2]; exact id⟩

theorem away_slot (small : fd.toNat < 32)
    (ne : i ≠ p ∨ d ≠ index fd small) (q : Addr)
    (l : (fdAddr lm i d).toNat ≤ q.toNat) (u : q.toNat < (fdAddr lm i d).toNat+4) :
    ¬ Window (slotAddr (procAddr p) fd).toNat 4 q := by
  have addr : (fdAddr lm i d).toNat = 0x20d210 + 912*i.val + 776 + 4*d.val := descriptor_nat i d
  have chosen := slot_nat p small
  intro inside
  unfold Window at inside
  have eq : i.val = p.val := by omega
  have idx : d.val = fd.toNat := by omega
  exact ne.elim (fun n => n (Fin.ext eq)) (fun n => n (Fin.ext idx))

theorem Updates.other (u : Updates x p ret r a) (i : Fin 16) (d : Fin 32)
    (other : ∀ v, a = .dup v → i ≠ p ∨ d.val ≠ v.toNat) : Alias x.ram r i d d := by
  obtain ⟨change,f,_⟩ := u
  cases change with
  | reply => exact unchanged f i d (fun _ _ _ => trivial)
  | setfd src recd =>
    by_cases same : i = p ∧ d = index x.regs[6] src.small
    · obtain ⟨rfl,rfl⟩ := same
      exact recd.aliasOf src.small src.small (set_mark _ _)
    have ne : i ≠ p ∨ d ≠ index x.regs[6] src.small := by
      by_cases eq : i = p
      · exact .inr fun dd => same ⟨eq,dd⟩
      · exact .inl eq
    apply unchanged f
    intro q lo hi
    have out := away_slot src.small ne q lo hi
    change q ≠ flagAddr p x.regs[6]
    intro eq
    rw [eq] at out
    have flag := flag_nat p src.small
    exact out ⟨by omega,by omega⟩
  | dup v src found =>
    have ne : i ≠ p ∨ d ≠ index v found.upper :=
      (other v rfl).imp_right fun h e => h (congrArg Fin.val e)
    apply unchanged f
    intro q lo hi
    have out := away_slot found.upper ne q lo hi
    have ref := ref_nat src.valid
    have addr : (fdAddr lm i d).toNat = 0x20d210 + 912*i.val + 776 + 4*d.val := descriptor_nat i d
    have st := src.stack.lower
    change outsideDup x p v q
    unfold outsideDup
    unfold Window at out ⊢
    omega

theorem Updates.aliasOf (u : Updates x p ret r a) (i : Fin 16) (d : Fin 32) :
    ∃ src, Alias x.ram r i d src := by
  by_cases other : ∀ v, a = .dup v → i ≠ p ∨ d.val ≠ v.toNat
  · exact ⟨d,u.other i d other⟩
  cases u.change with
  | reply => exact False.elim (other (by intros; contradiction))
  | setfd => exact False.elim (other (by intros; contradiction))
  | dup v src found recd =>
    have eq : i = p ∧ d = index v found.upper := by
      by_cases hp : i = p
      · refine ⟨hp,Fin.ext ?_⟩
        apply Classical.byContradiction
        intro h
        exact other (by intro w hw; cases hw; exact .inr h)
      · exact False.elim (other (fun _ _ => .inl hp))
    rw [eq.1,eq.2]
    exact ⟨_,recd.aliasOf src.small found.upper (dup_mark _ _)⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
