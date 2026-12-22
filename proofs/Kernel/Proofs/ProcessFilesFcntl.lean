import Kernel.Proofs.ProcessFilesMarked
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

structure FlagCopy (m r : Ram) (i : Fin 16) (d src : Fin 32) : Prop where
  number : ramReadU16 r (fdAddr lm i d) = ramReadU16 m (fdAddr lm i src)
  marker : Direct.FsRun.marked (ramReadU32 m (fdAddr lm i src)) ↔
    Direct.FsRun.marked (ramReadU32 r (fdAddr lm i d))

variable {x : View} {p i : Fin 16} {ret fd dst : Addr} {d : Fin 32} {m r : Ram} {a : Action}

theorem Written.flagCopy {b : BitVec 8} (w : Written m r p dst (file m p fd) b)
    (small : fd.toNat < 32) (bound : dst.toNat < 32)
    (marked : b &&& 2 = flags m p fd &&& 2) :
    FlagCopy m r p (index dst bound) (index fd small) := by
  constructor
  · rw [number_at _ p bound,number_at _ p small,w.number]
  · rw [mark_at _ p small,mark_at _ p bound,w.flag,marked]

theorem identicalFlag (f : Frame (fun q => Inputs q ∧ outside x p a q) x.ram r)
    (i : Fin 16) (d : Fin 32)
    (safe : ∀ q : Addr, (fdAddr lm i d).toNat ≤ q.toNat → q.toNat < (fdAddr lm i d).toNat+4 →
      outside x p a q) : FlagCopy x.ram r i d d := by
  have addr := descriptor_nat i d
  have same : Direct.FsRecovery.entry r i d = Direct.FsRecovery.entry x.ram i d := by
    apply f.load
    exact ⟨by omega,by omega,fun q l u => ⟨Workspace.input (.inl ⟨by omega,by omega⟩),safe q l u⟩⟩
  have fields := Direct.FsRecovery.same_entry same
  exact ⟨fields.1,by rw [fields.2]⟩

theorem Updates.sameFlag (u : Updates x p ret r a) (i : Fin 16) (d : Fin 32)
    (other : ∀ v, a = .dup v → i ≠ p ∨ d.val ≠ v.toNat) : FlagCopy x.ram r i d d := by
  obtain ⟨change,f,_⟩ := u
  cases change with
  | reply => exact identicalFlag f i d (fun _ _ _ => trivial)
  | setfd src recd =>
    by_cases same : i = p ∧ d = index x.regs[6] src.small
    · obtain ⟨rfl,rfl⟩ := same
      exact recd.flagCopy src.small src.small (set_mark _ _)
    have ne : i ≠ p ∨ d ≠ index x.regs[6] src.small := by
      by_cases eq : i = p
      · exact .inr fun dd => same ⟨eq,dd⟩
      · exact .inl eq
    apply identicalFlag f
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
    apply identicalFlag f
    intro q lo hi
    have out := away_slot found.upper ne q lo hi
    have ref := ref_nat src.valid
    have addr : (fdAddr lm i d).toNat = 0x20d210 + 912*i.val + 776 + 4*d.val := descriptor_nat i d
    have st := src.stack.lower
    change outsideDup x p v q
    unfold outsideDup
    unfold Window at out ⊢
    omega

theorem Updates.flagCopy (u : Updates x p ret r a) (i : Fin 16) (d : Fin 32) :
    ∃ src, FlagCopy x.ram r i d src := by
  by_cases other : ∀ v, a = .dup v → i ≠ p ∨ d.val ≠ v.toNat
  · exact ⟨d,u.sameFlag i d other⟩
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
    exact ⟨_,recd.flagCopy src.small found.upper (dup_mark _ _)⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessView ProcessView.Files
open SlotModel.FsRun.Fcntl (Updates Action FlagCopy)
set_option autoImplicit false

theorem Copyable.transfer {m n : Ram} (copy : Copyable m)
    (slots : ∀ p d, ∃ src, FlagCopy m n p d src)
    (kind : ∀ r : Description, ramReadU32 n (Transport.openFileAddr link r.val + 4) =
      ramReadU32 m (Transport.openFileAddr link r.val + 4)) : Copyable n := by
  intro p d r ix k
  obtain ⟨src,same,bits⟩ := slots p d
  rw [FsRecovery.entry_number,same,← FsRecovery.entry_number] at ix
  rw [kind] at k
  have h := copy p src r ix k
  rw [FsRecovery.entry_flag] at h ⊢
  rw [FsRun.marked,FsRun.marked,FsRecovery.kernel_flag_iff,FsRecovery.kernel_flag_iff] at bits
  exact Classical.byContradiction (fun diff => bits.mpr diff h)

theorem Copyable.fcntl {x : View} {p : Fin 16} {ret : Addr} {r : Ram} {a : Action}
    (copy : Copyable x.ram) (u : Updates x p ret r a)
    (kind : ∀ o : Description, ramReadU32 r (Transport.openFileAddr link o.val + 4) =
      ramReadU32 x.ram (Transport.openFileAddr link o.val + 4)) : Copyable r :=
  copy.transfer u.flagCopy kind

end Kernel.Proofs.Direct.ProcessFiles
