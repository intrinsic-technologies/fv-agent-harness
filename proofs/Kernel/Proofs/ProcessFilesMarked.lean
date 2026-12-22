import Kernel.Proofs.ProcessFilesRows
import Kernel.Proofs.ColdGuardSlotFcntlAlias
import Kernel.Proofs.FsRecoveryForkTables

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessView ProcessView.Files
open FsRecovery (number inherited entry_number)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n : Ram} {x y : PlatformState} {i c : Fin 16} {fd : Nat}
  {o : Description} {u : Inode}

def Copyable (m : Ram) : Prop :=
  ∀ (p : Fin 16) (d : Fin 32) (r : Description), number (FsRecovery.entry m p d) = r.val + 1 →
    ramReadU32 m (Transport.openFileAddr link r.val + 4) ∈ [1,2] →
    (FsRecovery.entry m p d).extractLsb' 16 8 &&& 2 = 0

theorem Copyable.kept (h : Copyable x.cpu.external) (f : File x i fd o u)
    {d : Fin 32} (eq : d.val = fd) :
    inherited (FsRecovery.entry x.cpu.external i d) = FsRecovery.entry x.cpu.external i d := by
  obtain ⟨⟨b,v,idx,_⟩,kind,_⟩ := f
  have same : d = b := Fin.ext (eq.trans v.symm)
  rw [same,inherited,ite_eq_left (h i b o ((entry_number _ _ _).trans idx) kind)]

theorem Copyable.fork (h : Copyable m)
    (slots : ∀ p d, FsRecovery.entry n p d = if p = c then inherited (FsRecovery.entry m i d) else FsRecovery.entry m p d)
    (kind : ∀ r : Description, ramReadU32 n (Transport.openFileAddr link r.val + 4) =
      ramReadU32 m (Transport.openFileAddr link r.val + 4)) : Copyable n := by
  intro p d r ix k
  rw [kind] at k
  rw [slots] at ix ⊢
  by_cases eq : p = c
  · rw [ite_eq_left eq]
    unfold inherited
    split
    · assumption
    · decide
  · rw [ite_eq_right eq] at ix ⊢
    exact h p d r ix k

theorem Copyable.child (h : Copyable x.cpu.external) (bal : FsRun.Balanced y.cpu.external)
    (copy : ∀ d, FsRecovery.entry y.cpu.external c d = inherited (FsRecovery.entry x.cpu.external i d))
    (fields : ∀ r : Description, ∀ k ∈ ([4,8] : List Addr),
      ramReadU32 y.cpu.external (Transport.openFileAddr link r.val + k) =
      ramReadU32 x.cpu.external (Transport.openFileAddr link r.val + k))
    (f : File x i fd o u) : File y c fd o u := by
  obtain ⟨d,v,idx,_⟩ := f.1
  have same : (ramReadU16 y.cpu.external (Transport.fdAddr link c d)).toNat = o.val+1 := by
    rw [← entry_number,copy,h.kept f v,entry_number]
    exact idx
  refine ⟨⟨d,v,same,?_⟩,?_,?_⟩
  · exact bal.holds c d o same
  · rw [fields o 4 (by decide)]
    exact f.2.1
  · rw [fields o 8 (by decide)]
    exact f.2.2

end Kernel.Proofs.Direct.ProcessFiles
