import Kernel.Proofs.ProcessFilesDomainFrame
import Kernel.Proofs.ProcessPathSemanticsDomain

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n : Ram} {p u : Inode} {label : List UInt8}

theorem OldLink.ofFields (f : Fields m n u.val) (live : generation n u ≠ 0) :
    OldLink m n u :=
  ⟨fun eq => live (f.gen.symm.trans eq),f.dword 28 (by decide),f.parentEq,
    fun _ => ⟨f.name,f.symm.name⟩⟩

def OtherLinks (m n : Ram) (p : Inode) : Prop :=
  ∀ u : Inode, u ≠ p → u ≠ 0 → generation n u ≠ 0 → ramReadU32 n (inode u + 28) ≠ 0 →
    OldLink m n u

theorem Domain.replace (h : Domain m) (root : inoParent n 0 = 0)
    (next : memLoad n 0x4292e0 64 ≠ 0) (one : inoNlink n p.val = 1)
    (bytes : nameAt n p label)
    (unique : ∀ u : Inode, u ≠ p → u ≠ 0 → generation n u ≠ 0 →
      ramReadU32 n (inode u + 28) ≠ 0 → parent n u = parent n p → nameAt n u label → False)
    (old : OtherLinks m n p) : Domain n := by
  refine ⟨⟨root,?_⟩,?_,?_,next⟩
  · intro v nr id count
    by_cases eq : v = p
    · subst v
      exact one
    rw [← generation_read] at id
    have nz : ramReadU32 n (inode v + 28) ≠ 0 :=
      fun z => count ((nlink_read n v).symm.trans (congrArg UInt32.toBitVec z))
    have info := old v eq nr id nz
    have same : inoNlink m v.val = inoNlink n v.val :=
      (nlink_read m v).symm.trans ((congrArg UInt32.toBitVec info.count).trans (nlink_read n v))
    rw [← same] at count ⊢
    exact h.links.single v nr (by rw [← generation_read]; exact info.live) count
  · intro a b name na nb ga gb la lb up ba bb
    have xa : ramReadU32 n (inode a + 28) ≠ 0 := by rw [la]; decide
    have xb : ramReadU32 n (inode b + 28) ≠ 0 := by rw [lb]; decide
    by_cases eqA : a = p
    · subst a
      by_cases eqB : b = p
      · exact eqB.symm
      have same := nameUnique ba bytes
      exact (unique b eqB nb gb xb up.symm (by rw [← same]; exact bb)).elim
    by_cases eqB : b = p
    · subst b
      have same := nameUnique bb bytes
      exact (unique a eqA na ga xa up (by rw [← same]; exact ba)).elim
    have x := old a eqA na ga xa
    have y := old b eqB nb gb xb
    exact h.siblings a b name na nb x.live y.live (x.count.trans la) (y.count.trans lb)
      (x.up.trans (up.trans y.up.symm)) ((x.label _).mpr ba) ((y.label _).mpr bb)
  intro v nr gv lv
  by_cases eq : v = p
  · subst v
    exact ⟨_,bytes⟩
  have info := old v eq nr gv lv
  obtain ⟨name,b⟩ := h.named v nr info.live (by rw [info.count]; exact lv)
  exact ⟨name,(info.label _).mp b⟩

theorem Domain.insert (h : Domain m) (root : inoParent n 0 = 0)
    (next : memLoad n 0x4292e0 64 ≠ 0) (one : inoNlink n p.val = 1)
    (bytes : nameAt n p label) (absent : ProcessPath.Absent m (parent n p) label)
    (old : OtherLinks m n p) : Domain n := by
  refine h.replace root next one bytes ?_ old
  intro v ne nr gv lv same name
  have info := old v ne nr gv lv
  exact absent v nr info.live (by rw [info.count]; exact lv) (info.up.trans same)
    ((info.label _).mpr name)

end Kernel.Proofs.Direct.ProcessFiles
