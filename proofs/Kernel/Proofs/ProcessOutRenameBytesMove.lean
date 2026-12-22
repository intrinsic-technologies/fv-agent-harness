import Kernel.Proofs.ProcessOutRenameBytesSpec
import Kernel.Proofs.ProcessOutRenameChecks
import Kernel.Proofs.SlotModelJournalFrame

namespace Kernel.Proofs.Direct.ProcessOutside.RenameBytes
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files (Inode)
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.NetRun.DenialVisit (Widen)
open SlotModel SlotModel.FsRun SlotModel.FsRun.Rename
open SlotModel.FsRun.Paths.Remove (detached)
open SlotModel.FsRun.Paths (inodeArea inodeWrite)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

abbrev Selection := Inode → Prop
def every : Selection := fun _ => True
def present (m : Ram) : Selection := fun u => inoSize m u.val ≠ 0

def part (u : Inode) (p : Addr) : Prop :=
  Window (inodeAddr u.val).toNat 16 p ∨ Window ((inodeAddr u.val).toNat + 104) 8192 p

def kept (sel : Selection) (P : Addr → Prop) (p : Addr) : Prop :=
  Widen P p ∨ ∃ u, sel u ∧ part u p

abbrev Code (sel : Selection) := Avoid.OtherCert (kept sel Journal.kept)
abbrev cover := kept every

variable {sel : Selection} {u : Inode} {p : Addr} {n : Nat} {m : Ram} {x : View}
    {Q : View → Prop} {i j o d t : Nat} {v : BitVec 8}

theorem area (h : part u p) : Window (inodeAddr u.val).toNat 8296 p := by
  unfold part Window at *
  omega

theorem metadata (h : part u p) : Direct.FsRun.Metadata p := by
  have full := area h
  have := inodeAddr_bounds u.isLt
  right
  unfold Window at full
  omega

theorem subset (p : Addr) (h : kept sel Journal.kept p) : ResolveWalk.kept p := by
  rcases h with old | ⟨_,_,atField⟩
  · exact .inl old
  exact .inr (metadata atField)

theorem input (p : Addr) (h : kept sel Journal.kept p) : Inputs p :=
  ResolveWalk.input p (subset p h)

theorem weaken (h : Code every n x Q) : Code sel n x Q := by
  apply h.mono
  rintro p (old|⟨u,_,field⟩)
  · exact .inl old
  exact .inr ⟨u,trivial,field⟩

theorem size (fr : Frame (kept every Journal.kept) m x.ram) (u : Inode) :
    inoSize x.ram u.val = inoSize m u.val := by
  have := inodeAddr_bounds u.isLt
  have off : (inodeAddr u.val + 8).toNat = (inodeAddr u.val).toNat + 8 :=
    fieldAddr_toNat u.isLt (c := 8) (by decide)
  refine fr.load (a := inodeAddr u.val + 8) (n := 64) ⟨by omega,by omega,?_⟩
  intro p l r
  exact .inr ⟨u,trivial,.inl (by unfold Window; omega)⟩

theorem sizes (h : Code every n x Q) :
    Code every n x (fun y => Q y ∧ ∀ u : Inode, inoSize y.ram u.val = inoSize x.ram u.val) := by
  induction h with
  | done result => exact .done ⟨result,fun _ => rfl⟩
  | @issue _ a _ _ op site ip guard safe _ ih =>
    refine .issue site ip guard safe fun q => (ih q).weaken ?_
    rintro z ⟨out,eq⟩
    have step : Frame (kept every Journal.kept) a.ram ((op.eval a q).apply a).ram :=
      SlotModel.SysTransition.journalFrame (z := (op.eval a q).write) _ (safe q).2
    exact ⟨out,fun u => (eq u).trans (size (x := (op.eval a q).apply a) step u)⟩

private theorem middle {a : Addr} {c : Nat} {v : BitVec n} (hi : i < 256)
    (addr : a.toNat = (inodeAddr i).toNat + c) (lo : 16 ≤ c) (fit : c + n/8 ≤ 104)
    (prev : Avoids (Widen Journal.kept) (Write.store a v).journal) :
    Avoids (cover Journal.kept) (Write.store a v).journal := by
  have b := inodeAddr_bounds hi
  refine ⟨prev.1,?_⟩
  rintro p byte mem (old|⟨u,_,cell⟩)
  · exact prev.2 p byte mem old
  have hit : Window a.toNat (n/8) p := by
    obtain ⟨index,lt,rfl,_⟩ := (BusMemory.entry_iff a p v byte).mp mem
    unfold Window
    rw [addr_sum _ _ (by omega)]
    omega
  by_cases eq : i = u.val
  · subst i
    unfold part Window at cell
    unfold Window at hit
    omega
  have away := inodeAddr_apart hi u.isLt eq
  have slot := area cell
  unfold Window at hit slot
  omega

theorem nameLog (hi : i < 256) (hj : j ≤ 60) :
    Avoids (cover Journal.kept) (Write.store (Resolve.nameField i + bump j) v).journal := by
  have addr := Resolve.field_toNat hi (k := j) (by omega)
  exact middle hi (c := 40+j) (by rw [addr]; omega) (by omega) (by omega)
    (Paths.nameWrite hi hj)

theorem parent (h : Writing m o x) (pc : x.pc = 0x204cd7) (ho : o < 256)
    (r14 : x.regs[14] = (BitVec.ofNat 32 d).setWidth 64) :
    Code every 2 x (fun y => y.pc = 0x204ce0 ∧ y.regs[0] = bump 0 ∧
      Writing (parentRam m o d) o y) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204cd7 rfl unchanged rfl) with
    [Direct.Form.store32X,h.base,Resolve.parentEa,r14,narrow,h.ram]
  · exact (inodeArea ho).sub 24 4 (by decide)
  · exact middle ho (c := 24) (v := BitVec.ofNat 32 d) (fieldAddr_toNat ho (c := 24) (by decide))
      (by decide) (by decide) (inodeWrite (off := 24) (v := BitVec.ofNat 32 d) ho (by decide))
  jstep (markOther _ _ ip204cde rfl unchanged rfl) with []
  apply AvoidCert.done
  refine ⟨rfl,by simp [bump],?_,?_,?_,rfl⟩
  all_goals simp [h.sp,h.bp,h.base]

theorem unlink (pc : x.pc = 0x204cc4) (ht : t < 256)
    (off : x.regs[12] = BitVec.ofNat 64 (8296*t))
    (bx : x.regs[3] = (BitVec.ofNat 32 t).setWidth 64) (sp : x.regs[4] = 0x123fee0) :
    Code every 2 x (fun v => PutCall t x.ram v ∧ KeepsRegs [7] x.regs v.regs) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204cc4 rfl unchanged rfl) with [off,Resolve.parentEa]
  · exact (inodeArea ht).sub 24 8 (by decide)
  · exact middle ht (c := 24) (v := 0#64) (fieldAddr_toNat ht (c := 24) (by decide))
      (by decide) (by decide) (inodeWrite (off := 24) (v := 0#64) ht (by decide))
  jstep (markOther _ _ ip204cd0 rfl unchanged rfl) with [Direct.Form.move32,bx,narrow]
  apply AvoidCert.done
  refine ⟨⟨rfl,by simp [sp],by simp,by simp [detached]⟩,?_⟩
  intro j hj free
  simp at free
  simp (disch := omega)

copy_replay Kernel.Proofs.OutRenameBytes [
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen =>
    Kernel.Proofs.Direct.ProcessOutside.RenameBytes.cover,
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.nameWrite =>
    Kernel.Proofs.Direct.ProcessOutside.RenameBytes.nameLog,
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Writing.parent =>
    Kernel.Proofs.Direct.ProcessOutside.RenameBytes.parent
] in
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.moveTail

end Kernel.Proofs.Direct.ProcessOutside.RenameBytes
