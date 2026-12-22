import Kernel.Proofs.ColdGuardSlotFcntlFrame

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z : View} {p : Fin 16} {ret fd : Addr} {m r : Ram} {a : Action}

theorem Written.frame {n : BitVec 16} {b : BitVec 8} {l : Ram}
    (w : Written m r p fd n b) (small : fd.toNat < 32) (f : Frame Inputs r l) :
    Written m l p fd n b :=
  ⟨(f.load ((slot_word p small).mono fun _ => Workspace.input)).trans w.number,
    (f.load ((flag_inside p small).mono fun _ => Workspace.input)).trans w.flag,
    (f.load ((slot_inside p _ small).mono fun _ => Workspace.input)).trans w.dword⟩

theorem Change.frame (h : Change x p ret m a) (f : Frame Inputs m r) :
    Change x p ret r a := by
  cases h with
  | reply v same => exact .reply v (same.trans f)
  | setfd src w => exact .setfd src (w.frame src.small f)
  | dup d src found w refs =>
    exact .dup d src found (w.frame found.upper f)
      ((f.load ((ref_inside src.valid).mono fun _ => Workspace.input)).trans refs)

theorem Stack.upper {sp : Addr} (h : Stack sp) : (sp-56).toNat + 56 ≤ 0x123ff40 := by
  unfold Stack at h
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 56 ≤ sp.toNat; omega))]
  change sp.toNat - 56 + 56 ≤ 0x123ff40
  omega

theorem outside_top (h : Change x p ret m a) :
    Inside (outside x p a) 0x123ff48 8 := by
  refine ⟨by decide,by decide,?_⟩
  intro q lo hi
  change 0x123ff48 ≤ q.toNat at lo
  cases h with
  | reply => trivial
  | setfd src =>
    have small := src.small
    have addr := slot_nat p src.small
    have flag := flag_nat p src.small
    change q ≠ flagAddr p x.regs[6]
    exact fun eq => by rw [eq] at lo; omega
  | dup d src found =>
    have small := found.upper
    have addr := slot_nat p found.upper
    have ref := ref_nat src.valid
    have hn := src.valid.2
    have bound := src.stack.upper
    change outsideDup x p d q
    unfold outsideDup Window
    omega

structure Updates (x : View) (p : Fin 16) (ret : Addr) (r : Ram) (a : Action) : Prop where
  change : Change x p ret r a
  inputs : Frame (fun q => Inputs q ∧ outside x p a q) x.ram r
  present : ∀ q, Inputs q → (peek x.ram q).isSome → (peek r q).isSome

structure Post (x : View) (p : Fin 16) (ret : Addr) (y : View) : Prop extends
    Returned x ret (action x p).ax ((action x p).memory x p) y where
  change : Change x p ret y.ram (action x p)
  frame : Frame (outside x p (action x p)) x.ram y.ram
  keep : ∀ q, (peek x.ram q).isSome → (peek y.ram q).isSome
  top : memLoad y.ram 0x123ff48 64 = memLoad x.ram 0x123ff48 64

theorem Post.updates (post : Post x p ret y) : Updates x p ret y.ram (action x p) :=
  ⟨post.change,post.frame.mono fun _ h => h.2,fun q _ => post.keep q⟩

theorem Updates.frame (h : Updates x p ret m a) (f : Frame Inputs m r) :
    Updates x p ret r a :=
  ⟨h.change.frame f,h.inputs.trans (f.mono fun _ hp => hp.1),
    fun q hq old => by rw [f q hq]; exact h.present q hq old⟩

theorem sys_fcntl (pc : x.pc = 0x202ec0) (c : Caller x p ret) :
    Cert (cost x p) x (Post x p ret) := by
  refine (run pc c).weaken ?_
  intro y h
  change Returned x ret (action x p).ax ((action x p).memory x p) y at h
  obtain ⟨change,fr⟩ := (authorized c).effects
  have same := h.ram
  refine ⟨h,?_,?_,?_,?_⟩
  all_goals rw [same]
  · exact change
  · exact fr
  · exact Action.present _ _ _
  · exact fr.load (outside_top change)

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
