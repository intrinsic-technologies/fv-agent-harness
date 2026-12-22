import Kernel.Proofs.FamilyExecCommitSuccess

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Direct.RoleLoader (Context cell cell_nat cell_write cell_root cell_fs proc proc_nat)
open Direct.UserAlloc (brkArea)
open Kernel.Proofs.Direct.SlotModel.SysTransition (raxCell rax_nat)
open scoped X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {i : Fin 16} {m r : Ram} {entry sp : Addr} {x y : View}

theorem execRaxCell (i : Fin 16) : raxCell i = cell i 14 := by
  apply BitVec.eq_of_toNat_eq
  rw [rax_nat,cell_nat i (by decide),proc_nat]
  omega

theorem execRaxFrame (i : Fin 16) (m : Ram) :
    Frame (fun p => ¬ Window ((proc i).toNat + 624) 8 p) m (memStore m (raxCell i) 0#64) := by
  have base := proc_nat i
  have pos := rax_nat i
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro q hp lo hi
  apply hp
  unfold Window; omega

theorem execRaxContext (ctx : Context m i entry sp) :
    Context (memStore m (raxCell i) 0#64) i entry sp := by
  have base := proc_nat i
  have fr := execRaxFrame i m
  refine ⟨⟨?_,?_,?_⟩,?_,(fr.load ?_).trans ctx.mode⟩
  · intro j hj
    rw [execRaxCell,cell_write _ _ _ (by omega) (by decide),ctx.words j hj]
    split
    · subst j; rfl
    · rfl
  · rw [execRaxCell,← cell_root,cell_write _ _ _ (by decide) (by decide),
      ite_eq_right (by decide),cell_root,ctx.root]
  · rw [execRaxCell,← cell_fs,cell_write _ _ _ (by decide) (by decide),
      ite_eq_right (by decide),cell_fs,ctx.fs]
  · intro j hj
    refine (fr _ ?_).trans (ctx.fx j hj)
    change ¬ Window ((proc i).toNat + 624) 8 (proc i + BitVec.ofNat 64 j)
    have pos : (proc i + BitVec.ofNat 64 j).toNat = (proc i).toNat + j :=
      addr_sum _ j (by omega)
    unfold Window; omega
  · have pos : (proc i + 0x2cc).toNat = (proc i).toNat + 716 :=
      addr_sum _ 716 (by omega)
    exact ⟨by omega,by omega,fun _ lo hi => by unfold Window; omega⟩

def ExecRaxRam (i : Fin 16) (m r : Ram) : Prop :=
  Frame Inputs (memStore m (raxCell i) 0#64) r

theorem execRaxActual (eq : x.ram = memStore m (raxCell i) 0#64) (mt : Matches x y) :
    ExecRaxRam i m y.ram := by
  have fr := mt.mem
  rw [eq] at fr
  exact fr

theorem ExecRaxRam.frame (h : ExecRaxRam i m r) : Frame (ExecRestoreBytes i) m r :=
  ((execRaxFrame i m).mono fun _ hp => ExecRestoreBytes.outside hp (by decide)).trans
    (Frame.mono h fun _ hp => hp.input)

theorem ExecRaxRam.breaks (h : ExecRaxRam i m r) : ExecBreaks m r := by
  intro v
  have keep : Frame (brkArea v) m (memStore m (raxCell i) 0#64) := by
    apply (execRaxFrame i m).mono
    intro q hp
    rw [proc_nat]
    unfold brkArea Window at hp
    unfold Window
    omega
  exact .inl (keep.trans (Frame.mono h fun _ hp => execBreakInput hp))

theorem ExecRaxRam.unowned (h : ExecRaxRam i m r) (old : Schedule.owner m = 0xffffffff) :
    Schedule.owner r = 0xffffffff := by
  have base := proc_nat i
  refine (Frame.load h (a := 0x20d1f8) (n := 32) (by direct_bounds)).trans
    (((execRaxFrame i m).load ?_).trans old)
  refine ⟨by decide,by decide,?_⟩
  intro q lo hi
  simp only [BitVec.reduceToNat] at lo hi
  unfold Window; omega

theorem ExecRaxRam.context (h : ExecRaxRam i m r) (ctx : Context m i entry sp) :
    Context r i entry sp :=
  (execRaxContext ctx).frame (Frame.mono h fun _ hp => execContextInput hp)

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
