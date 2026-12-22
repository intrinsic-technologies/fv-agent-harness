import Kernel.Proofs.ProcessOutRenameBytes

namespace Kernel.Proofs.Direct.ProcessOutside.RenameBytes.Pool
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView.Files (Inode)
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (poolWords RuntimeTables)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Direct.LoaderBoundary (AvoidCert)
open SlotModel SlotModel.FsRun SlotModel.FsRun.Rename
open SlotModel.FsRun.Paths (PathResultF)
open SlotModel.FsRun.Paths.Remove (Room Change)
open SlotModel.FsRecovery.Inode (output)
open Direct.FsRecovery.Inode (cost)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {rs : Regs} {m n : Ram} {x v : View} {o t d : Nat}

open Kernel.Proofs.KernelObjects.Ramfs (inoId inodeAddr inodeAddr_bounds)

def occupied (m : Ram) : Selection := fun u => u.val = 0 ∨ inoId m u.val ≠ 0

theorem sameId (fr : Frame (kept every Journal.kept) m x.ram) (u : Inode) :
    inoId x.ram u.val = inoId m u.val := by
  have := inodeAddr_bounds u.isLt
  refine fr.load (a := inodeAddr u.val) (n := 64) ⟨by omega,by omega,?_⟩
  intro p l r
  exact .inr ⟨u,trivial,.inl ⟨l,by omega⟩⟩

theorem identifiers {n : Nat} {Q : View → Prop} (h : Code every n x Q) :
    Code every n x (fun y => Q y ∧ ∀ u : Inode, inoId y.ram u.val = inoId x.ram u.val) := by
  induction h with
  | done result => exact .done ⟨result,fun _ => rfl⟩
  | @issue _ a _ _ op site ip guard safe _ ih =>
    refine .issue site ip guard safe fun q => (ih q).weaken ?_
    rintro z ⟨out,eq⟩
    have step : Frame (kept every Journal.kept) a.ram ((op.eval a q).apply a).ram :=
      SlotModel.SysTransition.journalFrame (z := (op.eval a q).write) _ (safe q).2
    exact ⟨out,fun u => (eq u).trans (sameId (x := (op.eval a q).apply a) step u)⟩

def ResultOfMove (rs : Regs) (m : Ram) (sel : Selection) (y : View) : Prop :=
  PathResultF rs m y ∧ ∀ u, occupied y.ram u → sel u

theorem targetRelease (put : InodePutIntact) (lo : 4 ≤ t) (ht : t < 256)
    (old : RuntimeTables w n) {y : View}
    (pc : y.pc = 0x2032e0) (sp : y.regs[4] = 0x123fed8)
    (arg : y.regs[7].setWidth 32 = BitVec.ofNat 32 t)
    (ram : y.ram = pushed n t) {bp : Addr} (hbp : y.regs[5] = bp) :
    Code (occupied (output (pushed n t) 0x123fed8 bp t)) (cost (pushed n t) 0x123fed8 bp t)
      y (fun z => z.pc = 0x204cd7 ∧ z.regs[4] = 0x123fee0 ∧
        KeepsRegs [0,1,2,4,6,7] y.regs z.regs ∧ Change t 0x123fed8 n z.ram ∧
        z.ram = output (pushed n t) 0x123fed8 bp t) := by
  have room : Room 0x123fed8 := ⟨by decide,by decide⟩
  have start : Change t 0x123fed8 n (pushed n t) :=
    (Change.detach n lo ht room).trans (Change.call _ t room 0x204cd7)
  have inv := (start.effect.tables old).boot.fs
  have run := put (x := y) (s := 0x123fed8) (words := poolWords) (dest := 0x204cd7#64) ht
    (by decide) (by rw [ram]; exact inv) room.stack (by decide) pc sp arg
    (by rw [ram]; exact word64_at _ _ _)
  rw [ram,hbp] at run
  refine (run.mono ?_).weaken ?_
  · rintro p (old|⟨u,live,part⟩)
    · exact .inl (.inl (.inl old))
    exact PutKeptIntact.surviving (m := pushed n t) (bp := bp) ht u.isLt room.stack (live.imp_right Or.inl) p (area part)
  rintro z ⟨out,eq⟩
  refine ⟨out.pc,by rw [out.sp]; rfl,out.regs,?_,eq⟩
  have e := out.effects
  rw [ram,hbp] at e
  exact start.trans (Change.put lo ht room e)

theorem invokeTarget (put : InodePutIntact) (h : PutCall t n v)
    (lo : 4 ≤ t) (ht : t < 256) (old : RuntimeTables w n) :
    Code (occupied (output (pushed n t) 0x123fed8 v.regs[5] t))
      (cost (pushed n t) 0x123fed8 v.regs[5] t + 1) v
      (fun y => y.pc = 0x204cd7 ∧ y.regs[4] = 0x123fee0 ∧
        KeepsRegs [0,1,2,4,6,7] v.regs y.regs ∧ Change t 0x123fed8 n y.ram ∧
        y.ram = output (pushed n t) 0x123fed8 v.regs[5] t) := by
  have sp8 : v.sp - 8 = 0x123fed8#64 := by simp [View.sp,View.reg,h.sp]
  refine AvoidCert.call (markOther _ _ ip204cd2 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) 0x2032e0 0x204cd7
    (by decide +kernel) rfl (by decide) h.pc ?_ ?_ ?_
  · rw [sp8]
    slot_guard []
  · rw [sp8]
    exact (ResolveWalk.above (a := 0x123fed8) (v := 0x204cd7#64) (by decide) (by decide)).mono subset
  rw [sp8]
  refine (targetRelease put lo ht old rfl (by simp [View.put]) (by simp [View.put,h.arg])
    (by simp [pushed,h.ram]) (by simp [View.put])).weaken ?_
  rintro z ⟨pc,sp,keep,ch,out⟩
  have first : KeepsRegs [0,1,2,4,6,7] v.regs (v.put 4 0x123fed8#64) := by
    intro j hj free
    simp at free
    simp (disch := omega) [View.put]
  exact ⟨pc,sp,first.trans keep,ch,out⟩

theorem finishMove (put : InodePutIntact) (stop : RenameChecks.Stop rs m x) :
    ∃ len sel, Code sel len x (ResultOfMove rs m sel) := by
  cases stop with
  | returned out => exact ⟨0,every,.done ⟨out,fun _ _ => trivial⟩⟩
  | move mv pc =>
    obtain ⟨len,run⟩ :=
      Kernel.Proofs.OutRenameBytes.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.moveTail
        (rs := rs) (m := m) x.ram mv.lo mv.hi mv.parent.2
    exact ⟨len,every,(run x mv.live rfl pc mv.source mv.dest).weaken fun _ out =>
      ⟨out,fun _ _ => trivial⟩⟩
  | @release o d t w mv pc lo ht rt addr idx =>
    let after := output (pushed x.ram t) 0x123fed8 0x123ff10 t
    obtain ⟨len,run⟩ :=
      Kernel.Proofs.OutRenameBytes.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.moveTail
        (rs := rs) (m := m) after mv.lo mv.hi mv.parent.2
    refine ⟨2+((cost (pushed x.ram t) 0x123fed8 0x123ff10 t + 1)+len),occupied after,
      (weaken (sel := occupied after) (unlink pc ht addr idx mv.live.sp)).bind ?_⟩
    rintro v ⟨call,vkeep⟩
    have vbp : v.regs[5] = 0x123ff10 := (vkeep 5 (by decide) (by decide)).trans mv.live.bp
    have code := invokeTarget put call lo ht rt
    rw [vbp] at code
    refine code.bind ?_
    rintro y ⟨ypc,ysp,ykeep,ch,yram⟩
    have keep := vkeep.mono (d := [0,1,2,4,6,7]) (by intro j hj; simp at hj ⊢; omega) |>.trans ykeep
    have ybp : y.regs[5] = 0x123ff10 := (ykeep 5 (by decide) (by decide)).trans vbp
    have live : Live rs m y := mv.live.change ht ch ysp ybp rfl
    have steps := run y live yram ypc ((keep 15 (by decide) (by decide)).trans mv.source)
      ((keep 14 (by decide) (by decide)).trans mv.dest)
    refine weaken ((identifiers steps).weaken ?_)
    rintro z ⟨out,same⟩
    refine ⟨out,fun u pos => ?_⟩
    unfold occupied at pos
    rw [same u,yram] at pos
    exact pos

end Kernel.Proofs.Direct.ProcessOutside.RenameBytes.Pool
