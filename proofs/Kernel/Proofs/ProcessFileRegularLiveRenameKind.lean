import Kernel.Proofs.ProcessFileRegularLiveRenameScan
import Kernel.Proofs.ProcessFilesRenameRoute

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.KernelObjects.Ramfs (inoMode)
open Kernel.Proofs.Registry.PC
open Paths.Remove (Kind)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {rs : Regs} {m n : Ram} {o t d : Nat}

def ScannedRelease (n : Ram) (t : Nat) (a : Ram) : Prop :=
  Released n t a ∧
    (Kind.wrong .rmdir n t ≠ true → Child.EmptyFrom (Child.callRam n) t 1)

def ScannedEdit (n : Ram) (o t d : Nat) (last : Ram) : Prop :=
  ∃ a, ((t = 0xffffffff ∧ a = n) ∨ ScannedRelease n t a) ∧
    NameStores o (parentRam a o d) 0 last

private theorem withScan {r : Ram} (edit : Edited n o t d r)
    (empty : Kind.wrong .rmdir n t ≠ true → Child.EmptyFrom (Child.callRam n) t 1) :
    ScannedEdit n o t d r := by
  obtain ⟨a,prep,stores⟩ := edit
  exact ⟨a,prep.imp_right (fun released => ⟨released,empty⟩),stores⟩

theorem childWithScan (n : Ram) (lo : 4 ≤ t) (ht : t < 256) (lo' : 4 ≤ o) (ho : o < 256)
    (hd : d < 256) (rt : RuntimeTables w n) :
    ∃ cost, ∀ x, Live rs m x → x.ram = n → x.pc = 0x204cac →
      x.regs[12] = BitVec.ofNat 64 (8296*t) → x.regs[3] = (BitVec.ofNat 32 t).setWidth 64 →
      x.regs[15] = BitVec.ofNat 64 (8296*o) → x.regs[14] = (BitVec.ofNat 32 d).setWidth 64 →
      PhysicalJournal.Cert cost x (Returned rs m n (ScannedEdit n o t d)) := by
  obtain ⟨scan,flag,hf,excluded,run⟩ := Child.scan (Child.callRam n) t 255 (n := 1) rfl (by decide)
  obtain ⟨rest,tail⟩ := putThenMove (rs := rs) (m := m) (Child.callRam n) lo ht lo' ho hd
    (callTables rt) (n := n) (.inr rfl)
  refine ⟨1+(3+(4+(scan+(8+(if flag = 0 then rest else 7))))),
    fun x h ram pc r12 bx r15 r14 => ?_⟩
  refine (Child.arg pc h.sp h.bp bx).bind ?_
  rintro v ⟨arg,vkeep⟩
  refine arg.call.bind ?_
  rintro u ⟨upc,inner⟩
  rw [ram] at inner
  refine (inner.start upc).bind ?_
  rintro c ⟨cpc,cl,cur⟩
  refine (run v.regs c cur cpc cl).bind ?_
  rintro z ⟨zpc,zcl,zin⟩
  refine (zin.leave zpc hf zcl).bind ?_
  rintro y ⟨ypc,yax,ysp,ybp,ykeep,yram⟩
  have keep : KeepsRegs [0,1,2,4,5,6,7] x.regs y.regs :=
    (vkeep.mono (by intro j hj; simp at hj ⊢; omega)).trans ykeep
  have live : Live rs m y := h.call ram ysp ybp yram
  by_cases empty : flag = 0
  · simp only [empty,ite_true] at ypc ⊢
    refine (tail y live yram ypc ((keep 12 (by decide) (by decide)).trans r12)
      ((keep 3 (by decide) (by decide)).trans bx) ((keep 15 (by decide) (by decide)).trans r15)
      ((keep 14 (by decide) (by decide)).trans r14)).weaken ?_
    exact fun _ out => out.map fun _ edited => withScan edited (fun _ => excluded empty)
  · simp only [empty,ite_false] at ypc ⊢
    exact fail live ypc (by rw [yax empty]; decide) (.inr yram)

theorem targetWithScan (n : Ram) (ht : t < 256) (tlo : t ≠ 0 → 4 ≤ t) (lo' : 4 ≤ o) (ho : o < 256)
    (hd : d < 256) (rt : RuntimeTables w n) :
    ∃ cost, ∀ x, Live rs m x → x.ram = n → x.pc = 0x204c91 →
      x.regs[3] = (BitVec.ofNat 32 t).setWidth 64 →
      x.regs[15] = BitVec.ofNat 64 (8296*o) → x.regs[14] = (BitVec.ofNat 32 d).setWidth 64 →
      PhysicalJournal.Cert cost x (Returned rs m n (ScannedEdit n o t d)) := by
  by_cases tfile : Kind.wrong .rmdir n t = true
  · have t0 : t ≠ 0 := by
      rintro rfl
      rw [rootDir rt] at tfile
      exact Bool.false_ne_true tfile
    obtain ⟨c,run⟩ := putThenMove (rs := rs) (m := m) (n := n) n (tlo t0) ht lo' ho hd rt (.inl rfl)
    refine ⟨5+c,fun x h ram pc bx r15 r14 => (targetDir pc ht bx).bind ?_⟩
    rintro y ⟨ypc,yr12,keep,yram⟩
    refine (run y (h.keep (keep 4 (by decide) (by decide)) (keep 5 (by decide) (by decide)) yram)
      (yram.trans ram) (by rw [ypc,ram,ite_eq_left tfile]) yr12
      ((keep 3 (by decide) (by decide)).trans bx) ((keep 15 (by decide) (by decide)).trans r15)
      ((keep 14 (by decide) (by decide)).trans r14)).weaken ?_
    exact fun _ out => out.map fun _ edited => withScan edited (fun dir => (dir tfile).elim)
  by_cases t0 : t = 0
  · subst t0
    refine ⟨5+(1+(3+(4+((2+(2+2))+(8+7))))),fun x h ram pc bx r15 r14 =>
      (targetDir pc ht bx).bind ?_⟩
    rintro y ⟨ypc,_,keep,yram⟩
    exact rootStage rt y (h.keep (keep 4 (by decide) (by decide)) (keep 5 (by decide) (by decide)) yram)
      (yram.trans ram) (by rw [ypc,ram,ite_eq_right tfile]) ((keep 3 (by decide) (by decide)).trans bx)
  obtain ⟨c,run⟩ := childWithScan (rs := rs) (m := m) n (tlo t0) ht lo' ho hd rt
  refine ⟨5+c,fun x h ram pc bx r15 r14 => (targetDir pc ht bx).bind ?_⟩
  rintro y ⟨ypc,yr12,keep,yram⟩
  exact run y (h.keep (keep 4 (by decide) (by decide)) (keep 5 (by decide) (by decide)) yram)
    (yram.trans ram) (by rw [ypc,ram,ite_eq_right tfile]) yr12
    ((keep 3 (by decide) (by decide)).trans bx) ((keep 15 (by decide) (by decide)).trans r15)
    ((keep 14 (by decide) (by decide)).trans r14)

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
