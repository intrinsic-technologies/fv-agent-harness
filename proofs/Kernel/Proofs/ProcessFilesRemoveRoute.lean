import Kernel.Proofs.ProcessFilesRemoveEdit
import Kernel.Proofs.FamilyPathsRemoveFilterRoute

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {rs : Regs} {m : Ram} {x : View} {w : InitialWorld}

def Refused (rs : Regs) (m : Ram) (y : View) : Prop :=
  ∃ code : Addr, code.msb = true ∧ PathReturn rs code m y

structure Permitted (i : Fin 16) (x : View) : Prop where
  success : x.regs[0] = 0
  found : inoWord x.ram ≠ 0xffffffff
  lo : 4 ≤ (inoWord x.ram).toNat
  hi : (inoWord x.ram).toNat < 256
  pass : deniedMask i x.ram (dirWord x.ram).toNat &&& 3 = 0

theorem Resolved.unlinkRoute (h : Resolved .unlink i rs m x) (rt : RuntimeTables w m)
    (uid : callerUid i m ≠ 0) (badCode : x.regs[0] ≠ 0 → x.regs[0].msb = true) :
    (∃ cost, PhysicalJournal.Cert cost x (Refused rs x.ram)) ∨
    (Permitted i x ∧ ∃ cost, PhysicalJournal.Cert cost x (fun y =>
      y.pc = Kind.unlink.edit ∧ Selected .unlink i rs x.ram (inoWord x.ram).toNat y)) := by
  by_cases ok : x.regs[0] = 0
  case neg =>
    refine .inl ⟨2+4,(status h.pc).bind (m := 4) ?_⟩
    rintro y ⟨pc,regs,ram⟩
    refine (h.exit.restore (pc.trans (ite_eq_right ok)) (by rw [regs,h.sp])
      (by rw [regs,h.stride]) (r := x.regs[0]) (by rw [regs]) ram).weaken ?_
    exact fun _ ret => ⟨_,badCode ok,ret⟩
  by_cases absent : inoWord x.ram = 0xffffffff
  · refine .inl ⟨6+6,(h.target ok).bind (m := 6) ?_⟩
    rintro y ⟨pc,_,base⟩
    refine (base.noEntry (pc.trans (ite_eq_left absent)) h.exit).weaken ?_
    exact fun _ ret => ⟨0xfffffffffffffffe,by decide,ret⟩
  let j := (inoWord x.ram).toNat
  obtain ⟨hi,selected⟩ := h.classify ok absent
  by_cases bad : Kind.unlink.wrong x.ram j = true
  · refine .inl ⟨12+4,selected.bind (m := 4) ?_⟩
    rintro y ⟨pc,ax,s⟩
    refine (h.exit.restore (q := .unlink) (pc.trans (ite_eq_left bad)) s.sp s.stride ax s.ram).weaken ?_
    exact fun _ ret => ⟨Kind.unlink.typeError,by decide,ret⟩
  let d := (dirWord x.ram).toNat
  have access : PhysicalJournal.Cert (12+12) x (fun y =>
      y.pc = (if deniedMask i x.ram d &&& 3 = 0 then Kind.unlink.edit else Kind.unlink.pc 47) ∧
      y.regs[0] = 0xfffffffffffffff3 ∧ Selected .unlink i rs x.ram j y) := by
    refine selected.bind (m := 12) ?_
    rintro y ⟨pc,_,s⟩
    exact s.permission (pc.trans (ite_eq_right bad)) (h.success ok).dir
      (by simp only [d,BitVec.ofNat_toNat,BitVec.setWidth_eq])
  by_cases pass : deniedMask i x.ram d &&& 3 = 0
  · have lo : 4 ≤ j := by
      apply ordinary (h.effect.tables rt) (h.uid uid) bad (by intro he; cases he)
      unfold j
      rw [(h.success ok).parent absent]
      exact pass
    refine .inr ⟨⟨ok,absent,lo,hi,pass⟩,_,access.weaken ?_⟩
    rintro y ⟨pc,_,s⟩
    exact ⟨pc.trans (ite_eq_left pass),s⟩
  · refine .inl ⟨12+12+4,access.bind (m := 4) ?_⟩
    rintro y ⟨pc,ax,s⟩
    refine (h.exit.restore (q := .unlink) (pc.trans (ite_eq_right pass)) s.sp s.stride ax s.ram).weaken ?_
    exact fun _ ret => ⟨0xfffffffffffffff3,by decide,ret⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
