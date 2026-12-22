import Kernel.Proofs.FamilyPathsReturnFilter
import Kernel.Proofs.FamilyPathsRemoveProtected

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {q : Kind} {i : Fin 16} {rs : Regs} {m : Ram} {x : View} {w : InitialWorld}

theorem Resolved.routeF (h : Resolved q i rs m x) (rt : RuntimeTables w m)
    (uid : callerUid i m ≠ 0) (kept : Frame (Window 0x62a9c0 22) m x.ram) :
    (∃ cost, PhysicalJournal.Cert cost x (PathResultF rs m)) ∨
    (∃ cost j, 4 ≤ j ∧ j < 256 ∧ PhysicalJournal.Cert cost x (fun y =>
      y.pc = q.edit ∧ Selected q i rs x.ram j y)) := by
  have saved : PathEffectF m x.ram := ⟨h.effect,kept⟩
  by_cases ok : x.regs[0] = 0
  case neg =>
    refine .inl ⟨2+4,(status h.pc).bind (m := 4) ?_⟩
    rintro y ⟨pc,regs,ram⟩
    refine (h.exit.restore (pc.trans (ite_eq_right ok)) (by rw [regs,h.sp])
      (by rw [regs,h.stride]) (r := x.regs[0]) (by rw [regs]) ram).weaken ?_
    exact fun _ ret => ret.resultF h.nonblocking saved
  by_cases absent : inoWord x.ram = 0xffffffff
  · refine .inl ⟨6+6,(h.target ok).bind (m := 6) ?_⟩
    rintro y ⟨pc,_,base⟩
    refine (base.noEntry (pc.trans (ite_eq_left absent)) h.exit).weaken ?_
    exact fun _ ret => ret.resultF (by decide) saved
  let j := (inoWord x.ram).toNat
  obtain ⟨hi,selected⟩ := h.classify ok absent
  by_cases bad : q.wrong x.ram j = true
  · refine .inl ⟨12+4,selected.bind (m := 4) ?_⟩
    rintro y ⟨pc,ax,s⟩
    refine (h.exit.restore (q := q) (pc.trans (ite_eq_left bad)) s.sp s.stride ax s.ram).weaken ?_
    exact fun _ ret => ret.resultF (by cases q <;> decide) saved
  rcases guardName q i hi h.exit with ⟨cost,fail⟩ | ⟨root,cost,guard⟩
  · refine .inl ⟨12+cost,selected.bind (m := cost) ?_⟩
    rintro y ⟨pc,_,s⟩
    refine (fail y s (pc.trans (ite_eq_right bad))).weaken ?_
    exact fun _ ret => ret.resultF (by decide) saved
  let d := (dirWord x.ram).toNat
  have access : PhysicalJournal.Cert (12+cost+12) x (fun y =>
      y.pc = (if deniedMask i x.ram d &&& 3 = 0 then q.edit else q.pc 47) ∧
      y.regs[0] = 0xfffffffffffffff3 ∧ Selected q i rs x.ram j y) := by
    have first : PhysicalJournal.Cert (12+cost) x (fun y =>
        y.pc = q.perm ∧ Selected q i rs x.ram j y) := by
      refine selected.bind (m := cost) ?_
      rintro y ⟨pc,_,s⟩
      exact guard y s (pc.trans (ite_eq_right bad))
    refine first.bind (m := 12) ?_
    rintro y ⟨pc,s⟩
    exact s.permission pc (h.success ok).dir (by simp only [d,BitVec.ofNat_toNat,BitVec.setWidth_eq])
  by_cases pass : deniedMask i x.ram d &&& 3 = 0
  · have lo : 4 ≤ j := by
      apply ordinary (h.effect.tables rt) (h.uid uid) bad (fun r => (root r).1)
      unfold j
      rw [(h.success ok).parent absent]
      exact pass
    refine .inr ⟨_,j,lo,hi,access.weaken ?_⟩
    rintro y ⟨pc,_,s⟩
    exact ⟨pc.trans (ite_eq_left pass),s⟩
  · refine .inl ⟨12+cost+12+4,access.bind (m := 4) ?_⟩
    rintro y ⟨pc,ax,s⟩
    refine (h.exit.restore (q := q) (pc.trans (ite_eq_right pass)) s.sp s.stride ax s.ram).weaken ?_
    exact fun _ ret => ret.resultF (by decide) saved

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
