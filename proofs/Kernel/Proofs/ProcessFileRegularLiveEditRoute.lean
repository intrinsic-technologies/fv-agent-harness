import Kernel.Proofs.ProcessFilesDomainRmdir

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (RuntimeTables poolWords)
open Kernel.Proofs.Registry.PC
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {q : Kind} {i : Fin 16} {rs : Regs} {m : Ram} {x : View} {w : InitialWorld}
  {P : Ram → Prop} {j : Nat}

theorem Resolved.pathsWithKind (h : Resolved q i rs m x) (rt : RuntimeTables w m)
    (uid : callerUid i m ≠ 0) (prior : P x.ram) :
    (∃ cost, PhysicalJournal.Cert cost x (fun y => PathResult rs m y ∧ P y.ram)) ∨
    (∃ cost j, 4 ≤ j ∧ j < 256 ∧ q.wrong x.ram j ≠ true ∧ PhysicalJournal.Cert cost x (fun y =>
      y.pc = q.edit ∧ Selected q i rs x.ram j y)) := by
  by_cases ok : x.regs[0] = 0
  case neg =>
    refine .inl ⟨2+4,(status h.pc).bind (m := 4) ?_⟩
    rintro y ⟨pc,regs,ram⟩
    refine (h.exit.restore (pc.trans (ite_eq_right ok)) (by rw [regs,h.sp])
      (by rw [regs,h.stride]) (r := x.regs[0]) (by rw [regs]) ram).weaken ?_
    exact fun _ ret => ⟨ret.result h.nonblocking h.effect,by rw [ret.ram]; exact prior⟩
  by_cases absent : inoWord x.ram = 0xffffffff
  · refine .inl ⟨6+6,(h.target ok).bind (m := 6) ?_⟩
    rintro y ⟨pc,_,base⟩
    refine (base.noEntry (pc.trans (ite_eq_left absent)) h.exit).weaken ?_
    exact fun _ ret => ⟨ret.result (by decide) h.effect,by rw [ret.ram]; exact prior⟩
  let j := (inoWord x.ram).toNat
  obtain ⟨hi,selected⟩ := h.classify ok absent
  by_cases bad : q.wrong x.ram j = true
  · refine .inl ⟨12+4,selected.bind (m := 4) ?_⟩
    rintro y ⟨pc,ax,s⟩
    refine (h.exit.restore (q := q) (pc.trans (ite_eq_left bad)) s.sp s.stride ax s.ram).weaken ?_
    exact fun _ ret => ⟨ret.result (by cases q <;> decide) h.effect,by rw [ret.ram]; exact prior⟩
  rcases guardName q i hi h.exit with ⟨cost,fail⟩ | ⟨root,cost,guard⟩
  · refine .inl ⟨12+cost,selected.bind (m := cost) ?_⟩
    rintro y ⟨pc,_,s⟩
    refine (fail y s (pc.trans (ite_eq_right bad))).weaken ?_
    exact fun _ ret => ⟨ret.result (by decide) h.effect,by rw [ret.ram]; exact prior⟩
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
    refine .inr ⟨_,j,lo,hi,bad,access.weaken ?_⟩
    rintro y ⟨pc,_,s⟩
    exact ⟨pc.trans (ite_eq_left pass),s⟩
  · refine .inl ⟨12+cost+12+4,access.bind (m := 4) ?_⟩
    rintro y ⟨pc,ax,s⟩
    refine (h.exit.restore (q := q) (pc.trans (ite_eq_right pass)) s.sp s.stride ax s.ram).weaken ?_
    exact fun _ ret => ⟨ret.result (by decide) h.effect,by rw [ret.ram]; exact prior⟩

def EditFor (q : Kind) (P : Ram → Prop) : Prop :=
  ∀ {w : InitialWorld} {i : Fin 16} {rs : Regs} {m : Ram} {j : Nat} {x : View},
    Selected q i rs m j x → x.pc = q.edit → 4 ≤ j → j < 256 → q.wrong m j ≠ true →
    RuntimeTables w m → Exit rs m → P m →
      ∃ cost, PhysicalJournal.Cert cost x (fun y => PathResult rs m y ∧ P y.ram)

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
