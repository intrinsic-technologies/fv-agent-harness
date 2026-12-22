import Kernel.Proofs.FamilyPathsRemoveHandlerFilter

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

theorem Resolved.rmdirPaths (h : Resolved q i rs m x) (rt : RuntimeTables w m)
    (uid : callerUid i m ≠ 0) (prior : P x.ram) :
    (∃ cost, PhysicalJournal.Cert cost x (fun y => PathResult rs m y ∧ P y.ram)) ∨
    (∃ cost j, 4 ≤ j ∧ j < 256 ∧ PhysicalJournal.Cert cost x (fun y =>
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
    refine .inr ⟨_,j,lo,hi,access.weaken ?_⟩
    rintro y ⟨pc,_,s⟩
    exact ⟨pc.trans (ite_eq_left pass),s⟩
  · refine .inl ⟨12+cost+12+4,access.bind (m := 4) ?_⟩
    rintro y ⟨pc,ax,s⟩
    refine (h.exit.restore (q := q) (pc.trans (ite_eq_right pass)) s.sp s.stride ax s.ram).weaken ?_
    exact fun _ ret => ⟨ret.result (by decide) h.effect,by rw [ret.ram]; exact prior⟩

variable (erase : ∀ {r n : Ram} {v : Nat} {bp : Addr}, 4 ≤ v → v < 256 → P r →
  Direct.FsRecovery.Inode.Effects poolWords v (putRam r v) 0x123fef8 bp n →
  n = SlotModel.FsRecovery.Inode.output (putRam r v) 0x123fef8 bp v → P n)

include erase in
private theorem Put.runIndex (h : Put rs m j x) (lo : 4 ≤ j) (hi : j < 256)
    (old : RuntimeTables w m) (exit : Exit rs m) (prior : P m) :
    PhysicalJournal.Cert (putCost m j + 6) x (fun y => PathResult rs m y ∧ P y.ram) := by
  have room : Room 0x123fef8 := ⟨by decide,by decide⟩
  have start : Change j 0x123fef8 m x.ram := by
    rw [h.ram]
    exact (Change.detach m lo hi room).trans (Change.call _ j room 0x2048e1)
  have inv := (start.effect.tables old).boot.fs
  have ret : memLoad x.ram 0x123fef8 64 = 0x2048e1 := by
    rw [h.ram,putRam]
    exact word64_at _ _ _
  have code := ReapJournal.Checked.SlotModel.FsRecovery.Inode.ramfs_inode_put_exact
    hi (by decide) inv room.stack (by decide) h.pc h.sp h.arg ret
  have cost : Direct.FsRecovery.Inode.cost x.ram 0x123fef8 x.regs[5] j = putCost m j := by
    rw [h.ram,h.bp]
    rfl
  rw [cost] at code
  refine AvoidCert.bind code (k := 6) ?_
  rintro y ⟨out,ram⟩
  have done := start.trans (Change.put lo hi room out.effects)
  have stride := (out.regs 15 (by decide) (by decide)).trans h.stride
  refine ((done.exit hi exit).success (q := .rmdir) out.pc out.sp stride rfl).weaken ?_
  intro z back
  refine ⟨back.result (by decide) done.effect,?_⟩
  rw [back.ram]
  have effects := out.effects
  rw [h.ram] at effects ram
  exact erase lo hi prior effects ram

include erase in
theorem Selected.rmdirIndex (h : Selected .rmdir i rs m j x) (pc : x.pc = 0x20487c)
    (lo : 4 ≤ j) (hi : j < 256) (old : RuntimeTables w m) (exit : Exit rs m) (prior : P m) :
    ∃ cost, PhysicalJournal.Cert cost x (fun y => PathResult rs m y ∧ P y.ram) := by
  rcases h.empty pc exit with ⟨cost,fail⟩ | ⟨cost,ready⟩
  · exact ⟨cost,fail.weaken fun _ ret => ⟨ret.result (by decide) (.inputs (.refl _)),by rw [ret.ram]; exact prior⟩⟩
  refine ⟨cost+(2+(putCost m j + 6)),ready.bind (m := 2+(putCost m j + 6)) ?_⟩
  rintro y ⟨rip,sel⟩
  refine (sel.invokePut rip hi).bind (m := putCost m j + 6) ?_
  exact fun _ called => called.runIndex erase lo hi old exit prior

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
