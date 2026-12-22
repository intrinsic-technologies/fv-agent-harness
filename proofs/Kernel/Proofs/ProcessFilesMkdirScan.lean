import Kernel.Proofs.ProcessFilesMkdirSpace

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.Signed
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.KernelObjects.Ramfs (inoId inoNlink inodeAddr_bounds)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd HistKept EndAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath (FilterBytes)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {rs : Regs} {m r : Ram} {x : View} {Q : Ram → Prop} {P : Prop}

structure ScratchPrep (rs : Regs) (m r : Ram) : Prop extends PreparedF rs m r where
  scratch : Frame (fun p => Inputs p ∧ ¬ pathScratch p) m r

theorem ScratchPrep.spill (h : ScratchPrep rs m r) {q : Nat} {a : Addr} {v : BitVec q}
    (lo : 0x123fec0 ≤ a.toNat) (hi : a.toNat+q/8 ≤ 0x123fee8) :
    ScratchPrep rs m (memStore r a v) := by
  refine ⟨h.toPreparedF.spill (v := v) lo hi,Frame.afterWrite r a v h.scratch (by omega) ?_⟩
  intro p hp l u
  apply hp.2
  left
  unfold Window
  omega

def Stop (rs : Regs) (m : Ram) (Q : Ram → Prop) (P : Prop) (y : View) : Prop :=
  (∃ n v, ScratchPrep rs m n ∧ PathReturn rs v n y ∧ v.msb = true ∧ v ≠ 0xffffffffffffffef ∧ ¬ P) ∨
  ∃ n i, ScratchPrep rs m n ∧ mkdirParentOk n ∧ 0 < i ∧ i < 256 ∧ inoId n i = 0 ∧
    MkdirFill n i y ∧ Q n

theorem enospc (h : ScratchPrep rs m r) (blocked : ¬ P) (pc : x.pc = 0x2047ae)
    (sp : x.regs[4] = 0x123fec0) (cx : x.regs[1] = 0xffffffffffffffe4) (ram : x.ram = r) :
    PhysicalJournal.Cert 12 x (Stop rs m Q P) :=
  (h.exit.finish pc sp cx ram).weaken fun _ ret =>
    .inl (⟨_,_,h,ret,by decide,by decide,blocked⟩)

theorem scan (h : ScratchPrep rs m r) (par : mkdirParentOk r) (record : Q r) (enough : P → Space r) :
    ∃ cost, ∀ y, MkdirScan r 1 y → y.pc = 0x2046e0 → PhysicalJournal.Cert cost y (Stop rs m Q P) := by
  by_cases space : Space r
  · obtain ⟨cost,i,pos,hi,free,run⟩ := scanFree r 255 (i := 1) rfl space
    refine ⟨cost+5,fun y start pc => (run y start pc).bind ?_⟩
    rintro z ⟨ip,test⟩
    exact (PathsReplay.Direct.SlotModel.FsRun.Paths.MkdirTested.clearCall test ip hi free).weaken
      fun _ fill => .inr ⟨r,i,h,par,pos,hi,free,fill,record⟩
  rcases PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirSlots r 255 (i := 1) rfl (by decide) with
    ⟨cost,i,pos,hi,free,run⟩ | ⟨cost,run⟩
  · refine ⟨cost+5,fun y start pc => (run y start pc).bind ?_⟩
    rintro z ⟨ip,test⟩
    exact (PathsReplay.Direct.SlotModel.FsRun.Paths.MkdirTested.clearCall test ip hi free).weaken
      fun _ fill => .inr ⟨r,i,h,par,pos,hi,free,fill,record⟩
  · refine ⟨cost+(2+12),fun y start pc => (run y start pc).bind ?_⟩
    rintro z ⟨ip,sp,ram⟩
    refine (PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirFull ip).bind ?_
    rintro t ⟨next,stack,cx,mem⟩
    exact enospc h (fun h => space (enough h)) next (stack.trans sp) cx (mem.trans ram)

theorem limit (h : ScratchPrep rs m r) (par : mkdirParentOk r)
    (record : nextInode r ≠ 0xffffffffffffffff → Q (modeRam r rs[2]))
    (enough : P → nextInode r ≠ 0xffffffffffffffff ∧ Space (modeRam r rs[2])) :
    ∃ cost, ∀ y : View, y.pc = 0x2046a0 → y.regs[4] = 0x123fec0 → y.regs[5] = 0x123ff10 →
      y.regs[14] = rs[2] → y.ram = r → PhysicalJournal.Cert cost y (Stop rs m Q P) := by
  by_cases limit : nextInode r = 0xffffffffffffffff
  · refine ⟨3+12,fun y pc sp _ _ ram =>
      (PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirLimit pc).bind ?_⟩
    rintro z ⟨ip,cx,keep,mem⟩
    rw [ram,ite_eq_left limit] at ip
    exact enospc h (fun h => (enough h).1 limit) ip ((keep 4 (by decide) (by decide)).trans sp) cx (mem.trans ram)
  have updated : ScratchPrep rs m (modeRam r rs[2]) := h.spill (by decide) (by decide)
  obtain ⟨cost,run⟩ := scan (P := P) updated (par.mode _) (record limit) (fun h => (enough h).2)
  refine ⟨3+(6+cost),fun y pc sp bp mode ram =>
    (PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirLimit pc).bind ?_⟩
  rintro z ⟨ip,_,keep,mem⟩
  rw [ram,ite_eq_right limit] at ip
  refine (PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirStart ip
    ((keep 4 (by decide) (by decide)).trans sp) ((keep 5 (by decide) (by decide)).trans bp)).bind ?_
  rintro t ⟨next,scan⟩
  rw [mem,ram,keep 14 (by decide) (by decide),mode] at scan
  exact run t scan next

theorem access (i : Fin 16) {d : Nat} (h : ScratchPrep rs m (parentRam r d)) (hd : d < 256)
    (record : deniedBits i (parentRam r d) d &&& 3 = 0 →
      nextInode (uidRam i (parentRam r d)) ≠ 0xffffffffffffffff →
      Q (modeRam (uidRam i (parentRam r d)) rs[2]))
    (enough : P → deniedBits i (parentRam r d) d &&& 3 = 0 ∧
      nextInode (uidRam i (parentRam r d)) ≠ 0xffffffffffffffff ∧
      Space (modeRam (uidRam i (parentRam r d)) rs[2])) :
    ∃ cost, ∀ y, MkdirAccess i rs (parentRam r d) d y →
      PhysicalJournal.Cert cost y (Stop rs m Q P) := by
  have saved : ScratchPrep rs m (uidRam i (parentRam r d)) := h.spill (by decide) (by decide)
  by_cases perm : deniedBits i (parentRam r d) d &&& 3 = 0
  · obtain ⟨cost,run⟩ := limit (P := P) saved (mkdirParentOk.uid i r hd) (record perm) (fun h => (enough h).2)
    refine ⟨2+cost,fun y a => (PathsReplay.Direct.SlotModel.FsRun.Paths.MkdirAccess.check a).bind ?_⟩
    rintro z ⟨pc,regs,ram⟩
    exact run z (pc.trans (ite_eq_left perm)) (by rw [regs,a.sp]) (by rw [regs,a.bp])
      (by rw [regs,a.mode]) (ram.trans a.ram)
  · refine ⟨2+8,fun y a => (PathsReplay.Direct.SlotModel.FsRun.Paths.MkdirAccess.check a).bind ?_⟩
    rintro z ⟨pc,regs,ram⟩
    refine (saved.exit.restore (pc.trans (ite_eq_right perm)) (by rw [regs,a.sp])
      (v := 0xfffffffffffffff3) (by rw [regs,a.error]) (ram.trans a.ram)).weaken ?_
    exact fun _ ret => .inl (⟨_,_,saved,ret,by decide,by decide,fun h => perm (enough h).1⟩)

theorem parent (i : Fin 16) {d : Nat} (h : ScratchPrep rs m r)
    (hd : d < 256) (word : memLoad r 0x123fedc#64 32 = BitVec.ofNat 32 d)
    (record : inoNlink (parentRam r d) d ≠ 0 → deniedBits i (parentRam r d) d &&& 3 = 0 →
      nextInode (uidRam i (parentRam r d)) ≠ 0xffffffffffffffff →
      Q (modeRam (uidRam i (parentRam r d)) rs[2]))
    (enough : P → inoNlink (parentRam r d) d ≠ 0 ∧ deniedBits i (parentRam r d) d &&& 3 = 0 ∧
      nextInode (uidRam i (parentRam r d)) ≠ 0xffffffffffffffff ∧
      Space (modeRam (uidRam i (parentRam r d)) rs[2])) :
    ∃ cost, ∀ y, MkdirParent i rs r y → PhysicalJournal.Cert cost y (Stop rs m Q P) := by
  have spill : ScratchPrep rs m (parentRam r d) := h.spill (by decide) (by decide)
  by_cases gone : inoNlink (parentRam r d) d = 0
  · refine ⟨5+(2+8),fun y parent =>
      (PathsReplay.Direct.SlotModel.FsRun.Paths.MkdirParent.link parent hd word).bind ?_⟩
    intro z link
    refine (PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirNoParent
      (link.pc.trans (ite_eq_left gone))).bind ?_
    rintro t ⟨pc,sp,ax,ram⟩
    refine (spill.exit.restore pc (sp.trans link.sp) ax (ram.trans link.ram)).weaken ?_
    exact fun _ ret => .inl (⟨_,_,spill,ret,by decide,by decide,fun h => (enough h).1 gone⟩)
  · obtain ⟨cost,run⟩ := access (P := P) i spill hd (record gone) (fun h => (enough h).2)
    refine ⟨5+(9+cost),fun y parent =>
      (PathsReplay.Direct.SlotModel.FsRun.Paths.MkdirParent.link parent hd word).bind ?_⟩
    intro z link
    exact (PathsReplay.Direct.SlotModel.FsRun.Paths.MkdirLink.access link hd gone).bind run

def CreatedFrom (i : Fin 16) (rs : Regs) (x : View) (n : Ram) : Prop :=
  ∃ d, d < 256 ∧ memLoad x.ram 0x123fedc 32 = BitVec.ofNat 32 d ∧
    inoNlink (parentRam x.ram d) d ≠ 0 ∧ deniedBits i (parentRam x.ram d) d &&& 3 = 0 ∧
    nextInode (uidRam i (parentRam x.ram d)) ≠ 0xffffffffffffffff ∧
    n = modeRam (uidRam i (parentRam x.ram d)) rs[2]

def Decision (i : Fin 16) (rs : Regs) (m : Ram) (x y : View) : Prop :=
  (∃ v, MkdirEarly x v ∧ PathReturn rs v x.ram y) ∨
    (MkdirMissing x ∧ Stop rs m (CreatedFrom i rs x) (Room i rs x) y)

theorem route {i : Fin 16} (h : MkdirResolved i rs m x) :
    ∃ cost, PhysicalJournal.Cert cost x (Decision i rs m x) := by
  have pre : ScratchPrep rs m x.ram := ⟨⟨⟨h.saved,h.ret⟩,effectScratch h.frame⟩,h.frame⟩
  rcases h.decideName with ⟨cost,v,early,done⟩ | ⟨missing,hd,ready⟩
  · exact ⟨cost,done.weaken fun _ ret => .inl ⟨v,early,ret⟩⟩
  · obtain ⟨cost,run⟩ := parent (P := Room i rs x) (Q := CreatedFrom i rs x) i pre hd (by simp)
      (fun link pass low => ⟨_,hd,by simp,link,pass,low,rfl⟩) Room.words
    refine ⟨7+cost,ready.bind ?_⟩
    intro y a
    exact (run y a).weaken fun _ stop => .inr ⟨missing,stop⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.Signed
