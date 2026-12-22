import Kernel.Proofs.ProcessFilePoolFcntlCopy

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Pool
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Avoid (OtherSite markOther)
open Kernel.Proofs.Direct.ProcessFilePool (Tracked IncludeHeaders Headers Slots ReleaseStep)
open Kernel.Proofs.Direct.ProcessOutside
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History (ProtectedByte)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 950000
set_option pp.structureInstances false
open Direct.FsRun (Balanced)
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline
  (fcntlCost FcntlPost value dupExit selected)
variable {x y z : View} {p : Fin 16} {dst ret : Addr}

theorem selected_run (peer : p ≠ 1) (bal : Balanced x.ram) (c : Source x p ret) (ip : z.pc = 0x202f6d)
    (ax : z.regs[0] = dst) (regs : KeepsRegs [0,1,8] x.regs z.regs)
    (ram : z.ram = x.ram)
    (found : WordCompare.Alloc.Inline.Selected x.ram p x.regs[1].toNat dst) :
    Trail 33 z (Outcome x p ret (.dup dst)) := by
  have fd := regs 6 (by decide) (by decide)
  have sp := regs 4 (by decide) (by decide)
  refine (duplicate peer (by rw [ram]; exact bal) ip ((regs 7 (by decide) (by decide)).trans c.arg)
    (by rw [fd]; exact c.small) (by rw [ram,fd]; exact c.valid) ax found.upper
    (by rw [ram]; exact selected_empty found)
    (by rw [sp]; exact c.stack) c.low (by rw [ram,sp]; exact c.word)).weaken ?_
  intro t out
  refine ⟨out.pc,by rw [out.sp,sp],out.result,?_,out.ram.trans (dupRam_eq p dst regs ram)⟩
  exact (regs.mono (by intro i hi; simp at hi ⊢; omega)).trans out.regs

theorem search (peer : p ≠ 1) (bal : Balanced x.ram) (c : Source x p ret) (route : Checked x 0x202f27 (-22) y) :
    Trail (searchCost x p) y (Outcome x p ret (choice x p)) := by
  have run := Kernel.Proofs.FilePoolFlags.Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.fcntlRun p route.pc ((route.regs 7 (by decide) (by decide)).trans c.arg) route.result
  simp only [FcntlPost,route.regs 1 (by decide) (by decide),route.ram] at run
  unfold searchCost
  refine (read run).bind ?_
  intro z h
  simp only [choice]
  by_cases bad : 31 < x.regs[1].toNat
  · rw [ite_eq_left bad] at h
    rw [ite_eq_left bad]
    have hold : AtRet x 0x202ef1 (-22) x.ram z := by
      refine ⟨h.pc,h.value,(route.regs.mono ?_).trans (h.regs.mono ?_),h.ram.trans route.ram⟩
      all_goals intro i hi; simp at hi ⊢; omega
    exact read (Kernel.Proofs.FilePoolFlags.Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.AtRet.finish hold
      ⟨markOther _ _ Fcntl.ip202ef1 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl,fun _ _ => Avoids.nil⟩ c.stack c.low c.word)
  · rw [ite_eq_right bad] at h
    rw [ite_eq_right bad]
    have regs : KeepsRegs [0,1,8] x.regs z.regs := by
      refine (route.regs.mono ?_).trans (h.regs.mono ?_)
      all_goals intro i hi; simp at hi ⊢; omega
    have ip := h.pc
    unfold dupExit at ip
    by_cases full : value x.ram p x.regs[1].toNat = -24
    · rw [ite_eq_left full] at ip
      rw [ite_eq_left full]
      have hold : AtRet x 0x202ef1 (-24) x.ram z :=
        ⟨ip,h.value.trans full,regs,h.ram.trans route.ram⟩
      exact read (Kernel.Proofs.FilePoolFlags.Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.AtRet.finish hold
        ⟨markOther _ _ Fcntl.ip202ef1 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl,fun _ _ => Avoids.nil⟩ c.stack c.low c.word)
    · rw [ite_eq_right full] at ip
      rw [ite_eq_right full]
      exact selected_run peer bal c ip h.value regs (h.ram.trans route.ram) (selected (by omega) full)

theorem setRun (peer : p ≠ 1) (c : Source x p ret) (h : Checked x 0x202f4c (-22) y) :
    Trail 7 y (Outcome x p ret .setfd) := by
  have fd := h.regs 6 (by decide) (by decide)
  have run := set peer h.pc ((h.regs 7 (by decide) (by decide)).trans c.arg) (by rw [fd]; exact c.small)
  rw [fd,h.ram,h.regs 1 (by decide) (by decide)] at run
  exact run.bind (k := 1) fun _ a => read (Kernel.Proofs.FilePoolFlags.Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.AtRet.finish
    (a.before h.regs) ⟨markOther _ _ Fcntl.ip202f64 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl,fun _ _ => Avoids.nil⟩ c.stack c.low
    ((set_word c.stack c.small p).trans c.word))

theorem execute (peer : p ≠ 1) (bal : Balanced x.ram) (c : Source x p ret) (h : Checked x (target x.regs[2]) (-22) y) :
    Trail (commandCost x p) y (Outcome x p ret (command x p)) := by
  unfold target at h
  unfold command commandCost
  by_cases d : x.regs[2] = 0 ∨ x.regs[2] = 0x406
  · rw [ite_eq_left d] at h
    rw [ite_eq_left d,ite_eq_left d]
    exact search peer bal c h
  rw [ite_eq_right d] at h
  rw [ite_eq_right d,ite_eq_right d]
  by_cases g : x.regs[2] = 1
  · rw [ite_eq_left g] at h
    rw [ite_eq_left g,ite_eq_left g]
    exact read (Kernel.Proofs.FilePoolFlags.Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.getRun c h)
  rw [ite_eq_right g] at h
  rw [ite_eq_right g,ite_eq_right g]
  by_cases s : x.regs[2] = 2
  · rw [ite_eq_left s] at h
    rw [ite_eq_left s,ite_eq_left s]
    exact setRun peer c h
  rw [ite_eq_right s] at h
  rw [ite_eq_right s,ite_eq_right s]
  exact read (Kernel.Proofs.FilePoolFlags.Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.reply c.toCaller h)

theorem run (peer : p ≠ 1) (bal : Balanced x.ram) (pc : x.pc = 0x202ec0) (c : Caller x p ret) :
    Trail (cost x p) x (Outcome x p ret (action x p)) := by
  unfold cost action
  refine (read (Kernel.Proofs.FilePoolFlags.Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.lookup pc c.arg)).bind ?_
  intro y h
  unfold next at h
  by_cases good : lookupResult p x = 0
  · rw [ite_eq_left good] at h
    rw [ite_eq_left good,ite_eq_left good]
    have go := Kernel.Proofs.FilePoolFlags.Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.route h.pc
    rw [h.regs 2 (by decide) (by decide)] at go
    refine (read go).bind ?_
    intro z a
    exact execute peer bal (c.source good) ⟨a.pc,a.result,h.regs.trans a.regs,a.ram.trans h.ram⟩
  · rw [ite_eq_right good] at h
    rw [ite_eq_right good,ite_eq_right good]
    exact read (Kernel.Proofs.FilePoolFlags.Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.reply c h)

theorem sys_fcntl {x : View} {p : Fin 16} {ret : Addr}
    (peer : p ≠ 1) (bal : Balanced x.ram) (pc : x.pc = 0x202ec0) (c : Caller x p ret) :
    Trail (cost x p) x (Post x p ret) := by
  apply (run peer bal pc c).weaken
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

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Pool
