import Kernel.Proofs.ProcessFilePoolFcntlStores

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Pool
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Avoid (OtherSite markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.ProcessFilePool (Tracked IncludeHeaders Headers Slots ReleaseStep)
open Kernel.Proofs.Direct.ProcessOutside
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History (ProtectedByte)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 950000
set_option pp.structureInstances false
open Direct.FsRun (Balanced)
variable {x : View} {p : Fin 16} {dst : Addr}

theorem copy (peer : p ≠ 1) (pc : x.pc = 0x202f7b) (arg : x.regs[7] = procAddr p)
    (small : x.regs[6].toNat < 32) (ok : Valid (file x.ram p x.regs[6]))
    (live : ∀ j : Fin 128, (file x.ram p x.regs[6]).toNat = j.val+1 →
      (openFile x.ram j).refs ≠ 0)
    (ax : x.regs[0] = dst) (bound : dst.toNat < 32) (empty : file x.ram p dst = 0) :
    Trail 17 x (Copied x p dst) := by
  refine (read (Kernel.Proofs.FilePoolFlags.Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.load pc arg small)).bind (k := 12) ?_
  intro a ld
  refine (increment ld.pc ok (by
    rw [ld.ram]
    apply live
    change _ = (file x.ram p x.regs[6]).toNat - 1 + 1
    have := ok.1
    omega) ld.src).bind (k := 8) ?_
  rintro b ⟨ip,br,bm⟩
  have rb : KeepsRegs [1,13,14,15] x.regs b.regs :=
    ld.regs.trans (br.mono (by simp))
  have empty' : file b.ram p dst = 0 := by
    rw [bm,ld.ram,counted_file _ p ok bound,empty]
  refine (read (Kernel.Proofs.FilePoolFlags.Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.checkFree ip ((rb 7 (by decide) (by decide)).trans arg)
    ((rb 0 (by decide) (by decide)).trans ax) bound empty')).bind (k := 4) ?_
  rintro c ⟨cp,idx,cr,cm⟩
  have rc : KeepsRegs [1,12] a.regs c.regs := (br.mono (by simp)).trans cr
  have arg' := (cr 7 (by decide) (by decide)).trans ((rb 7 (by decide) (by decide)).trans arg)
  refine (install peer cp arg' idx bound).weaken ?_
  rintro d ⟨dp,dr,dm⟩
  refine ⟨dp,?_,?_⟩
  · refine (ld.regs.mono ?_).trans ((rc.mono ?_).trans (dr.mono ?_))
    all_goals intro i hi; simp at hi ⊢; omega
  · rw [dm,cm,bm,ld.ram,rc 14 (by decide) (by decide),rc 15 (by decide) (by decide),
      rc 13 (by decide) (by decide),ld.src,ld.bits,ld.clo]
    simp [copied,copiedFlag]

theorem duplicate {x : View} {p : Fin 16} {ret dst : Addr}
    (peer : p ≠ 1) (bal : Balanced x.ram) (pc : x.pc = 0x202f6d) (arg : x.regs[7] = procAddr p)
    (small : x.regs[6].toNat < 32) (ok : Valid (file x.ram p x.regs[6]))
    (ax : x.regs[0] = dst) (bound : dst.toNat < 32) (empty : file x.ram p dst = 0)
    (stack : Stack x.regs[4]) (low : ret.toNat < 2^30) (word : memLoad x.ram x.regs[4] 64 = ret) :
    Trail 33 x (Returned x ret dst (dupRam x p dst)) := by
  let s := x.regs[4]-56
  have sp : x.regs[4] = s+56 := (BitVec.sub_add_cancel _ _).symm
  refine (read (Kernel.Proofs.FilePoolFlags.Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.save pc sp stack.area stack.lower)).bind (k := 25) ?_
  intro a start
  have fd := start.keep 6 (by decide) (by decide)
  have valid : Valid (file a.ram p a.regs[6]) := by
    rw [start.ram,fd,saves_file stack.area stack.lower x p small]
    exact ok
  have free : file a.ram p dst = 0 := by
    rw [start.ram,saves_file stack.area stack.lower x p bound,empty]
  have live : ∀ j : Fin 128, (file a.ram p a.regs[6]).toNat = j.val+1 →
      (openFile a.ram j).refs ≠ 0 := by
    intro j idx
    rw [start.ram,fd,saves_file stack.area stack.lower x p small] at idx
    have ref : Frame (Window (0x211d60 + 24*j.val) 4) x.ram a.ram := by
      rw [start.ram]
      have hi := j.isLt
      have lo := stack.lower
      exact (saves_frame stack.area x).mono fun q hq => by unfold Window at hq ⊢; omega
    rw [Dup2.refs_frame j ref]
    apply Dup2.live_of_slot bal p ⟨x.regs[6].toNat,small⟩ j
    rw [Dup2.slot_u16 x.ram p small]
    exact idx
  refine (copy peer start.pc ((start.keep 7 (by decide) (by decide)).trans arg) (fd.symm ▸ small)
    valid live ((start.keep 0 (by decide) (by decide)).trans ax) bound free).bind (k := 8) ?_
  intro b h
  have same : b.ram = dupRam x p dst := by
    rw [h.ram,start.ram,fd,start.keep 2 (by decide) (by decide)]
    simp only [s,copied,dupRam,spills_eq ax,saves_file stack.area stack.lower x p small,
      saves_flags stack.area stack.lower x p small]
  have words : Words s ret x b.ram := by
    rw [same,dupRam,spills_eq ax]
    exact Words.copy stack.area stack.lower (by rw [← sp]; exact word) p bound ok _
  refine (read (Kernel.Proofs.FilePoolFlags.Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.restore h.pc ((h.regs 4 (by decide) (by decide)).trans start.sp)
    stack.area low words)).weaken ?_
  intro z out
  refine ⟨out.pc,?_,?_,restored_regs start h out,out.ram.trans same⟩
  · rw [out.sp,sp,BitVec.add_assoc]; rfl
  · exact (out.keep 0 (by decide) (by decide)).trans ((h.regs 0 (by decide) (by decide)).trans
      ((start.keep 0 (by decide) (by decide)).trans ax))

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Pool
