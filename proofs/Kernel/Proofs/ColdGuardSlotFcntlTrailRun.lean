import Kernel.Proofs.ColdGuardSlotFcntlTrailStores
import Kernel.Proofs.ColdGuardSlotFcntlTrailScan
import Kernel.Proofs.ColdGuardSlotFcntl
import Kernel.Proofs.RunEdgePolicy
import Kernel.Proofs.SlotModelBoundary

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Proofs.Direct.FsRun (lm)

variable {x : View} {p : Fin 16} {ret dst : Addr}

theorem duplicate (pc : x.pc = 0x202f6d) (arg : x.regs[7] = procAddr p)
    (small : x.regs[6].toNat < 32) (ok : Valid (file x.ram p x.regs[6]))
    (ax : x.regs[0] = dst) (bound : dst.toNat < 32) (empty : file x.ram p dst = 0)
    (stack : Stack x.regs[4]) (low : ret.toNat < 2^30) (word : memLoad x.ram x.regs[4] 64 = ret) :
    Trail 33 x (Returned x ret dst (dupRam x p dst)) := by
  let s := x.regs[4]-56
  have sp : x.regs[4] = s+56 := (BitVec.sub_add_cancel _ _).symm
  refine (save pc sp stack.area stack.lower).bind (m := 25) ?_
  intro a start
  have fd := start.keep 6 (by decide) (by decide)
  have valid : Valid (file a.ram p a.regs[6]) := by
    rw [start.ram,fd,saves_file stack.area stack.lower x p small]
    exact ok
  have free : file a.ram p dst = 0 := by
    rw [start.ram,saves_file stack.area stack.lower x p bound,empty]
  refine (copy start.pc ((start.keep 7 (by decide) (by decide)).trans arg) (fd.symm ▸ small)
    valid ((start.keep 0 (by decide) (by decide)).trans ax) bound free).bind (m := 8) ?_
  intro b h
  have same : b.ram = dupRam x p dst := by
    rw [h.ram,start.ram,fd,start.keep 2 (by decide) (by decide)]
    simp only [s,copied,dupRam,spills_eq ax,saves_file stack.area stack.lower x p small,
      saves_flags stack.area stack.lower x p small]
  have words : Words s ret x b.ram := by
    rw [same,dupRam,spills_eq ax]
    exact Words.copy stack.area stack.lower (by rw [← sp]; exact word) p bound ok _
  refine (restore h.pc ((h.regs 4 (by decide) (by decide)).trans start.sp)
    stack.area low words).weaken ?_
  intro z out
  refine ⟨out.pc,?_,?_,restored_regs start h out,out.ram.trans same⟩
  · rw [out.sp,sp,BitVec.add_assoc]; rfl
  · exact (out.keep 0 (by decide) (by decide)).trans ((h.regs 0 (by decide) (by decide)).trans
      ((start.keep 0 (by decide) (by decide)).trans ax))

fcntl_trace selected_run from FsRun.Fcntl.selected_run
fcntl_trace search from FsRun.Fcntl.search
fcntl_trace getRun from FsRun.Fcntl.getRun
fcntl_trace setRun from FsRun.Fcntl.setRun
fcntl_trace reply from FsRun.Fcntl.reply
fcntl_trace execute from FsRun.Fcntl.execute
fcntl_trace run from FsRun.Fcntl.run

theorem sys_fcntl (pc : x.pc = 0x202ec0) (c : Caller x p ret) :
    Trail (cost x p) x (Post x p ret) := by
  apply (run pc c).weaken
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

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History
