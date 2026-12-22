import Kernel.Proofs.SysCallFcntlQuiet
import Kernel.Proofs.ColdGuardSlotFcntlTrailRun
import Kernel.Proofs.FxStateJournal
import Kernel.Proofs.LoaderBoundaryPlan
import Kernel.Proofs.SlotModelDebug

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History (ProtectedByte)
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Proofs.Direct.FsRun (lm)

variable {m : Ram} {x : View} {p : Fin 16} {s d dst : Addr} {n : BitVec 16}

theorem avoidWord (p : Fin 16) (small : d.toNat < 32) (v : BitVec 16) :
    Avoids ProtectedByte (Write.store (slotAddr (procAddr p) d) v).journal := by
  have addr := slot_nat p small
  have hp := p.isLt
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · intro q hq h
    unfold Window at hq
    exact History.skipsSlot small p h ⟨by omega,by omega⟩

theorem avoidFlag (p : Fin 16) (small : d.toNat < 32) (v : BitVec 8) :
    Avoids ProtectedByte (Write.store (flagAddr p d) v).journal := by
  have addr := slot_nat p small
  have flag := flag_nat p small
  have hp := p.isLt
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · intro q hq h
    unfold Window at hq
    exact History.skipsSlot small p h ⟨by omega,by omega⟩

theorem avoidCount (ok : Valid n) (v : BitVec 32) :
    Avoids ProtectedByte (Write.store (refAddr n) v).journal := by
  have addr := ref_nat ok
  have hi := ok.2
  have lo := ok.1
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · rintro q hq (⟨i,role⟩ | pipes)
    · have := i.isLt
      unfold Window at *
      omega
    · unfold Window at hq
      omega

theorem avoidPush (area : Inside Workspace s 64) (low : 0x1220000 ≤ s.toNat)
    (a : Addr) (part : s.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ s.toNat + 64) (v : Addr) :
    Avoids ProtectedByte (Write.store a v).journal := by
  have bound := area.1
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · rintro q hq (⟨i,role⟩ | pipes)
    · have := i.isLt
      unfold Window at *
      omega
    · unfold Window at hq
      omega

theorem avoidPushAt (area : Inside Workspace s 64) (low : 0x1220000 ≤ s.toNat)
    (off : Nat) (hi : off+8 ≤ 64) (v : Addr) :
    Avoids ProtectedByte (Write.store (s + bump off) v).journal := by
  have bound := area.1
  exact avoidPush area low _ (by rw [bump,addr_sum s off (by omega)]; omega) v

macro "quiet_reg " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine Trail.issue $site ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [Direct.Form.move,Direct.Form.xor32,Direct.Form.read8,
     shortReg,$facts,*]))

macro "quiet_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine AvoidCert.issue (mark _ _ $site rfl unchanged) ?_ ?_ (fun _ => ?_) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [SlotModel.Form.push,SlotModel.Form.pushX,SlotModel.Form.store8,
     SlotModel.Form.store8X,Direct.Form.move,Direct.Form.xor32,Direct.Form.read8,
     shortReg,$facts,*]))

theorem save (pc : x.pc = 0x202f6d) (sp : x.regs[4] = s+56)
    (area : Inside Workspace s 64) (low : 0x1220000 ≤ s.toNat) :
    Trail 8 x (Saved s x) := by
  apply Trail.atPc pc
  quiet_step Fcntl.ip202f6d with [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 48 8 (by decide)
  · exact avoidPushAt area low 48 (by decide) _
  quiet_reg Quiet.ip202f6e with []
  quiet_step Fcntl.ip202f71 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 40 8 (by decide)
  · exact avoidPushAt area low 40 (by decide) _
  quiet_step Fcntl.ip202f73 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 32 8 (by decide)
  · exact avoidPushAt area low 32 (by decide) _
  quiet_step Fcntl.ip202f75 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 24 8 (by decide)
  · exact avoidPushAt area low 24 (by decide) _
  quiet_step Fcntl.ip202f77 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 16 8 (by decide)
  · exact avoidPushAt area low 16 (by decide) _
  quiet_step Fcntl.ip202f79 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 8 8 (by decide)
  · exact avoidPushAt area low 8 (by decide) _
  quiet_step Fcntl.ip202f7a with [BitVec.add_sub_cancel]
  · simpa using area.sub 0 8 (by decide)
  · exact avoidPush area low s ⟨Nat.le_refl _,by omega⟩ _
  apply Trail.done
  refine ⟨rfl,by simp,?_,rfl⟩
  intro j hj ne
  simp at ne
  simp [Ne.symm ne.1,Ne.symm ne.2]

theorem set (pc : x.pc = 0x202f4c) (arg : x.regs[7] = procAddr p)
    (small : x.regs[6].toNat < 32) :
    Trail 6 x (AtRet x 0x202f64 0 (setRam x.ram p x.regs[6] x.regs[1])) := by
  have safe := flag_inside p small
  apply Trail.atPc pc
  quiet_reg Quiet.ip202f4c with [arg]
  · exact safe.mono (fun _ => Workspace.input)
  quiet_reg Quiet.ip202f54 with [Direct.EntryRestore.Nic.andAl,Direct.PrepParams.byteAlu]
  quiet_reg Quiet.ip202f56 with [andCL,Direct.PrepParams.byteAlu]
  quiet_reg Quiet.ip202f59 with [Direct.PrepCert.Form.orBytes,Direct.PrepParams.byteAlu,
    Direct.PrepParams.low_byte]
  quiet_step Fcntl.ip202f5b with [arg,Direct.PrepParams.low_byte]
  · exact safe
  · exact avoidFlag p small _
  quiet_reg Quiet.ip202f62 with []
  apply Trail.done
  refine ⟨rfl,by simp,?_,?_⟩
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2.1]
  · rfl

theorem countStep (pc : x.pc = 0x202fa3) (ok : Valid n)
    (addr : (x.regs[1] <<< 3) + 0x211d60#64 = refAddr n) :
    Trail 1 x (fun y => y.pc = 0x202faa ∧ y.regs = x.regs ∧ y.ram = counted x.ram n) := by
  apply Trail.atPc pc
  quiet_step Fcntl.ip202fa3 with [FsRecovery.Fork.incMem32,addr]
  · exact ref_inside ok
  · exact avoidCount ok _
  exact .done ⟨rfl,rfl,rfl⟩

theorem install (pc : x.pc = 0x202fe5) (arg : x.regs[7] = procAddr p)
    (idx : x.regs[12] = dst) (small : dst.toNat < 32) :
    Trail 4 x (fun y => y.pc = 0x202ffd ∧ KeepsRegs [15] x.regs y.regs ∧
      y.ram = put x.ram p dst (x.regs[14].setWidth 16)
        ((x.regs[15].setWidth 8 &&& 2) ||| x.regs[13].setWidth 8)) := by
  apply Trail.atPc pc
  quiet_reg Quiet.ip202fe5 with [andR15,Direct.PrepParams.byteAlu]
  quiet_reg Quiet.ip202fe9 with [Direct.PrepCert.Form.orBytesX,Direct.PrepParams.byteAlu,
    Direct.PrepParams.low_byte]
  quiet_step Fcntl.ip202fec with [store16X,arg,idx]
  · exact slot_word p small
  · exact avoidWord p small _
  quiet_step Fcntl.ip202ff5 with [arg,idx,Direct.PrepParams.low_byte]
  · exact flag_inside p small
  · exact avoidFlag p small _
  apply Trail.done
  refine ⟨rfl,?_,rfl⟩
  intro j hj ne
  simp at ne
  simp [Ne.symm ne]

quiet_trace increment from FsRun.Fcntl.increment
quiet_trace copy from FsRun.Fcntl.copy

open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline (Layout dup)

def Probe (s : Layout) : Prop :=
  ∀ {x : View} {p : Fin 16} {i : Nat}, i < 32 → x.pc = s.start →
    x.regs[s.arg.val] = procAddr p → x.regs[s.idx.val] = bump i →
    Trail 2 x (fun y => y.pc = (if memLoad x.ram (cell p i) 16 = 0 then s.hit else s.inc) ∧
      y.regs = x.regs ∧ y.ram = x.ram)

def Next (s : Layout) : Prop :=
  ∀ {x : View} {i : Nat}, i < 32 → x.pc = s.inc → x.regs[s.idx.val] = bump i →
    Trail 3 x (fun y => y.pc = s.pc (i+1) ∧
      y.regs = Vector.set x.regs s.idx.val (bump (i+1)) ∧ y.ram = x.ram)

quiet_trace probeDup from WordCompare.Alloc.Inline.probeDup
quiet_trace nextDup from WordCompare.Alloc.Inline.nextDup
quiet_trace seek from WordCompare.Alloc.Inline.seek
quiet_trace finishDup from WordCompare.Alloc.Inline.finishDup
quiet_trace fcntl from WordCompare.Alloc.Inline.fcntl
quiet_trace dupCheck from WordCompare.Alloc.Inline.dupCheck
quiet_trace dupSign from WordCompare.Alloc.Inline.dupSign
quiet_trace dupLoop from WordCompare.Alloc.Inline.dupLoop
quiet_trace fcntlRun from WordCompare.Alloc.Inline.fcntlRun

theorem duplicate {x : View} {p : Fin 16} {ret dst : Addr} (pc : x.pc = 0x202f6d) (arg : x.regs[7] = procAddr p)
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

quiet_trace selected_run from FsRun.Fcntl.selected_run
quiet_trace search from FsRun.Fcntl.search
quiet_trace getRun from FsRun.Fcntl.getRun
quiet_trace setRun from FsRun.Fcntl.setRun
quiet_trace reply from FsRun.Fcntl.reply
quiet_trace execute from FsRun.Fcntl.execute
quiet_trace run from FsRun.Fcntl.run

theorem sys_fcntl {x : View} {p : Fin 16} {ret : Addr} (pc : x.pc = 0x202ec0) (c : Caller x p ret) :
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

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet
