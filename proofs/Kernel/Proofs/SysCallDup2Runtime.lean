import Kernel.Proofs.SysCallDup2ReplacementBalance
import Kernel.Proofs.FsRunHandoff
import Kernel.Proofs.FsRunWorkDir
import Kernel.Proofs.FsRunEnds
import Kernel.Proofs.SysCallDup2HandlerRetention

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport (fdAddr)
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.Direct.FsRun (RuntimeTables Balanced Ends Metadata pipe_nat linked_pipe)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ObjectArea)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (Valid counted file refAddr ref_nat slot_nat Caller
  Stack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : Kernel.Spec.World.InitialWorld} {m r : Ram} {n : BitVec 16} {x y : View} {p : Fin 16}
  {ret : Addr}

def Away (q : Addr) : Prop := q.toNat < 0x20d210 ∨ (0x212960 ≤ q.toNat ∧ q.toNat < 0x1220000)

theorem emptyAway (b : Body x y) (c : Caller x p ret) (ok : Valid (file x.ram p x.regs[6]))
    (small2 : x.regs[2].toNat < 32) : Frame Away x.ram (emptyRam x y p) := by
  obtain ⟨area,low⟩ := stackArea c.stack
  have okn : Valid (file y.ram p y.regs[6]) := by rw [file_body b]; exact ok
  have rn := ref_nat okn
  have hn := okn.2
  have addr := slot_nat p small2
  have hp := p.isLt
  unfold emptyRam
  rw [← b.ram]
  refine Frame.trans ((frame_frame area y).mono fun q hq w => ?_)
    (Frame.trans ?_ ((put_outside small2 _ _ _).mono fun q hq w => ?_))
  · unfold Window at w; unfold Away at hq; omega
  · unfold counted
    refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
    intro q hq lo hi
    unfold Away at hq
    omega
  · unfold Window at w; unfold Away at hq; omega

theorem pipes_away (fr : Frame Away m r) (i : Fin 16) : pipeHeader r i = pipeHeader m i := by
  have word (off : Nat) (hi : off ≤ 16) :
      memLoad r (Linked.pipeField i.val off) 32 = memLoad m (Linked.pipeField i.val off) 32 := by
    rw [linked_pipe]
    have base := pipe_nat i.isLt
    apply fr.load
    unfold Inside
    rw [addr_sum _ _ (by omega)]
    exact ⟨by omega,by omega,fun _ _ _ => .inr ⟨by omega,by omega⟩⟩
  rw [Linked.pipeHeader_eq,Linked.pipeHeader_eq,word 0 (by decide),word 4 (by decide),
    word 8 (by decide),word 12 (by decide),word 16 (by decide)]

theorem counted_fields (ok : Valid n) (m : Ram) (j : Fin 128) :
    (openFile (counted m n) j).kind = (openFile m j).kind ∧
    (openFile (counted m n) j).obj = (openFile m j).obj := by
  have hj := j.isLt
  have hn := ok.2
  have rn := ref_nat ok
  have far (off : Nat) (h4 : 4 ≤ off) (h8 : off ≤ 8) :
      memLoad (counted m n) (fileField j.val off) 32 = memLoad m (fileField j.val off) 32 := by
    have fo := fileField_toNat (i := j.val) (off := off) (by omega)
    unfold counted
    apply read_past
    unfold Separate
    rw [rn,fo]
    by_cases e : j.val = n.toNat - 1 <;> omega
  exact ⟨by rw [Linked.openFile_eq,Linked.openFile_eq,far 4 (by decide) (by decide)],
    by rw [Linked.openFile_eq,Linked.openFile_eq,far 8 (by decide) (by decide)]⟩

theorem empty_runtime (b : Body x y) (c : Caller x p ret) (rt : RuntimeTables w x.ram)
    (small6 : x.regs[6].toNat < 32) (small2 : x.regs[2].toNat < 32)
    (ok : Valid (file x.ram p x.regs[6])) (empty : file x.ram p x.regs[2] = 0) :
    RuntimeTables w (emptyRam x y p) := by
  obtain ⟨area,low⟩ := stackArea c.stack
  have okn : Valid (file y.ram p y.regs[6]) := by rw [file_body b]; exact ok
  have away := emptyAway b c ok small2
  have live := source_live b c rt.balanced small6 ok
  have files : FdTables (emptyRam x y p) := by
    unfold emptyRam
    refine (install_tables _ p small2 _ ?_ _).1 ((counted_tables okn live).1
      ((frame_tables area low y).1 (by rw [b.ram]; exact rt.files)))
    have := okn.2
    simp only [BitVec.toNat_setWidth]
    omega
  refine ⟨rt.boot.tables (away.mono fun q hq => ?_) files,
    rt.dir.frame (away.mono fun q hq => ?_),files,empty_balanced b c rt.balanced small2 ok empty,
    rt.ends.keep (fun j => ?_) (fun i => by rw [pipes_away away i]; exact ⟨rfl,rfl,rfl⟩)⟩
  · rcases hq with w | ⟨lo,hi⟩
    · unfold Window at w; exact .inl (by omega)
    · exact .inr ⟨by omega,by omega⟩
  · unfold Window at hq; exact .inr ⟨by omega,by omega⟩
  · have hj := j.isLt
    have inst : openFile (emptyRam x y p) j =
        openFile (counted (frame (x.regs[4]-40) y) (file y.ram p y.regs[6])) j := by
      unfold emptyRam; exact FsRecovery.Close.same_file (put_objects small2 _ _ _) j
    have fobj : openFile (frame (x.regs[4]-40) y) j = openFile x.ram j := by
      rw [← b.ram]
      exact FsRecovery.Close.same_file ((frame_frame area y).mono fun q hq w => by
        unfold ObjectArea at hq; unfold Window at w; have := area.1; omega) j
    obtain ⟨kind,obj⟩ := counted_fields okn (frame (x.regs[4]-40) y) j
    have rc := refs_counted_eq okn j (by rw [fobj]; exact refs_bound rt.balanced j)
    rw [inst]
    refine ⟨?_,by rw [kind,fobj],by rw [obj,fobj]⟩
    rw [rc,fobj]
    by_cases e : j.val = (file y.ram p y.regs[6]).toNat - 1
    · have : j = ⟨(file y.ram p y.regs[6]).toNat - 1,by have := okn.2; omega⟩ := Fin.ext e
      have l := live
      rw [← this,fobj] at l
      rw [ite_eq_left e]
      omega
    · rw [ite_eq_right e]
      omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
